//! Positions of the offsets in a text, as diagnostics report them.

use std::fmt;

use rowan::TextSize;

/// A position in source text: a line and a column, both counted from 1. Columns count Unicode
/// scalar values.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Position {
    /// The line.
    pub line: u32,
    /// The column.
    pub col: u32,
}

impl Position {
    /// The start of a file.
    pub const START: Self = Self { line: 1, col: 1 };
}

impl fmt::Display for Position {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.col)
    }
}

/// The starts of a text's lines and its characters outside ASCII, which turn byte offsets into
/// positions by a search among each, however long the line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LineIndex {
    /// The offset of each line's first byte.
    starts: Vec<TextSize>,
    /// The offset that each character outside ASCII ends at, and how many more bytes than
    /// characters the text up to there takes.
    wide: Vec<(TextSize, u32)>,
}

impl LineIndex {
    /// The index of a text, which is under 4 GiB, as every source file is.
    #[must_use]
    pub fn new(text: &str) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(i, _)| i + 1))
            .map(|offset| TextSize::from(to_u32(offset)))
            .collect();
        let mut more = 0;
        let wide = (text.char_indices().filter(|(_, c)| !c.is_ascii()))
            .map(|(at, c)| {
                more += to_u32(c.len_utf8() - 1);
                (TextSize::from(to_u32(at + c.len_utf8())), more)
            })
            .collect();
        Self { starts, wide }
    }

    /// The position of the byte at `offset` in `text`, the text the index was made from. Its
    /// column counts the characters before it on its line, as the lexer's positions do.
    #[must_use]
    pub fn position(&self, text: &str, offset: TextSize) -> Position {
        let line = self.line_of(offset);
        debug_assert!(text.is_char_boundary(usize::from(offset)));
        Position {
            line: to_u32(line + 1),
            col: self.characters(offset) - self.characters(self.starts[line]) + 1,
        }
    }

    /// How many characters the text takes up to the one that starts at `offset`.
    fn characters(&self, offset: TextSize) -> u32 {
        let before = self.wide.partition_point(|&(end, _)| end <= offset);
        u32::from(offset) - before.checked_sub(1).map_or(0, |last| self.wide[last].1)
    }

    /// The text of line `line`, counted from 1, without its newline.
    #[must_use]
    pub fn line<'a>(&self, text: &'a str, line: u32) -> &'a str {
        let index = line.saturating_sub(1) as usize;
        let start = self
            .starts
            .get(index)
            .map_or(text.len(), |&s| usize::from(s));
        let end = self
            .starts
            .get(index + 1)
            .map_or(text.len(), |&s| usize::from(s));
        let line = text[start..end].trim_end_matches('\n');
        // A `\r\n` ends a line as `\n` does (lexical.source-text).
        line.strip_suffix('\r').unwrap_or(line)
    }

    /// The offset at which line `line`, counted from 1, starts.
    #[must_use]
    pub fn line_start(&self, text: &str, line: u32) -> TextSize {
        let index = line.saturating_sub(1) as usize;
        self.starts
            .get(index)
            .copied()
            .unwrap_or_else(|| TextSize::from(to_u32(text.len())))
    }

    /// The number of lines.
    #[must_use]
    pub fn lines(&self) -> u32 {
        to_u32(self.starts.len())
    }

    /// The offset at which line `line`, counted from 1, ends: that of its newline, the `\r` of a
    /// `\r\n` among them (lexical.source-text), or of the end of the text.
    #[must_use]
    pub fn line_end(&self, text: &str, line: u32) -> TextSize {
        let index = line as usize;
        self.starts.get(index).map_or_else(
            || TextSize::from(to_u32(text.len())),
            |&next| {
                let newline = next - TextSize::from(1);
                let before = usize::from(newline).checked_sub(1);
                match before.map(|b| text.as_bytes().get(b)) {
                    Some(Some(b'\r')) => newline - TextSize::from(1),
                    _ => newline,
                }
            },
        )
    }

    fn line_of(&self, offset: TextSize) -> usize {
        self.starts
            .partition_point(|&start| start <= offset)
            .saturating_sub(1)
    }
}

/// A count in a text under 4 GiB.
fn to_u32(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn columns_count_characters() {
        let text = "ab\n\u{e9}x\n";
        let index = LineIndex::new(text);
        let at = |offset: u32| index.position(text, offset.into());
        assert_eq!(at(0), Position { line: 1, col: 1 });
        assert_eq!(at(3), Position { line: 2, col: 1 });
        assert_eq!(at(5), Position { line: 2, col: 2 });
        assert_eq!(at(7), Position { line: 3, col: 1 });
    }

    #[test]
    fn a_column_is_the_count_of_the_characters_before_it() {
        let text = "\u{1f600}a\u{e9}\u{20ac}b\n\nc\u{301}\u{1f600}\r\n\u{e9}";
        let index = LineIndex::new(text);
        let ends = text.char_indices().map(|(at, _)| at).chain([text.len()]);
        for at in ends {
            let line = text[..at].rfind('\n').map_or(0, |n| n + 1);
            let position = index.position(text, TextSize::from(to_u32(at)));
            assert_eq!(position.line, to_u32(text[..at].matches('\n').count() + 1));
            assert_eq!(position.col, to_u32(text[line..at].chars().count() + 1));
        }
    }

    /// Each of the diagnostics of a long line has its position, which counting the characters
    /// before it would find in a time that grows with the line.
    #[test]
    fn the_positions_of_a_long_line_are_found_by_a_search() {
        let text = "a\u{e9} ".repeat(200_000);
        let index = LineIndex::new(&text);
        let started = std::time::Instant::now();
        for n in 0..200_000 {
            let position = index.position(&text, TextSize::from(4 * n));
            assert_eq!(position.col, 3 * n + 1);
        }
        assert!(started.elapsed().as_secs_f64() < 5.0);
    }

    #[test]
    fn lines_have_no_newline() {
        let text = "ab\ncd";
        let index = LineIndex::new(text);
        assert_eq!(index.line(text, 1), "ab");
        assert_eq!(index.line(text, 2), "cd");
        assert_eq!(index.line(text, 3), "");
        assert_eq!(index.line_end(text, 1), TextSize::from(2));
        assert_eq!(index.line_end(text, 2), TextSize::from(5));
    }

    #[test]
    fn a_crlf_line_ends_before_its_carriage_return() {
        let text = "ab\r\ncd\r\n";
        let index = LineIndex::new(text);
        assert_eq!(index.line(text, 1), "ab");
        assert_eq!(index.line_end(text, 1), TextSize::from(2));
        assert_eq!(index.line(text, 2), "cd");
    }
}
