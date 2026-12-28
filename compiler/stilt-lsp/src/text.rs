//! Positions of the protocol, a line and a character counted in UTF-16 code units, both from
//! 0, and the bytes of a text they stand for; and the `file:` URIs of paths.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

/// A text with the byte each of its lines starts at and its characters outside ASCII, so that
/// the position of a byte is found by a search among each, and an answer of many places in a
/// long file, or on a long line, reads the file once rather than once a place.
pub(crate) struct Lines {
    text: String,
    starts: Vec<usize>,
    /// The byte that each character outside ASCII ends at, and how many more bytes than UTF-16
    /// code units the text up to there takes.
    wide: Vec<(usize, usize)>,
}

impl Lines {
    pub(crate) fn new(text: String) -> Self {
        let starts = std::iter::once(0)
            .chain(text.match_indices('\n').map(|(n, _)| n + 1))
            .collect();
        let mut more = 0;
        let wide = (text.char_indices().filter(|(_, c)| !c.is_ascii()))
            .map(|(at, c)| {
                more += c.len_utf8() - c.len_utf16();
                (at + c.len_utf8(), more)
            })
            .collect();
        Lines { text, starts, wide }
    }

    /// How many UTF-16 code units the text takes up to the character that starts at `at`.
    fn units(&self, at: usize) -> usize {
        let before = self.wide.partition_point(|&(end, _)| end <= at);
        at - before.checked_sub(1).map_or(0, |last| self.wide[last].1)
    }

    /// The byte that line `line`, counted from 0, starts at, if the text has the line.
    pub(crate) fn start_of(&self, line: usize) -> Option<usize> {
        self.starts.get(line).copied()
    }
}

impl std::ops::Deref for Lines {
    type Target = str;

    fn deref(&self) -> &str {
        &self.text
    }
}

/// The position of the byte `offset` of `text`: of the character it is in, when it is inside
/// one, and of the end of the text, past it.
pub(crate) fn position(text: &Lines, offset: usize) -> Value {
    let at = text.floor_char_boundary(offset);
    let line = text.starts.partition_point(|&start| start <= at) - 1;
    let character = text.units(at) - text.units(text.starts[line]);
    json!({ "line": line, "character": character })
}

/// How many UTF-16 code units `text` takes.
pub(crate) fn utf16_len(text: &str) -> usize {
    text.chars().map(char::len_utf16).sum()
}

/// The range from `start` to `end`, bytes of `text`.
pub(crate) fn range(text: &Lines, start: u32, end: u32) -> Value {
    json!({ "start": position(text, start as usize), "end": position(text, end as usize) })
}

/// The byte of `text` at a position, or the end of its line, or of the text, past them.
pub(crate) fn offset(text: &str, position: &Value) -> usize {
    let line = position["line"].as_u64().unwrap_or(0);
    let character = position["character"].as_u64().unwrap_or(0);
    let mut start = 0;
    for _ in 0..line {
        match text[start..].find('\n') {
            Some(n) => start += n + 1,
            None => return text.len(),
        }
    }
    let end = text[start..].find('\n').map_or(text.len(), |n| start + n);
    let mut units = 0;
    for (i, c) in text[start..end].char_indices() {
        if units >= character {
            return start + i;
        }
        units += c.len_utf16() as u64;
    }
    end
}

/// The `file:` URI of an absolute path, each byte outside the unreserved characters and `/`
/// written as `%XX`.
#[must_use]
pub fn uri(path: &Path) -> String {
    let mut out = String::from("file://");
    for b in path.to_string_lossy().bytes() {
        if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) {
            out.push(char::from(b));
        } else {
            let _ = write!(out, "%{b:02X}");
        }
    }
    out
}

/// The path of a `file:` URI, if it is one.
pub(crate) fn path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let bytes = rest.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'%'
            && let Some(b) = rest
                .get(i + 1..i + 3)
                .and_then(|h| u8::from_str_radix(h, 16).ok())
        {
            out.push(b);
            i += 3;
        } else {
            out.push(bytes[i]);
            i += 1;
        }
    }
    Some(PathBuf::from(String::from_utf8_lossy(&out).into_owned()))
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use serde_json::json;

    use super::{Lines, offset, path, position, uri};

    #[test]
    fn a_character_beyond_the_basic_plane_counts_two_units() {
        let text = "a\n\u{1F600}é = 1\n";
        let lines = Lines::new(text.to_owned());
        assert_eq!(position(&lines, 2), json!({"line": 1, "character": 0}));
        assert_eq!(position(&lines, 6), json!({"line": 1, "character": 2}));
        assert_eq!(position(&lines, 8), json!({"line": 1, "character": 3}));
        assert_eq!(offset(text, &json!({"line": 1, "character": 3})), 8);
        assert_eq!(offset(text, &json!({"line": 1, "character": 99})), 12);
        assert_eq!(
            offset(text, &json!({"line": 9, "character": 0})),
            text.len()
        );
    }

    #[test]
    fn a_byte_inside_a_character_stands_for_the_character() {
        let text = Lines::new("a\n\u{20AC}\u{1F600}".to_owned());
        assert_eq!(position(&text, 3), json!({"line": 1, "character": 0}));
        assert_eq!(position(&text, 4), json!({"line": 1, "character": 0}));
        assert_eq!(position(&text, 7), json!({"line": 1, "character": 1}));
        assert_eq!(position(&text, 99), json!({"line": 1, "character": 3}));
    }

    #[test]
    fn each_byte_has_the_line_and_the_units_before_it_on_its_line() {
        let text = "\n\r\na\u{e9}\n\n\u{1F600}b\r\nc";
        let lines = Lines::new(text.to_owned());
        for at in 0..=text.len() + 2 {
            let before = &text[..text.floor_char_boundary(at)];
            let line = before.matches('\n').count();
            let start = before.rfind('\n').map_or(0, |n| n + 1);
            let character = super::utf16_len(&before[start..]);
            let expected = json!({ "line": line, "character": character });
            assert_eq!(position(&lines, at), expected, "byte {at}");
        }
    }

    /// The places of an answer about a long file, as many as its lines, are found in a time
    /// that grows with the file, not with the file times the places: 100,000 places of a file of
    /// 50,000 lines, or of one line as long, take milliseconds, and reading the text before each
    /// place would take tens of seconds.
    #[test]
    fn the_places_of_a_long_file_take_a_search_each() {
        for end in ["\n", " "] {
            let text = format!("let x = f(a, \u{e9}) + 1{end}").repeat(50_000);
            let started = std::time::Instant::now();
            let lines = Lines::new(text);
            let places = 100_000;
            for n in 0..places {
                let _ = position(&lines, n * lines.len() / places);
            }
            let took = started.elapsed();
            assert!(took.as_secs_f64() < 2.0, "{places} places took {took:?}");
        }
    }

    #[test]
    fn a_path_and_its_uri_go_both_ways() {
        let p = Path::new("/tmp/a b/é.lt");
        assert_eq!(uri(p), "file:///tmp/a%20b/%C3%A9.lt");
        assert_eq!(path(&uri(p)).as_deref(), Some(p));
    }
}
