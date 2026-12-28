//! The doc comments of a header, as the lines of Stilt's (c.header-declarations): their marks go,
//! and their words stay as they are.

/// The lines of the doc comment of `file` that holds the bytes from `begin` to `end`.
pub(super) fn text(file: &[u8], (begin, end): (usize, usize)) -> Vec<String> {
    let begin = begin.min(file.len());
    let (before, rest) = file.split_at(begin);
    let line = before
        .iter()
        .rposition(|&b| b == b'\n')
        .map_or(0, |n| n + 1);
    let marked = before[line..].trim_ascii_end();
    let mark = [&b"///<"[..], b"//!<", b"///", b"//!"]
        .into_iter()
        .find(|mark| marked.ends_with(mark));
    if let Some(mark) = mark {
        let start = line + marked.len() - mark.len();
        let last = end.clamp(begin, file.len());
        let length = find(&file[last..], b"\n").map_or(file.len(), |n| last + n);
        let run = String::from_utf8_lossy(&file[start..length]);
        return tidy(run.lines().map(unmarked));
    }
    let open = before.windows(2).rposition(|w| w == b"/*").unwrap_or(line);
    let length = find(rest, b"*/").unwrap_or(rest.len());
    block(&String::from_utf8_lossy(&file[open..begin + length]))
}

/// Where `mark` first stands in `text`.
fn find(text: &[u8], mark: &[u8]) -> Option<usize> {
    text.windows(mark.len()).position(|w| w == mark)
}

/// The lines of the doc comment of the macro that `file` defines on the line `line`, counted from
/// 1: the comment that ends on the line above, or the one after the definition, `/**<` or `///<`.
pub(super) fn of_macro(file: &str, line: u32) -> Vec<String> {
    let lines: Vec<&str> = file.lines().collect();
    let at = (line as usize).saturating_sub(1).min(lines.len());
    for mark in ["/**<", "/*!<"] {
        if let Some((_, text)) = lines.get(at).and_then(|l| l.split_once(mark)) {
            return block(text.split_once("*/").map_or(text, |(text, _)| text));
        }
    }
    for mark in ["///<", "//!<"] {
        if let Some((_, text)) = lines.get(at).and_then(|l| l.split_once(mark)) {
            return tidy([text.to_owned()]);
        }
    }
    let above = &lines[..at];
    let marked = |l: &&&str| {
        let l = l.trim_start();
        (l.starts_with("///") || l.starts_with("//!")) && !l.starts_with("////")
    };
    let run = above.iter().rev().take_while(marked).count();
    if run > 0 {
        return tidy(above[at - run..].iter().map(|l| unmarked(l)));
    }
    if !above.last().is_some_and(|l| l.trim_end().ends_with("*/")) {
        return Vec::new();
    }
    let open = above.iter().rposition(|l| l.contains("/*")).unwrap_or(0);
    let text = above[open..].join("\n");
    let text = text[text.find("/*").unwrap_or(0)..].trim_end();
    let is_doc = text.starts_with("/*!") || text.starts_with("/**") && !text.starts_with("/***");
    if is_doc && text.len() > "/***/".len() {
        block(text.trim_end_matches("*/"))
    } else {
        Vec::new()
    }
}

/// The lines of a block comment, from its opening mark on, without the stars that start them.
fn block(text: &str) -> Vec<String> {
    let text = ["/**<", "/*!<", "/**", "/*!"]
        .iter()
        .find_map(|mark| text.strip_prefix(mark))
        .unwrap_or(text);
    tidy(text.lines().enumerate().map(|(at, line)| {
        let line = if at == 0 { line } else { line.trim_start() };
        let line = if at == 0 {
            line
        } else {
            line.strip_prefix('*').unwrap_or(line)
        };
        line.strip_prefix(' ').unwrap_or(line).to_owned()
    }))
}

/// A line of a run of `///` or `//!` comments, without its mark.
fn unmarked(line: &str) -> String {
    let line = line.trim_start();
    let text = line.trim_start_matches(['/', '!']);
    let text = text.strip_prefix('<').unwrap_or(text);
    text.strip_prefix(' ').unwrap_or(text).to_owned()
}

/// `lines` without the space at their ends and the empty lines around them, each safe in a doc
/// comment of Stilt: none is an example or a property (program.doc-examples), and none holds an
/// annotation (lexical.annotations).
fn tidy(lines: impl IntoIterator<Item = String>) -> Vec<String> {
    let mut tidied: Vec<String> = Vec::new();
    for line in lines {
        let line = line.trim_end().replace('\r', "").replace("//~", "// ~");
        let is_empty = tidied.last().is_none_or(String::is_empty);
        if line.is_empty() && is_empty {
            continue;
        }
        let word = line.trim_start();
        let test = ["ex:", "prop:"].iter().find(|m| word.starts_with(**m));
        tidied.push(match test {
            Some(mark) => format!("`{mark}`{}", &word[mark.len()..]),
            None => line,
        });
    }
    if tidied.last().is_some_and(String::is_empty) {
        tidied.pop();
    }
    tidied
}

#[cfg(test)]
mod tests {
    use super::{of_macro, text};

    /// The doc comment of `file`, whose text starts at `first` and whose last word is `last`.
    fn between(file: &str, first: &str, last: &str) -> Vec<String> {
        let begin = file.find(first).expect("the first word");
        text(
            file.as_bytes(),
            (begin, file.find(last).expect("the last word")),
        )
    }

    #[test]
    fn a_doc_comment_loses_its_marks() {
        let block =
            "int a; /* no */\n/**\n * Adds `x`.\n *\n *   ex: f(1) == 2\n */\nint f(int x);\n";
        assert_eq!(
            between(block, "Adds", "2"),
            ["Adds `x`.", "", "`ex:` f(1) == 2"]
        );
        let run = "  /// One /* line.\n  /// Two //~ lines.\n  int g(void);\n";
        assert_eq!(
            between(run, "One", "lines"),
            ["One /* line.", "Two // ~ lines."]
        );
        let after = "enum { A, /**< After it. */ B ///< And it.\n};\n";
        assert_eq!(between(after, " After", "it"), ["After it."]);
        assert_eq!(between(after, " And", "it.\n}"), ["And it."]);
    }

    #[test]
    fn a_macro_has_the_doc_comment_above_it_or_after_it() {
        let file = "/** The most. */\n#define A 1\n/* Not a doc. */\n#define B 2\n\
                    /// Two\n/// lines.\n#define C 3\n#define D 4 /**< After. */\n\
                    /**\n * A block.\n */\n#define E 5\n\n#define F 6\n";
        for (line, doc) in [
            (2, &["The most."][..]),
            (4, &[]),
            (7, &["Two", "lines."]),
            (8, &["After."]),
            (12, &["A block."]),
            (14, &[]),
        ] {
            assert_eq!(of_macro(file, line), doc, "line {line}");
        }
    }
}
