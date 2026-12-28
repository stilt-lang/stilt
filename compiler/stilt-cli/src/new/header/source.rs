//! What clang's preprocessor prints of a header with `-E -dD`: the text that the compiler reads,
//! with each `#define` in its place and a marker of the file and line at each change of either.
//! It gives the macros, the files that each file includes, and one order for macros and
//! declarations.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::tree::Spot;

/// A macro as the header leaves it: the last definition of its name.
#[derive(Debug)]
pub(super) struct Macro {
    pub(super) name: String,
    /// Whether it has a parameter list.
    pub(super) takes_arguments: bool,
    pub(super) body: String,
    pub(super) spot: Spot,
}

/// A header after the preprocessor.
#[derive(Debug, Default)]
pub(super) struct Source {
    /// The macros by name.
    pub(super) macros: BTreeMap<String, Macro>,
    /// The files that each file includes itself, in order.
    pub(super) includes: HashMap<Rc<str>, Vec<Rc<str>>>,
    /// For each file, the lines that the output holds, each with where it comes in the output.
    lines: HashMap<Rc<str>, BTreeMap<u32, usize>>,
}

/// Where something comes in what the compiler reads: a line of the output, and a column.
pub(super) type Order = (usize, u32);

impl Source {
    /// Where `spot` comes in what the compiler reads.
    pub(super) fn order(&self, spot: &Spot) -> Order {
        let line = self.lines.get(&spot.file).and_then(|lines| {
            let before = lines.range(..=spot.line).next_back();
            before.map(|(_, &at)| at)
        });
        (line.unwrap_or(0), spot.col)
    }

    /// The name that the macro `name` stands for, when it and the macros that it names in turn
    /// hold a name alone, in parentheses or not, and otherwise `name`.
    pub(super) fn meant<'a>(&'a self, name: &'a str) -> &'a str {
        let mut meant = name;
        for _ in 0..self.macros.len() {
            let Some(found) = self.macros.get(meant).filter(|m| !m.takes_arguments) else {
                break;
            };
            let body = found.body.trim_matches(['(', ')', ' ']);
            if body == meant || !is_name(body) {
                break;
            }
            meant = body;
        }
        meant
    }

    /// The macros without parameters that `counts` holds of and that may stand for an expression,
    /// in the order of their names. One whose text, or that of a macro it names, holds a brace, a
    /// `;` or half a pair of parentheses is none.
    pub(super) fn expressions(&self, counts: &dyn Fn(&str) -> bool) -> Vec<&str> {
        let mut known = HashMap::new();
        (self.macros.values())
            .filter(|m| !m.takes_arguments && !m.body.is_empty() && counts(&m.spot.file))
            .filter(|m| self.is_expression(&m.name, &mut known))
            .map(|m| m.name.as_str())
            .collect()
    }

    fn is_expression<'a>(&'a self, name: &str, known: &mut HashMap<&'a str, bool>) -> bool {
        let Some((name, found)) = self.macros.get_key_value(name) else {
            return true;
        };
        if let Some(&is) = known.get(name.as_str()) {
            return is;
        }
        // A macro that names itself isn't replaced again there.
        known.insert(name, true);
        let mut open = 0;
        let mut whole = !found.body.contains(['{', '}', ';', '#']);
        for c in found.body.chars() {
            open += i32::from(c == '(') - i32::from(c == ')');
            whole &= open >= 0;
        }
        let words = found
            .body
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        let is = whole && open == 0 && words.into_iter().all(|w| self.is_expression(w, known));
        known.insert(name, is);
        is
    }
}

/// Whether `text` is an identifier of C.
fn is_name(text: &str) -> bool {
    let is_part = |c: char| c.is_ascii_alphanumeric() || c == '_';
    text.chars().all(is_part) && text.starts_with(|c: char| !c.is_ascii_digit())
}

/// Reads the preprocessor's output.
pub(super) fn parse(text: &str) -> Source {
    let mut source = Source::default();
    let mut open: Vec<Rc<str>> = Vec::new();
    let mut line = 0;
    for (at, row) in text.lines().enumerate() {
        if let Some((number, file, entered)) = marker(row) {
            let file: Rc<str> = file.into();
            if entered {
                // Clang's own macros come as those of a file `<built-in>`, which none includes.
                if let Some(by) = open.last().filter(|_| !file.starts_with('<')) {
                    let includes = source.includes.entry(Rc::clone(by)).or_default();
                    includes.push(Rc::clone(&file));
                }
                open.push(file);
            } else {
                // The file that goes on here, after the end of those that it included.
                while open.last().is_some_and(|f| *f != file) && open.contains(&file) {
                    open.pop();
                }
                if open.is_empty() {
                    open.push(file);
                }
            }
            line = number;
            continue;
        }
        let Some(file) = open.last() else { continue };
        let lines = source.lines.entry(Rc::clone(file)).or_default();
        lines.entry(line).or_insert(at);
        let spot = Spot {
            file: Rc::clone(file),
            line,
            col: 0,
        };
        if let Some(found) = row.strip_prefix("#define ") {
            let found = definition(found, spot);
            source.macros.insert(found.name.clone(), found);
        } else if let Some(name) = row.strip_prefix("#undef ") {
            source.macros.remove(name.trim());
        }
        line += 1;
    }
    source
}

/// A marker, `# LINE "FILE" FLAGS`: the line, the file, and whether the file starts there, which
/// the flag 1 says.
fn marker(row: &str) -> Option<(u32, String, bool)> {
    let (line, rest) = row.strip_prefix("# ")?.split_once(" \"")?;
    let (file, flags) = rest.rsplit_once('"')?;
    let file = file.replace("\\\"", "\"").replace("\\\\", "\\");
    Some((
        line.parse().ok()?,
        file,
        flags.split_whitespace().any(|f| f == "1"),
    ))
}

/// The macro that `text` defines, what follows `#define `.
fn definition(text: &str, spot: Spot) -> Macro {
    let end = text
        .find(|c: char| !c.is_ascii_alphanumeric() && c != '_' && c != '$')
        .unwrap_or(text.len());
    let (name, rest) = text.split_at(end);
    let takes_arguments = rest.starts_with('(');
    let body = if takes_arguments {
        rest.split_once(')').map_or("", |(_, body)| body)
    } else {
        rest
    };
    Macro {
        name: name.to_owned(),
        takes_arguments,
        body: body.trim().to_owned(),
        spot,
    }
}
