//! A file with a syntax error, read a part at a time (errors.parts and errors.resuming): from its
//! start, and again from each line where reading resumes after a part that breaks, each time lexed
//! anew.
//!
//! A first pass parses each part alone to find where it breaks, which decides where reading
//! resumes and what each part reports. The tokens of every stretch it read then make one
//! stream, whose parts the parser reads again into the file's tree
//! ([`crate::grammar::parse_sections`]).
//!
//! A stretch runs to the end of the file, but is read only up to where reading resumes, so it is
//! lexed and read in a window of its first lines that grows until it tells all the stretch gives
//! ([`read_stretch`]).

use rowan::{TextRange, TextSize};
use stilt_diag::Diagnostic;

use crate::SyntaxKind::*;
use crate::grammar;
use crate::lexer::{self, LexError, Lexed, Position, Token};
use crate::parser::{ParseError, Parser};
use crate::report::grammar_error_within;
use crate::stream::{self, Sig};

use self::lines::{line_of, line_starts, resumption};

mod lines;

/// A part of the file's stream: its tokens `from..to`, whether a separator before it parts it
/// from the one before, and whether a lexical error ends it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Part {
    pub(crate) from: usize,
    pub(crate) to: usize,
    pub(crate) separated: bool,
    pub(crate) ended: bool,
}

/// What reading a file a part at a time found.
pub(crate) struct Reading {
    /// The lexer's tokens of every stretch, in order, which hold all of the text.
    pub(crate) lexed: Lexed,
    /// The parser's tokens of every stretch, ending with the end of the input.
    pub(crate) tokens: Vec<Sig>,
    pub(crate) parts: Vec<Part>,
    /// The first syntax error of each part that has one, and the text in which it holds back
    /// every other diagnostic.
    pub(crate) reports: Vec<(Diagnostic, TextRange)>,
    /// The comments that the Reference's lexer reads, which stops at a lexical error.
    pub(crate) comments: Vec<Token>,
}

/// Lexes the text from `offset`, which starts line `line`, with offsets into the whole text.
fn lex_from(text: &str, offset: usize, line: usize) -> Lexed {
    let start = Position {
        line: u32::try_from(line).expect("fewer than 2^32 lines"),
        col: 1,
    };
    let mut lexed = lexer::lex(&text[offset..], start);
    let shift = u32::try_from(offset).expect("source text is under 4 GiB");
    for token in &mut lexed.tokens {
        token.start += shift;
    }
    lexed.end_offset += shift;
    if let Some(error) = &mut lexed.error {
        error.range += TextSize::from(shift);
    }
    lexed
}

/// How many lines the first window of a stretch holds ([`read_stretch`]).
const FIRST_WINDOW: usize = 8;

#[cfg(test)]
thread_local! {
    /// How many bytes the stretches' windows have held, which tests bound.
    static LEXED: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

pub(crate) fn read(text: &str) -> Reading {
    read_in_windows(text, FIRST_WINDOW)
}

/// [`read`], with each stretch's first window `first` lines long.
fn read_in_windows(text: &str, first: usize) -> Reading {
    let lines = line_starts(text);
    let mut reading = Reading {
        lexed: Lexed {
            tokens: Vec::new(),
            error: None,
            end: Position::START,
            end_offset: 0,
        },
        tokens: Vec::new(),
        parts: Vec::new(),
        reports: Vec::new(),
        comments: Vec::new(),
    };
    let mut line = Some(1);
    while let Some(n) = line {
        line = read_stretch(text, &lines, n, first, &mut reading);
    }
    reading
}

/// Reads the stretch from line `n` into `out`, and gives the line where reading resumes after
/// it, if it does.
///
/// A stretch runs to the end of the file, but reading often resumes a few lines into it. So it
/// is lexed and read in a window of its first `first` lines, then in one twice as long, until
/// what the window gives is what the whole stretch gives ([`Stretch::bound`]); the window is
/// the whole stretch once it would hold a quarter of it, so that the windows before it cost
/// less than half as much as the whole. A stretch then costs in proportion to what it reads
/// rather than to the rest of the file, and a file in which reading resumes at every line, such
/// as one whose lines each open a `<` that no newline closes, costs in proportion to its length
/// rather than to its square.
fn read_stretch(
    text: &str,
    lines: &[usize],
    n: usize,
    first: usize,
    out: &mut Reading,
) -> Option<usize> {
    let left = lines.len() - (n - 1);
    let mut size = first;
    loop {
        let end = if size.saturating_mul(4) >= left {
            text.len()
        } else {
            lines[n - 1 + size]
        };
        match Stretch::new(text, lines, n, end).read(out) {
            Read::Resumes(line) => return Some(line),
            Read::Ends => return None,
            Read::Short(Short { whole }) => {
                debug_assert!(end < text.len(), "the whole stretch decides everything");
                size = if whole {
                    usize::MAX
                } else {
                    size.saturating_mul(2)
                };
            }
        }
    }
}

/// What reading a stretch in a window gives.
enum Read {
    /// Reading resumes at this line.
    Resumes(usize),
    /// The stretch is read to the end of the file.
    Ends,
    /// The window is too short to tell.
    Short(Short),
}

/// A window too short to tell what the whole stretch gives, and whether only the whole stretch
/// is likely to.
struct Short {
    whole: bool,
}

/// A window that a longer one may be long enough for.
const SHORT: Short = Short { whole: false };

/// The text from one line where reading starts or resumes, lexed alone, or the start of it, up
/// to the start of a line.
struct Stretch<'a> {
    text: &'a str,
    lines: &'a [usize],
    lexed: Lexed,
    stop: Option<LexError>,
    tokens: Vec<Sig>,
    examples: Vec<Diagnostic>,
    /// Where the window ends: the end of the text, or the start of a line.
    end: usize,
    /// What the window gives is what the whole stretch gives where it depends only on the
    /// parser's tokens before this index: which parts end before it, where each breaks, what its
    /// error says and where reading resumes.
    ///
    /// No token spans two lines or looks past the end of its own, so the window's lexer tokens
    /// are the first of the whole stretch's. Where the window's lexer finds an error, the
    /// parser's tokens end there, as the whole stretch's do, and every one of them is the whole
    /// stretch's. Otherwise those up to the last token of code are: the separator after it and
    /// the doc comments after it depend on the lines past the window. A cut between parts also
    /// depends on the token after it, so the cuts are the whole stretch's up to the token before
    /// that last one, the bound. A part that ends before the bound ends there in the whole
    /// stretch too, and one that reaches it runs at least as far in the whole stretch.
    bound: usize,
}

impl<'a> Stretch<'a> {
    fn new(text: &'a str, lines: &'a [usize], line: usize, end: usize) -> Self {
        let offset = lines[line - 1];
        #[cfg(test)]
        LEXED.with(|n| n.set(n.get() + end - offset));
        let lexed = lex_from(&text[..end], offset, line);
        let stop = lexed.error.clone();
        let mut tokens = stream::stream(text, &lexed, stop.as_ref(), true);
        if let Some(error) = &stop {
            let at = TextRange::empty(error.range.start());
            tokens.push(Sig::virtual_at(EOF, error.position, at));
        }
        let read = stop
            .as_ref()
            .map_or(lexed.tokens.len(), |e| e.tokens_before);
        let examples = lexed.tokens[..read]
            .iter()
            .filter(|t| t.kind == DOC_COMMENT)
            .filter_map(|t| crate::example_error(text, t))
            .collect();
        let bound = if end == text.len() || stop.is_some() {
            usize::MAX
        } else {
            tokens
                .iter()
                .rposition(|t| !matches!(t.kind, SEP | EOF | DOC | MISPLACED_DOC))
                .map_or(0, |last| last.saturating_sub(1))
        };
        Self {
            text,
            lines,
            lexed,
            stop,
            tokens,
            examples,
            end,
            bound,
        }
    }

    /// Reads the stretch's parts, up to the line where reading resumes, and adds them to `out`,
    /// unless the window is too short to tell.
    fn read(self, out: &mut Reading) -> Read {
        let end = self
            .tokens
            .iter()
            .position(|t| t.kind == EOF)
            .unwrap_or(self.tokens.len());
        let cut = grammar::parts(&self.tokens, end);
        let mut p = Parser::new(&self.tokens);
        p.watch(self.bound);
        let mut parts = Vec::new();
        let mut reports = Vec::new();
        for (k, &(from, to)) in cut.iter().enumerate() {
            let ended = self.stop.is_some() && k + 1 == cut.len();
            let from_at = self.starts(from);
            let next = cut.get(k + 1).map(|&(next, _)| self.starts(next));
            p.limit(None);
            if k > 0 {
                p.bump(SEP);
            }
            p.limit(Some(to));
            let breaks = match self.part(&mut p, (from, to), ended) {
                Ok(breaks) => breaks,
                Err(short) => return Read::Short(short),
            };
            let Some((error, Some(resume))) = breaks else {
                self.report(&mut reports, breaks.map(|(error, _)| error), from_at, next);
                parts.push((from, to, ended));
                continue;
            };
            if self.lines[resume - 1] > self.end {
                return Read::Short(SHORT);
            }
            let until = TextSize::from(u32::try_from(self.lines[resume - 1]).unwrap_or(u32::MAX));
            let cut = (from..to)
                .find(|&i| self.tokens[i].position.line as usize >= resume)
                .unwrap_or(to);
            self.report(&mut reports, Some(error), from_at, Some(until));
            parts.push((from, cut, ended && cut == to));
            out.reports.append(&mut reports);
            self.keep(out, &parts, cut, Some(until));
            return Read::Resumes(resume);
        }
        if self.end < self.text.len() {
            return Read::Short(SHORT);
        }
        out.reports.append(&mut reports);
        self.keep(out, &parts, end, None);
        Read::Ends
    }

    fn starts(&self, i: usize) -> TextSize {
        self.tokens[i].range.start()
    }

    /// Reads the part `from..to` alone, with the parser limited to it, and gives the error at
    /// which it breaks, if it does, and the line where reading resumes after it, if it does.
    /// `ended` is whether a lexical error ends it.
    fn part(
        &self,
        p: &mut Parser<'_>,
        (from, to): (usize, usize),
        ended: bool,
    ) -> Result<Option<(Diagnostic, Option<usize>)>, Short> {
        let (found, looked_past) = grammar::part_error(p);
        let Some(at) = found.map(|e| e.token).or(ended.then_some(to)) else {
            return if to < self.bound {
                Ok(None)
            } else {
                Err(SHORT)
            };
        };
        let lexical = ended && at == to;
        let error = if lexical {
            crate::lexical_error(self.text, self.stop.as_ref().expect("a lexical error"))
        } else {
            let error = found.unwrap_or(ParseError {
                token: at,
                expected: None,
            });
            let (error, past) =
                grammar_error_within(self.text, &self.lexed, &self.tokens, error, self.bound);
            // The part breaks there in the whole stretch too, with the same error, if the parser
            // found it, and the error was said, from the tokens before the bound alone.
            if looked_past || past.is_some() {
                // An error explained from tokens as far as the window's last token of code, as
                // one that edits each `::` is, is likely explained from every token of the whole
                // stretch: that is read at once rather than after every window up to it.
                return Err(Short {
                    whole: past.is_some_and(|past| past > self.bound),
                });
            }
            error
        };
        let resume = self.resumption(&error, (from, to), lexical)?;
        Ok(Some((error, resume)))
    }

    /// The line where reading resumes after the part `from..to`, which breaks at `error`.
    fn resumption(
        &self,
        error: &Diagnostic,
        (from, to): (usize, usize),
        lexical: bool,
    ) -> Result<Option<usize>, Short> {
        let first = (from..to)
            .find(|&i| !matches!(self.tokens[i].kind, DOC | MISPLACED_DOC))
            .unwrap_or(from);
        if first >= self.bound {
            return Err(SHORT);
        }
        let start = self.tokens[first].position.line as usize;
        let line = line_of(self.lines, error.range.start());
        let low = (start + 1).max(if lexical { line + 1 } else { line });
        // A part that runs past the bound may run further in the whole stretch, whose lines
        // the window can't tell.
        let high = if lexical {
            self.lines.len()
        } else {
            self.tokens[to.min(self.bound) - 1].position.line as usize
        };
        match resumption(self.text, self.lines, low, high) {
            None if to >= self.bound => Err(SHORT),
            found => Ok(found),
        }
    }

    /// Adds to `reports` the first syntax error of the part from `from` to `until`, the end of
    /// the file without it: `breaks`, if it breaks there, or the first error of its doc examples.
    fn report(
        &self,
        reports: &mut Vec<(Diagnostic, TextRange)>,
        breaks: Option<Diagnostic>,
        from: TextSize,
        until: Option<TextSize>,
    ) {
        let end = until.unwrap_or_else(|| TextSize::of(self.text));
        let within = |d: &&Diagnostic| from <= d.range.start() && d.range.start() < end;
        let first = breaks
            .into_iter()
            .chain(self.examples.iter().filter(within).cloned())
            .min_by_key(|d| d.range.start());
        if let Some(error) = first {
            reports.push((error, TextRange::new(from, end)));
        }
    }

    /// Adds the stretch's tokens before the parser's token `end`, or before the offset `until`
    /// for the lexer's, and its `parts`, to `out`.
    fn keep(
        self,
        out: &mut Reading,
        parts: &[(usize, usize, bool)],
        end: usize,
        until: Option<TextSize>,
    ) {
        let raw_base = u32::try_from(out.lexed.tokens.len()).expect("fewer than 2^32 tokens");
        let sig_base = out.tokens.len();
        let raw_end = until.map_or(self.lexed.tokens.len(), |at| {
            self.lexed
                .tokens
                .partition_point(|t| TextSize::from(t.start) < at)
        });
        let read = self
            .stop
            .as_ref()
            .map_or(raw_end, |e| e.tokens_before.min(raw_end));
        out.comments.extend(
            self.lexed.tokens[..read]
                .iter()
                .filter(|t| t.kind == COMMENT)
                .copied(),
        );
        out.lexed
            .tokens
            .extend_from_slice(&self.lexed.tokens[..raw_end]);
        let last = if until.is_none() {
            self.tokens.len()
        } else {
            end
        };
        out.tokens.extend(self.tokens[..last].iter().map(|&t| {
            let mut t = t;
            if !t.is_virtual() {
                t.start += raw_base;
                t.end += raw_base;
            }
            t
        }));
        for (k, &(from, to, ended)) in parts.iter().enumerate() {
            out.parts.push(Part {
                from: sig_base + from,
                to: sig_base + to,
                separated: k > 0,
                ended,
            });
        }
        if until.is_none() {
            out.lexed.end = self.lexed.end;
            out.lexed.end_offset = self.lexed.end_offset;
        }
    }
}

#[cfg(test)]
mod tests;
