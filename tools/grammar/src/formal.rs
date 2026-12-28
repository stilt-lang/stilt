//! Compares the productions of the Lean model (`formal/Stilt/Grammar/Productions.lean`) with those
//! of `reference/03-syntax.md`. The model writes some in another form, so each pair is compared by
//! what its two right-hand sides generate. The rewrites are those that the model's module lists:
//! `expr` by the levels of the table of expressions.precedence, `built` and `postfix` as one
//! production without left recursion, and `head` as its own copy of `expr`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use crate::ebnf::{self, Expr, RuleDef};
use crate::expand::{self, Grammar};
use crate::{heads, lexicon, recursion};

/// The levels of the precedence table that a binary operator or `else` makes, and the one below
/// them, of the prefix operators.
const PREFIX: usize = 3;
const FALLBACK: usize = 13;

/// Checks that the productions of `model`, in the notation of the chapter, generate what the
/// chapter's do, and that each of the chapter's is one of them or is written out in one. Gives how
/// many there are. `expressions` is the chapter that holds the precedence table.
pub(crate) fn compare(chapter: &str, expressions: &str, model: &str) -> Result<usize, String> {
    let defs = ebnf::extract(chapter)?;
    let mut chapter = Chapter::new(&defs, &precedence(expressions)?)?;
    let model = ebnf::parse_block(model)?;
    let names: BTreeSet<String> = model.iter().map(|d| d.name.clone()).collect();
    let mut own = Chapter {
        params: BTreeMap::new(),
        grammar: Grammar {
            rules: model
                .iter()
                .map(|d| (d.name.clone(), d.body.clone()))
                .collect(),
        },
        written_out: BTreeSet::new(),
    };
    let mut faults = Vec::new();
    for def in &model {
        let mut names = names.clone();
        // `pub extern` is followed in the model by what `fn` and `fn_head` have in common.
        if def.name == "item" {
            names.remove("fn");
        }
        let body = chapter.production(&def.name)?;
        let theirs = chapter.write_out(&body, &names)?;
        let ours = own.write_out(&def.body, &names)?;
        if let Some((word, chapters)) = difference(&theirs, &ours) {
            let (one, other) = if chapters {
                ("the chapter's", "the model's")
            } else {
                ("the model's", "the chapter's")
            };
            faults.push(format!(
                "`{}`: {one} production generates `{}`, and {other} doesn't",
                def.name,
                word.join(" ")
            ));
        }
    }
    let missing = (chapter.grammar.rules.iter())
        .map(|(name, _)| name)
        .filter(|name| !names.contains(*name) && !chapter.written_out.contains(*name))
        .map(|name| format!("no production of the model has the chapter's `{name}`"));
    faults.extend(missing);
    if faults.is_empty() {
        Ok(model.len())
    } else {
        Err(faults.join("\n"))
    }
}

/// A level of the precedence table: its number, its operators, and how they group.
type Level = (usize, Vec<String>, String);

/// The levels of the binary operators and of `else` (expressions.precedence).
fn precedence(expressions: &str) -> Result<Vec<Level>, String> {
    let mut levels = Vec::new();
    for line in expressions.lines() {
        let text = line.replace("\\|", "\u{1}");
        let cells: Vec<&str> = text.split('|').map(str::trim).collect();
        let ["", number, forms, groups, ""] = cells[..] else {
            continue;
        };
        let Ok(number) = number.parse::<usize>() else {
            continue;
        };
        if !(PREFIX + 1..=FALLBACK).contains(&number) {
            continue;
        }
        let mut operators: Vec<String> = (forms.split('`').skip(1).step_by(2))
            .map(|op| op.replace('\u{1}', "|"))
            .collect();
        // The row of `else` also names the type that it takes apart.
        if number == FALLBACK {
            operators.truncate(1);
        }
        levels.push((number, operators, groups.to_owned()));
    }
    if levels.iter().map(|l| l.0).eq(PREFIX + 1..=FALLBACK) {
        Ok(levels)
    } else {
        Err("the precedence table has no row for some level of binary operators".into())
    }
}

/// The chapter's productions, in the form that the model gives them.
struct Chapter<'a> {
    params: BTreeMap<&'a str, &'a RuleDef>,
    grammar: Grammar,
    /// The productions written out where they are used.
    written_out: BTreeSet<String>,
}

impl<'a> Chapter<'a> {
    fn new(defs: &'a [RuleDef], levels: &[Level]) -> Result<Self, String> {
        let (params, plain): (Vec<_>, Vec<_>) = defs.iter().partition(|d| !d.params.is_empty());
        let mut grammar = Grammar::default();
        for def in plain {
            grammar.set(&def.name, def.body.clone());
        }
        // syntax.expression-paths: the last name of a struct literal's path is an `Upper`.
        let body = rule(&grammar, "struct")?;
        grammar.set("struct", replace(&body, "path", &upper_path()));
        heads::derive(&mut grammar)?;
        for (_, body) in &mut grammar.rules {
            *body = tokens_in_brackets(body);
        }
        for (name, open, close) in BRACKETS {
            let lit = |text: &str| Expr::Lit(text.into());
            let inner = Expr::Ref("tokens".into());
            grammar.set(name, Expr::Seq(vec![lit(open), inner, lit(close)]));
        }
        for suffix in ["", "_h"] {
            split_by_level(&mut grammar, levels, suffix)?;
            join_postfix(&mut grammar, suffix)?;
        }
        grammar.rules.retain(|(name, _)| name != "binary_op");
        Ok(Self {
            params: params.into_iter().map(|d| (d.name.as_str(), d)).collect(),
            grammar,
            written_out: BTreeSet::new(),
        })
    }

    /// The production of a name. After `impl` and its generics, a type and a bound begin alike, so
    /// the model writes both out there.
    fn production(&self, name: &str) -> Result<Expr, String> {
        let body = (self.grammar.get(name).cloned())
            .ok_or_else(|| format!("the chapter has no production `{name}`"))?;
        let Expr::Alt(mut forms) = body else {
            return Ok(body);
        };
        for form in &mut forms {
            if let Expr::Seq(items) = form
                && let [Expr::Lit(word), Expr::Opt(_), head, ..] = &mut items[..]
                && let Expr::Ref(of) = &*head
                && word == "impl"
            {
                *head = rule(&self.grammar, of)?;
            }
        }
        Ok(Expr::Alt(forms))
    }

    /// `expr` with every production written out but those in `names`.
    fn write_out(&mut self, expr: &Expr, names: &BTreeSet<String>) -> Result<Expr, String> {
        Ok(match expr {
            // lexical.separators: a written `;` is a separator.
            Expr::Lit(text) if text == ";" => Expr::Ref("SEP".into()),
            Expr::Lit(_) | Expr::Empty => expr.clone(),
            Expr::Seq(items) => Expr::Seq(self.each(items, names)?),
            Expr::Alt(items) => Expr::Alt(self.each(items, names)?),
            Expr::Opt(inner) => Expr::Opt(Box::new(self.write_out(inner, names)?)),
            Expr::Star(inner) => Expr::Star(Box::new(self.write_out(inner, names)?)),
            Expr::Call(name, args) => {
                let [arg] = &args[..] else {
                    return Err(format!("`{name}` takes one argument"));
                };
                let body = match name.as_str() {
                    "list1" => expand::list1(arg),
                    "list" => Expr::Opt(Box::new(expand::list1(arg))),
                    _ => {
                        let def = (self.params.get(name.as_str()))
                            .ok_or_else(|| format!("unknown macro `{name}`"))?;
                        expand::substitute(&def.body, &def.params[0], arg)
                    }
                };
                self.write_out(&body, names)?
            }
            Expr::Ref(name) => {
                let name = if name == "head" { "expr_h" } else { name };
                if names.contains(name) || lexicon::is_class(name) || name == "DOC" {
                    Expr::Ref(name.to_owned())
                } else {
                    let body = rule(&self.grammar, name)?;
                    self.written_out.insert(name.to_owned());
                    self.write_out(&body, names)?
                }
            }
        })
    }

    fn each(&mut self, items: &[Expr], names: &BTreeSet<String>) -> Result<Vec<Expr>, String> {
        items.iter().map(|e| self.write_out(e, names)).collect()
    }
}

fn rule(grammar: &Grammar, name: &str) -> Result<Expr, String> {
    (grammar.get(name).cloned()).ok_or_else(|| format!("no production `{name}`"))
}

/// The groups of `tokens`, which the model gives a production each.
const BRACKETS: [(&str, &str, &str); 3] = [
    ("paren", "(", ")"),
    ("bracket", "[", "]"),
    ("brace", "{", "}"),
];

/// `expr` with a production of its own for each `tokens` in brackets.
fn tokens_in_brackets(expr: &Expr) -> Expr {
    let again = |items: &[Expr]| -> Vec<Expr> { items.iter().map(tokens_in_brackets).collect() };
    match expr {
        Expr::Seq(items) => {
            let mut out: Vec<Expr> = Vec::new();
            for item in again(items) {
                out.push(item);
                let group = BRACKETS.iter().find(|(_, open, close)| {
                    matches!(&out[..], [.., Expr::Lit(o), Expr::Ref(t), Expr::Lit(c)]
                        if o == open && t == "tokens" && c == close)
                });
                if let Some((name, _, _)) = group {
                    out.truncate(out.len() - 3);
                    out.push(Expr::Ref((*name).into()));
                }
            }
            Expr::Seq(out)
        }
        Expr::Alt(items) => Expr::Alt(again(items)),
        Expr::Opt(inner) => Expr::Opt(Box::new(tokens_in_brackets(inner))),
        Expr::Star(inner) => Expr::Star(Box::new(tokens_in_brackets(inner))),
        _ => expr.clone(),
    }
}

/// `{ ( lower | Upper ) "." } Upper`.
fn upper_path() -> Expr {
    let upper = || Expr::Ref("Upper".into());
    let name = Expr::Alt(vec![Expr::Ref("lower".into()), upper()]);
    let before = Expr::Seq(vec![name, Expr::Lit(".".into())]);
    Expr::Seq(vec![Expr::Star(Box::new(before)), upper()])
}

fn replace(expr: &Expr, name: &str, by: &Expr) -> Expr {
    expand::substitute(expr, name, by)
}

/// Gives each level of the precedence table a production, `expr` being the loosest, so that
/// `expr` says which operands an operator takes. `expr_3` holds the prefix operators, whose operand
/// is another `expr_3`, and every form that isn't an operator's.
fn split_by_level(grammar: &mut Grammar, levels: &[Level], suffix: &str) -> Result<(), String> {
    let name = |level: usize| match level {
        FALLBACK => format!("expr{suffix}"),
        _ => format!("expr_{level}{suffix}"),
    };
    let expr = Expr::Ref(name(FALLBACK));
    let Expr::Alt(forms) = rule(grammar, &name(FALLBACK))? else {
        return Err("`expr` has one form".into());
    };
    let mut others = Vec::new();
    for form in forms {
        match &form {
            Expr::Seq(items) if items.first() == Some(&expr) => {}
            Expr::Seq(items) if matches!(items[0], Expr::Alt(_)) => {
                others.push(replace(&form, &name(FALLBACK), &Expr::Ref(name(PREFIX))));
            }
            _ => others.push(form),
        }
    }
    let table = (levels.iter().filter(|l| l.0 != FALLBACK))
        .flat_map(|(_, operators, _)| operators.iter().cloned().map(Expr::Lit))
        .collect();
    if difference(&rule(grammar, "binary_op")?, &Expr::Alt(table)).is_some() {
        return Err("`binary_op` and the precedence table have different operators".into());
    }
    for (level, operators, groups) in levels {
        let next = Expr::Ref(name(level - 1));
        let operator = Expr::Alt(operators.iter().cloned().map(Expr::Lit).collect());
        let more = |operand: Expr| Box::new(Expr::Seq(vec![operator.clone(), operand]));
        let more = match groups.as_str() {
            "left" => Expr::Star(more(next.clone())),
            "none" => Expr::Opt(more(next.clone())),
            "right" => Expr::Opt(more(Expr::Ref(name(*level)))),
            other => {
                return Err(format!(
                    "level {level} of the precedence table groups {other}"
                ));
            }
        };
        grammar.set(&name(*level), Expr::Seq(vec![next, more]));
    }
    grammar.set(&name(PREFIX), Expr::Alt(others));
    Ok(())
}

/// Writes `postfix` and `built` without left recursion.
fn join_postfix(grammar: &mut Grammar, suffix: &str) -> Result<(), String> {
    let names = [format!("postfix{suffix}"), format!("built{suffix}")];
    let mut two = Grammar::default();
    for name in &names {
        two.set(name, rule(grammar, name)?);
    }
    recursion::eliminate(&mut two)?;
    for (name, body) in two.rules {
        grammar.set(&name, body);
    }
    Ok(())
}

/// A machine that reads what an expression generates.
#[derive(Default)]
struct Machine {
    empty: Vec<Vec<usize>>,
    steps: Vec<Vec<(String, usize)>>,
}

type States = BTreeSet<usize>;

impl Machine {
    fn state(&mut self) -> usize {
        self.empty.push(Vec::new());
        self.steps.push(Vec::new());
        self.empty.len() - 1
    }

    /// Adds what `expr` generates from a state, and gives the state after it.
    fn add(&mut self, expr: &Expr, from: usize) -> usize {
        match expr {
            Expr::Empty => from,
            Expr::Lit(text) => self.step(format!("\"{text}\""), from),
            Expr::Ref(name) | Expr::Call(name, _) => self.step(name.clone(), from),
            Expr::Seq(items) => items.iter().fold(from, |at, item| self.add(item, at)),
            Expr::Alt(items) => {
                let end = self.state();
                for item in items {
                    let last = self.add(item, from);
                    self.empty[last].push(end);
                }
                end
            }
            Expr::Opt(inner) => {
                let end = self.state();
                let last = self.add(inner, from);
                self.empty[last].push(end);
                self.empty[from].push(end);
                end
            }
            Expr::Star(inner) => {
                let again = self.state();
                self.empty[from].push(again);
                let last = self.add(inner, again);
                self.empty[last].push(again);
                again
            }
        }
    }

    fn step(&mut self, symbol: String, from: usize) -> usize {
        let to = self.state();
        self.steps[from].push((symbol, to));
        to
    }

    fn closed(&self, states: impl IntoIterator<Item = usize>) -> States {
        let mut todo: Vec<usize> = states.into_iter().collect();
        let mut all = States::new();
        while let Some(state) = todo.pop() {
            if all.insert(state) {
                todo.extend(&self.empty[state]);
            }
        }
        all
    }

    fn after(&self, states: &States, symbol: &str) -> States {
        let steps = states.iter().flat_map(|s| &self.steps[*s]);
        self.closed(steps.filter(|(s, _)| s == symbol).map(|(_, to)| *to))
    }

    fn symbols<'m>(&'m self, states: &States) -> BTreeSet<&'m str> {
        let steps = states.iter().flat_map(|s| &self.steps[*s]);
        steps.map(|(symbol, _)| symbol.as_str()).collect()
    }
}

/// A shortest word that one of two expressions generates and the other doesn't, and whether it is
/// the first that does.
fn difference(left: &Expr, right: &Expr) -> Option<(Vec<String>, bool)> {
    let mut machine = Machine::default();
    let starts = [machine.state(), machine.state()];
    let ends = [machine.add(left, starts[0]), machine.add(right, starts[1])];
    let first = (machine.closed([starts[0]]), machine.closed([starts[1]]));
    let mut seen = BTreeSet::from([first.clone()]);
    let mut todo = VecDeque::from([(first, Vec::new())]);
    while let Some(((l, r), word)) = todo.pop_front() {
        let accepts = (l.contains(&ends[0]), r.contains(&ends[1]));
        if accepts.0 != accepts.1 {
            return Some((word, accepts.0));
        }
        let symbols = &machine.symbols(&l) | &machine.symbols(&r);
        for symbol in symbols {
            let next = (machine.after(&l, symbol), machine.after(&r, symbol));
            if seen.insert(next.clone()) {
                let mut word = word.clone();
                word.push(symbol.trim_matches('"').to_owned());
                todo.push_back((next, word));
            }
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    fn body(text: &str) -> Expr {
        ebnf::parse_block(&format!("a = {text} ;"))
            .unwrap()
            .remove(0)
            .body
    }

    #[test]
    fn compares_what_expressions_generate() {
        let lists = [r#"[ x { "," x } [ "," ] ]"#, r#"{ x "," } [ x ]"#];
        assert_eq!(difference(&body(lists[0]), &body(lists[1])), None);
        let one = body(r#"x { "," x } [ "," ]"#);
        assert_eq!(difference(&one, &body(lists[1])), Some((vec![], false)));
        let none_last = body(r#"[ x { "," x } ]"#);
        let word = ["x", ","].map(String::from).to_vec();
        assert_eq!(difference(&body(lists[0]), &none_last), Some((word, true)));
    }

    #[test]
    fn reads_the_levels_of_the_operators() {
        let levels = precedence(include_str!("../../../reference/08-expressions.md")).unwrap();
        assert_eq!(levels[5].1, ["|"]);
        assert_eq!(levels[8].1, ["||"]);
        assert_eq!(levels[9], (13, vec!["else".to_owned()], "right".to_owned()));
    }
}
