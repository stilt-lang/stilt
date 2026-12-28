//! What a header alone doesn't say, asked of clang in C written after it: the tree of each
//! function's and each member's type, where each member stands, the width and the sign of each
//! number, and the value of each macro.

use std::collections::HashMap;
use std::fmt::Write as _;

use super::decls::{Declarations, Tag};
use super::source::Source;
use super::tree::Node;
use super::types::{NUMBERS, Type, Types};

/// The C that asks about `declarations` and about the macros `macros` of `source`, by name.
///
/// Each question is a `typedef` or an enumeration of its own, since clang goes on after one that
/// it rejects, such as that of a macro which is no expression.
pub(super) fn questions(source: &Source, macros: &[&str], declarations: &Declarations) -> String {
    let mut c = String::from("\n");
    for (n, name) in macros.iter().enumerate() {
        constant(&mut c, &format!("c_{n}"), &format!("({name})"));
        typed(&mut c, &format!("t_{n}"), &format!("((void)0, ({name}))"));
    }
    // From here on, a name is the one that the header declares, never a macro.
    for name in named(declarations).filter(|n| source.macros.contains_key(*n)) {
        let _ = writeln!(c, "#undef {name}");
    }
    for (n, number) in NUMBERS.iter().enumerate() {
        constant(&mut c, &format!("n_{n}"), &width(number));
    }
    constant(&mut c, "address", "sizeof(void *)");
    for (n, enumeration) in declarations.enumerations.iter().enumerate() {
        if let Some(spelled) = declarations.spelled(&enumeration.tag) {
            constant(&mut c, &format!("e_{n}"), &width(&spelled));
        }
    }
    for (n, function) in declarations.functions.iter().enumerate() {
        typed(&mut c, &format!("f_{n}"), &function.name);
    }
    for (n, record) in declarations.records.iter().enumerate() {
        let spelled = declarations.spelled(&record.tag);
        let (Some(members), Some(spelled)) = (&record.members, spelled) else {
            continue;
        };
        constant(&mut c, &format!("s_{n}"), &format!("sizeof({spelled})"));
        constant(&mut c, &format!("a_{n}"), &format!("_Alignof({spelled})"));
        for (m, member) in members.iter().enumerate() {
            if member.is_bitfield || member.name.is_empty() {
                continue;
            }
            let name = &member.name;
            typed(
                &mut c,
                &format!("m_{n}_{m}"),
                &format!("(({spelled} *)0)->{name}"),
            );
            let offset = format!("__builtin_offsetof({spelled}, {name})");
            constant(&mut c, &format!("o_{n}_{m}"), &offset);
        }
    }
    c
}

/// Every name that the questions about `declarations` hold.
fn named(declarations: &Declarations) -> impl Iterator<Item = &str> {
    let functions = declarations.functions.iter().map(|f| f.name.as_str());
    let records = declarations.records.iter().map(|r| &r.tag);
    let tags = records.chain(declarations.enumerations.iter().map(|e| &e.tag));
    let tags = tags.flat_map(|t| {
        let typedef = t.typedef.as_ref().map(|(name, _)| name.as_str());
        [Some(t.name.as_str()), typedef].into_iter().flatten()
    });
    let members = declarations
        .records
        .iter()
        .flat_map(|r| r.members.iter().flatten());
    functions
        .chain(tags)
        .chain(members.map(|m| m.name.as_str()))
}

/// Asks for the value of an integer constant expression.
fn constant(c: &mut String, name: &str, expression: &str) {
    let _ = writeln!(c, "enum {{ stilt_{name} = {expression} }};");
}

/// Asks for the type of an expression.
fn typed(c: &mut String, name: &str, expression: &str) {
    let _ = writeln!(c, "typedef __typeof__({expression}) stilt_{name};");
}

/// The width in bytes of the number `spelled`, twice, and 1 more when it has a sign.
fn width(spelled: &str) -> String {
    format!("sizeof({spelled}) * 2 + (({spelled})-1 < ({spelled})0)")
}

/// What clang answered.
#[derive(Debug, Default)]
pub(super) struct Answers {
    values: HashMap<String, i128>,
    /// The `typedef`s of the types asked for.
    types: HashMap<String, Node>,
}

impl Answers {
    /// The answers in `nodes`, the declarations that the questions make.
    pub(super) fn read(nodes: Vec<Node>) -> Self {
        let mut answers = Self::default();
        for node in nodes {
            let value = |n: &Node| Some((n.name.clone(), n.constant()?));
            match node.kind.as_str() {
                "EnumDecl" => answers.values.extend(node.inner.iter().filter_map(value)),
                "TypedefDecl" if !node.is_invalid => {
                    answers.types.insert(node.name.clone(), node);
                }
                _ => {}
            }
        }
        answers
    }

    /// The value asked for under `name`.
    pub(super) fn value(&self, name: &str) -> Option<i128> {
        self.values.get(&format!("stilt_{name}")).copied()
    }

    /// The type asked for under `name`.
    pub(super) fn ty(&self, name: &str) -> Option<&Node> {
        self.types.get(&format!("stilt_{name}"))
    }

    /// The types of [`NUMBERS`].
    fn numbers(&self) -> HashMap<&'static str, Type> {
        let number = |(n, &name): (usize, &&'static str)| {
            let (bytes, signed) = self.width(&format!("n_{n}"))?;
            let ty = match (name, bytes) {
                ("float" | "double" | "long double", 4 | 8) => Type::Float(bytes),
                ("long double", _) => return None,
                _ => Type::Integer(bytes, signed),
            };
            Some((name, ty))
        };
        NUMBERS.iter().enumerate().filter_map(number).collect()
    }

    /// What tells the types of `declarations` apart.
    pub(super) fn types<'a>(&self, declarations: &'a Declarations) -> Types<'a> {
        let integer = |n| {
            let (bytes, signed) = self.width(&format!("e_{n}"))?;
            Some((n, Type::Integer(bytes, signed)))
        };
        Types {
            declarations,
            numbers: self.numbers(),
            enumerations: (0..declarations.enumerations.len())
                .filter_map(integer)
                .collect(),
        }
    }

    /// Adds to `declarations` each struct and union that only a function's parameters name.
    pub(super) fn add_undeclared(&self, declarations: &mut Declarations) {
        for n in 0..declarations.functions.len() {
            let spot = declarations.functions[n].spot.clone();
            let mut waiting: Vec<&Node> = self.ty(&format!("f_{n}")).into_iter().collect();
            while let Some(node) = waiting.pop() {
                waiting.extend(&node.inner);
                if node.kind == "RecordType" && declarations.record_of(node).is_none() {
                    declarations.add_undeclared(node, &spot);
                }
            }
        }
    }

    /// The width in bytes that [`width`] asked for under `name`, and whether there is a sign.
    fn width(&self, name: &str) -> Option<(u64, bool)> {
        let twice = u64::try_from(self.value(name)?).ok()?;
        Some((twice / 2, twice % 2 == 1))
    }
}

impl Declarations {
    /// How C writes the type that `tag` names, when it can.
    fn spelled(&self, tag: &Tag) -> Option<String> {
        if !tag.name.is_empty() {
            return Some(format!("{} {}", tag.keyword, tag.name));
        }
        if let Some((name, between)) = &tag.typedef {
            let stars = "*".repeat(*between);
            return Some(match between {
                0 => name.clone(),
                _ => format!("__typeof__({stars}*({name} *)0)"),
            });
        }
        let (record, member, between) = tag.held.as_ref()?;
        let holder = self.spelled(&self.records[*record].tag)?;
        let stars = "*".repeat((*between)?);
        Some(format!("__typeof__({stars}(({holder} *)0)->{member})"))
    }
}
