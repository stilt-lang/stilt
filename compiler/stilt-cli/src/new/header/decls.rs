//! What a header declares, read from the tree that clang prints of it: the functions and
//! variables that count, and every struct, union and enumeration, since a function of the header
//! may name one of another header.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use super::tree::{Node, Spot};

/// A doc comment: its file, and the bytes from the end of its opening mark to its last word.
#[derive(Clone, Debug)]
pub(super) struct Doc {
    pub(super) file: Rc<str>,
    pub(super) bytes: (usize, usize),
}

/// A function that counts.
#[derive(Debug)]
pub(super) struct Function {
    pub(super) name: String,
    /// Its name in an object file, with the target's prefix.
    pub(super) mangled: String,
    /// The names of its parameters, empty for one without.
    pub(super) parameters: Vec<String>,
    /// Whether it is `inline` or `static`, so that no library holds it.
    pub(super) inline: bool,
    pub(super) spot: Spot,
    pub(super) doc: Option<Doc>,
}

/// How C names a struct, a union or an enumeration.
#[derive(Debug, Default)]
pub(super) struct Tag {
    /// `struct`, `union` or `enum`.
    pub(super) keyword: String,
    /// The tag, or nothing.
    pub(super) name: String,
    /// The first `typedef` of it, or without a tag of an address of it, and how many addresses
    /// and arrays stand between the two.
    pub(super) typedef: Option<(String, usize)>,
    /// The struct and the member that hold it, when it is declared there without a tag, and how
    /// many addresses and arrays stand between the member and it, when that can be told.
    pub(super) held: Option<(usize, String, Option<usize>)>,
}

/// A struct or a union.
#[derive(Debug)]
pub(super) struct Record {
    pub(super) tag: Tag,
    /// Its members, when the header shows them.
    pub(super) members: Option<Vec<Member>>,
    pub(super) spot: Option<Spot>,
    pub(super) doc: Option<Doc>,
}

/// A member of a struct or a union.
#[derive(Debug)]
pub(super) struct Member {
    /// Its name, or nothing for a struct or a union whose members stand for it.
    pub(super) name: String,
    pub(super) is_bitfield: bool,
}

/// An enumeration.
#[derive(Debug)]
pub(super) struct Enumeration {
    pub(super) tag: Tag,
    pub(super) constants: Vec<Constant>,
}

/// A constant of an enumeration.
#[derive(Debug)]
pub(super) struct Constant {
    pub(super) name: String,
    pub(super) value: i128,
    /// The type that C gives it.
    pub(super) ty: String,
    pub(super) spot: Option<Spot>,
    pub(super) doc: Option<Doc>,
}

/// What a header and those it includes declare.
#[derive(Debug, Default)]
pub(super) struct Declarations {
    pub(super) functions: Vec<Function>,
    /// The variables that count, with where they are declared.
    pub(super) variables: Vec<(String, Spot)>,
    pub(super) records: Vec<Record>,
    pub(super) enumerations: Vec<Enumeration>,
    /// The record that each declaration of one declares, by the declaration's identity, and by the
    /// tag.
    record_ids: HashMap<String, usize>,
    /// The enumeration that each declaration of one declares, in the same way.
    enumeration_ids: HashMap<String, usize>,
}

/// The files that declare a function, a variable or a type.
pub(super) fn declaring(tree: &Node) -> HashSet<Rc<str>> {
    let kinds = [
        "FunctionDecl",
        "VarDecl",
        "RecordDecl",
        "EnumDecl",
        "TypedefDecl",
    ];
    (tree.inner.iter())
        .filter(|n| !n.is_implicit && kinds.contains(&n.kind.as_str()))
        .filter_map(|n| Some(Rc::clone(&n.spot.as_ref()?.file)))
        .collect()
}

impl Declarations {
    /// The declarations of `tree`, with the functions and variables of the files that `counts`.
    pub(super) fn read(tree: &Node, counts: &dyn Fn(&str) -> bool) -> Self {
        let mut found = Self::default();
        for node in tree.inner.iter().filter(|n| !n.is_implicit) {
            let own = node.spot.as_ref().filter(|s| counts(&s.file));
            match (node.kind.as_str(), own) {
                ("FunctionDecl", Some(spot)) => found.function(node, spot),
                ("VarDecl", Some(spot)) => {
                    if found.variables.iter().all(|(name, _)| *name != node.name) {
                        found.variables.push((node.name.clone(), spot.clone()));
                    }
                }
                ("RecordDecl", _) => {
                    found.record(node);
                }
                ("EnumDecl", _) => {
                    found.enumeration(node);
                }
                ("TypedefDecl", _) => found.typedef(node),
                _ => {}
            }
        }
        found
    }

    /// The record that the type `node`, of the kind `RecordType`, names.
    pub(super) fn record_of(&self, node: &Node) -> Option<usize> {
        let by_id = self.record_ids.get(&node.decl.id);
        let tag = || self.record_ids.get(&node.ty.qual_type);
        by_id.or_else(tag).copied()
    }

    /// The enumeration that the type `node`, of the kind `EnumType`, names.
    pub(super) fn enumeration_of(&self, node: &Node) -> Option<usize> {
        let by_id = self.enumeration_ids.get(&node.decl.id);
        let tag = || self.enumeration_ids.get(&node.ty.qual_type);
        by_id.or_else(tag).copied()
    }

    /// Adds the record that only a function's parameter declares, by its tag.
    pub(super) fn add_undeclared(&mut self, node: &Node, spot: &Spot) {
        let Some((keyword, name)) = node.ty.qual_type.split_once(' ') else {
            return;
        };
        let at = self.records.len();
        self.record_ids.insert(node.ty.qual_type.clone(), at);
        self.records.push(Record {
            tag: Tag {
                keyword: keyword.to_owned(),
                name: name.to_owned(),
                ..Tag::default()
            },
            members: None,
            spot: Some(spot.clone()),
            doc: None,
        });
    }

    /// What a comment calls the type that `tag` names, by its first `typedef`, its tag, or the
    /// member that holds it.
    pub(super) fn c_name(&self, tag: &Tag) -> String {
        match (&tag.typedef, &tag.held) {
            (Some((name, 0)), _) => format!("C's `{name}`"),
            (Some((name, _)), _) => format!("What C's `{name}` points at"),
            (None, Some((holder, member, _))) if tag.name.is_empty() => {
                let holder = self.c_name(&self.records[*holder].tag);
                format!("The type of the member `{member}` of {holder}")
            }
            _ => format!("C's `{} {}`", tag.keyword, tag.name),
        }
    }

    fn function(&mut self, node: &Node, spot: &Spot) {
        let named = |n: &&Node| n.kind == "ParmVarDecl";
        let parameters: Vec<String> = (node.inner.iter().filter(named))
            .map(|n| n.name.clone())
            .collect();
        let inline = node.inline || node.storage_class == "static";
        // A function declared twice is the first, with what only the other says of it.
        if let Some(first) = self.functions.iter_mut().find(|f| f.name == node.name) {
            first.inline |= inline;
            first.doc = first.doc.take().or_else(|| doc(node));
            if first.parameters.iter().all(String::is_empty) {
                first.parameters = parameters;
            }
            return;
        }
        self.functions.push(Function {
            name: node.name.clone(),
            mangled: node.mangled_name.clone(),
            parameters,
            inline,
            spot: spot.clone(),
            doc: doc(node),
        });
    }

    /// The record that `node` declares, and those declared inside it.
    fn record(&mut self, node: &Node) -> usize {
        let key = tagged(&node.tag_used, &node.name);
        let known = key.as_ref().and_then(|k| self.record_ids.get(k)).copied();
        let at = known.unwrap_or(self.records.len());
        if known.is_none() {
            self.records.push(Record {
                tag: Tag {
                    keyword: node.tag_used.clone(),
                    name: node.name.clone(),
                    ..Tag::default()
                },
                members: None,
                spot: node.spot.clone(),
                doc: None,
            });
        }
        self.record_ids.extend(key.map(|k| (k, at)));
        self.record_ids.insert(node.id.clone(), at);
        let record = &mut self.records[at];
        record.doc = record.doc.take().or_else(|| doc(node));
        if node.complete_definition {
            record.spot.clone_from(&node.spot);
            let members = self.members(node, at);
            self.records[at].members = Some(members);
        }
        at
    }

    /// The members of the record `at` that `node` defines.
    fn members(&mut self, node: &Node, at: usize) -> Vec<Member> {
        let mut members = Vec::new();
        // The record or the enumeration without a tag that the next member's type names.
        let (mut record, mut enumeration) = (None, None);
        for child in &node.inner {
            match child.kind.as_str() {
                "RecordDecl" => {
                    let at = self.record(child);
                    record = child.name.is_empty().then_some(at);
                }
                "EnumDecl" => {
                    let at = self.enumeration(child);
                    enumeration = child.name.is_empty().then_some(at);
                }
                "FieldDecl" => {
                    let held = || Some((at, child.name.clone(), between(&child.ty.qual_type)));
                    if let Some(r) = record.take() {
                        self.records[r].tag.held = held();
                    }
                    if let Some(e) = enumeration.take() {
                        self.enumerations[e].tag.held = held();
                    }
                    members.push(Member {
                        name: child.name.clone(),
                        is_bitfield: child.is_bitfield,
                    });
                }
                _ => {}
            }
        }
        members
    }

    fn enumeration(&mut self, node: &Node) -> usize {
        let key = tagged("enum", &node.name);
        let known = key.as_ref().and_then(|k| self.enumeration_ids.get(k));
        let at = known.copied().unwrap_or(self.enumerations.len());
        if at == self.enumerations.len() {
            self.enumerations.push(Enumeration {
                tag: Tag {
                    keyword: "enum".to_owned(),
                    name: node.name.clone(),
                    ..Tag::default()
                },
                constants: Vec::new(),
            });
        }
        self.enumeration_ids.extend(key.map(|k| (k, at)));
        self.enumeration_ids.insert(node.id.clone(), at);
        let mut next = 0;
        for child in node.inner.iter().filter(|n| n.kind == "EnumConstantDecl") {
            let value = child.constant().unwrap_or(next);
            next = value + 1;
            self.enumerations[at].constants.push(Constant {
                name: child.name.clone(),
                value,
                ty: child.ty.qual_type.clone(),
                spot: child.spot.clone(),
                doc: doc(child),
            });
        }
        at
    }

    /// Names the record or the enumeration that `node`, a `typedef`, gives a name to.
    fn typedef(&mut self, node: &Node) {
        let Some((named, depth)) = node.inner.first().and_then(|n| directly(n, 0)) else {
            return;
        };
        let record = self.record_of(named);
        let tag = if let Some(at) = record {
            &mut self.records[at].tag
        } else if let Some(at) = self.enumeration_of(named) {
            &mut self.enumerations[at].tag
        } else {
            return;
        };
        let better = match tag.typedef {
            None => depth == 0 || tag.name.is_empty(),
            Some((_, before)) => depth == 0 && before > 0,
        };
        if better {
            tag.typedef = Some((node.name.clone(), depth));
            if let Some(at) = record {
                let record = &mut self.records[at];
                record.doc = record.doc.take().or_else(|| doc(node));
            }
        }
    }
}

/// How C writes a type by its tag, when it has one.
fn tagged(keyword: &str, name: &str) -> Option<String> {
    (!name.is_empty()).then(|| format!("{keyword} {name}"))
}

/// The record or the enumeration that the type `node` is, or is an address or an array of, with
/// no other `typedef` between, and how many of these stand between.
fn directly(node: &Node, depth: usize) -> Option<(&Node, usize)> {
    let last = node.inner.last();
    match node.kind.as_str() {
        "RecordType" | "EnumType" => Some((node, depth)),
        "PointerType" | "ConstantArrayType" | "IncompleteArrayType" => directly(last?, depth + 1),
        "ElaboratedType" | "ParenType" | "AttributedType" | "QualType" => directly(last?, depth),
        _ => None,
    }
}

/// How many addresses and arrays stand between a member of the type `spelled` and the type
/// without a tag that its text names in parentheses, as `struct (unnamed at a.h:3:1) *[2]`.
fn between(spelled: &str) -> Option<usize> {
    let (_, tail) = spelled.rsplit_once(')')?;
    (!spelled.contains("(*")).then(|| tail.matches(['*', '[']).count())
}

/// The doc comment that clang attaches to a declaration.
fn doc(node: &Node) -> Option<Doc> {
    let comment = node.inner.iter().find(|n| n.kind == "FullComment")?;
    Some(Doc {
        file: Rc::clone(&comment.spot.as_ref()?.file),
        bytes: comment.bytes,
    })
}

impl Tag {
    /// Whether nothing names it, neither a tag, a `typedef` nor a member.
    pub(super) fn is_unnamed(&self) -> bool {
        self.name.is_empty() && self.typedef.is_none() && self.held.is_none()
    }
}
