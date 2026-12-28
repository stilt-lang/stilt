//! The syntax tree that clang prints of a header as JSON (`-ast-dump=json`), read into nodes that
//! each know where they stand. Clang leaves the file and the line out of a location when they are
//! those of the location printed before it, so the nodes are read in the order it prints them.

use std::rc::Rc;

use serde::Deserialize;

/// A node: a declaration, a type, an expression or a comment.
#[derive(Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
#[allow(clippy::struct_excessive_bools)]
pub(super) struct Node {
    pub(super) id: String,
    pub(super) kind: String,
    pub(super) name: String,
    /// What a function is called in an object file, with the target's prefix.
    pub(super) mangled_name: String,
    #[serde(rename = "type")]
    pub(super) ty: Spelled,
    /// The declaration that a type names.
    pub(super) decl: Reference,
    /// `struct` or `union`, of a record.
    pub(super) tag_used: String,
    pub(super) storage_class: String,
    pub(super) qualifiers: String,
    pub(super) is_implicit: bool,
    pub(super) is_invalid: bool,
    pub(super) is_bitfield: bool,
    pub(super) inline: bool,
    pub(super) variadic: bool,
    pub(super) complete_definition: bool,
    /// The length of an array.
    pub(super) size: u64,
    /// The value of a constant expression, in decimal.
    value: serde_json::Value,
    pub(super) inner: Vec<Node>,
    loc: Location,
    range: Range,
    /// Where it stands, after [`parse`].
    #[serde(skip)]
    pub(super) spot: Option<Spot>,
    /// The bytes of its file from its first token to the start of its last one, after [`parse`].
    #[serde(skip)]
    pub(super) bytes: (usize, usize),
}

/// A type as C writes it.
#[derive(Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
pub(super) struct Spelled {
    pub(super) qual_type: String,
}

/// A declaration, by its identity in the tree and its name.
#[derive(Debug, Default, Deserialize)]
#[serde(default)]
pub(super) struct Reference {
    pub(super) id: String,
    pub(super) name: String,
}

#[derive(Debug, Default, Deserialize)]
#[serde(default, rename_all = "camelCase")]
struct Location {
    offset: Option<usize>,
    file: Option<String>,
    line: Option<u32>,
    col: u32,
    /// Where a macro's text gives the token, and where the macro is used.
    spelling_loc: Option<Box<Location>>,
    expansion_loc: Option<Box<Location>>,
}

#[derive(Debug, Default, Deserialize)]
#[serde(default)]
struct Range {
    begin: Location,
    end: Location,
}

/// A place in a file, by the path that clang found the file at.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Spot {
    pub(super) file: Rc<str>,
    pub(super) line: u32,
    pub(super) col: u32,
}

/// The tree that `json` holds.
pub(super) fn parse(json: &[u8]) -> Result<Node, String> {
    let mut reader = serde_json::Deserializer::from_slice(json);
    // An expression nests as deep as a header writes it. Commands run on a stack that holds it.
    reader.disable_recursion_limit();
    let mut tree = Node::deserialize(&mut reader).map_err(|e| e.to_string())?;
    tree.locate(&mut Spot {
        file: "".into(),
        line: 0,
        col: 0,
    });
    Ok(tree)
}

impl Node {
    /// The value of the constant expression that this node is, or that it only converts.
    pub(super) fn constant(&self) -> Option<i128> {
        if self.kind == "ConstantExpr" {
            return self.value.as_str()?.parse().ok();
        }
        self.inner.iter().find_map(Node::constant)
    }

    /// Gives each node its place, in the order in which clang prints them, from the place `last`
    /// printed before it.
    fn locate(&mut self, last: &mut Spot) {
        self.spot = self.loc.place(last).map(|(spot, _)| spot);
        let begin = self.range.begin.place(last).map_or(0, |(_, at)| at);
        let end = self.range.end.place(last).map_or(0, |(_, at)| at);
        self.bytes = (begin, end);
        for child in &mut self.inner {
            child.locate(last);
        }
    }
}

impl Location {
    /// The place, where the macro that gives it is used if one does, and its offset in its file.
    fn place(&self, last: &mut Spot) -> Option<(Spot, usize)> {
        if let (Some(spelling), Some(expansion)) = (&self.spelling_loc, &self.expansion_loc) {
            spelling.place(last);
            return expansion.place(last);
        }
        let offset = self.offset?;
        if let Some(file) = &self.file {
            last.file = file.as_str().into();
        }
        if let Some(line) = self.line {
            last.line = line;
        }
        last.col = self.col;
        Some((last.clone(), offset))
    }
}
