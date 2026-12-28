//! Which structs of a header are C records, and with what fields (c.records). A struct is one when
//! a record can give each of its members, and when clang puts each member where the record's
//! layout does. Every other struct, and every union, has a handle type.

use super::decls::{Declarations, Member};
use super::probes::Answers;
use super::types::{Type, Types};

/// What the module declares for a struct or a union.
#[derive(Clone, Debug)]
pub(super) enum Form {
    /// A C record, with the name in C and the type of each field.
    Record(Vec<(String, Type)>),
    /// A handle type, and why it isn't a C record when the header shows its members.
    Handle(Option<String>),
}

/// The form of each of [`Declarations::records`].
pub(super) fn forms(types: &Types<'_>, answers: &Answers) -> Vec<Form> {
    let declarations = types.declarations;
    let mut reader = Reader {
        declarations,
        types,
        answers,
        address: (answers.value("address")).map_or(8, |n| u64::try_from(n).unwrap_or(8)),
        found: vec![None; declarations.records.len()],
    };
    (0..declarations.records.len())
        .map(|at| reader.form(at).0)
        .collect()
}

/// The size and the alignment of a type, in bytes.
type Layout = (u64, u64);

struct Reader<'a> {
    declarations: &'a Declarations,
    types: &'a Types<'a>,
    answers: &'a Answers,
    /// The width of an address, in bytes.
    address: u64,
    found: Vec<Option<(Form, Layout)>>,
}

impl Reader<'_> {
    fn form(&mut self, at: usize) -> (Form, Layout) {
        if let Some(found) = &self.found[at] {
            return found.clone();
        }
        let record = &self.declarations.records[at];
        let found = match &record.members {
            None => (Form::Handle(None), (0, 1)),
            Some(_) if record.tag.keyword == "union" => handle("it is a union"),
            Some(members) if members.is_empty() => handle("it has no members"),
            Some(members) => {
                (self.fields(at, members)).unwrap_or_else(|why| (Form::Handle(Some(why)), (0, 1)))
            }
        };
        self.found[at] = Some(found.clone());
        found
    }

    /// The fields of the C record for the struct `at`, with its layout, or why it isn't one.
    fn fields(&mut self, at: usize, members: &[Member]) -> Result<(Form, Layout), String> {
        const ELSEWHERE: &str = "C puts its members where no record holds its fields";
        let mut fields = Vec::new();
        let (mut end, mut align) = (0_u64, 1);
        for (n, member) in members.iter().enumerate() {
            let name = &member.name;
            if name.is_empty() {
                return Err("it has a member without a name".to_owned());
            }
            if member.is_bitfield {
                return Err(format!("`{name}` is a bit-field"));
            }
            let ty = (self.answers.ty(&format!("m_{at}_{n}")))
                .and_then(|node| node.inner.first())
                .map(|node| self.types.read(node))
                .ok_or_else(|| format!("C gives the type of `{name}` no name"))?;
            let (size, needs) = self
                .layout(&ty)
                .map_err(|what| format!("`{name}` is {what}"))?;
            let stands = end.next_multiple_of(needs);
            if self.answers.value(&format!("o_{at}_{n}")) != Some(stands.into()) {
                return Err(ELSEWHERE.to_owned());
            }
            (end, align) = (stands + size, align.max(needs));
            fields.push((name.clone(), ty));
        }
        let size = end.next_multiple_of(align);
        let is = |name: &str, n: u64| self.answers.value(&format!("{name}_{at}")) == Some(n.into());
        if is("s", size) && is("a", align) {
            Ok((Form::Record(fields), (size, align)))
        } else {
            Err(ELSEWHERE.to_owned())
        }
    }

    /// The layout of a member of the type `ty`, or what it is when no record holds it.
    fn layout(&mut self, ty: &Type) -> Result<Layout, String> {
        match ty {
            Type::Bool => Ok((1, 1)),
            Type::Integer(bytes, _) | Type::Float(bytes) => Ok((*bytes, *bytes)),
            Type::Text | Type::Address(..) | Type::Function => Ok((self.address, self.address)),
            Type::Array(_, 0) => Err("an array without a length".to_owned()),
            Type::Array(element, length) => {
                let (size, align) = self.layout(element)?;
                let size = size.checked_mul(*length).ok_or("too large an array")?;
                Ok((size, align))
            }
            Type::Record(at) => match self.form(*at) {
                (Form::Record(_), layout) => Ok(layout),
                (Form::Handle(_), _) => {
                    let keyword = &self.declarations.records[*at].tag.keyword;
                    Err(if keyword == "union" {
                        "a union".to_owned()
                    } else {
                        "a struct that isn't one either".to_owned()
                    })
                }
            },
            Type::Void => Err("`void`".to_owned()),
            Type::Other(name) => Err(format!("of the type `{name}`")),
        }
    }
}

/// A handle type, and why it isn't a C record.
fn handle(why: &str) -> (Form, Layout) {
    (Form::Handle(Some(why.to_owned())), (0, 1))
}
