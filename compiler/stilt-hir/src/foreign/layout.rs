//! What C holds, and where it holds each part of it (c.records): the one rule of the layout of a
//! struct, which the checks, the facts and the back ends read. The rule asks only how wide the
//! target's addresses are, since a number, a `bool` and an address align to their size on every
//! target.

use std::collections::HashMap;
use std::rc::Rc;

use crate::decls::{Lookup, TypeDefInfo, TypeInfo};
use crate::exports::CType;
use crate::hir::{Item, Name, Ty, Value};

/// The width in bytes of the addresses that the limit on a type's size is counted with
/// (c.records), so that a program has the same errors for every target.
pub const WIDEST_ADDRESS: u64 = 8;

/// Sizes from here on belong to no type that C holds (c.records).
const SIZES: u64 = 1 << 63;

/// How C holds the values of a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The bytes of a value, a multiple of its alignment.
    pub size: u64,
    /// The alignment of a value, in bytes.
    pub align: u64,
    /// What it is made of.
    pub form: Form,
}

/// What C holds a value as.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Form {
    /// A number, a `bool` or an address.
    Scalar(CType),
    /// An array's elements, one after another, and how many.
    Elements(Rc<Layout>, u64),
    /// The members of a struct, a record's fields in their order.
    Members(Vec<Member>),
}

/// A member of a struct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    /// The field's name.
    pub name: Name,
    /// Where it stands, in bytes from the start of the struct.
    pub offset: u64,
    /// How C holds it.
    pub layout: Rc<Layout>,
}

/// Why C doesn't hold a type (c.types-c-takes).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// A record's first field that C can't hold, and the field's type.
    Field(Item, Name, Ty),
    /// A record without fields, a handle type.
    Handle(Item),
    /// The type itself.
    Whole,
}

/// Whether `item` is the type `name` of `std.c`.
#[must_use]
pub fn is_c(item: &Item, name: &str) -> bool {
    item.home.as_str() == "std.c" && item.name.as_str() == name
}

fn is_array(item: &Item) -> bool {
    item.home.as_str() == "std.array" && item.name.as_str() == "Array"
}

/// The fields of a declared record without generics, the only records that C knows.
fn fields<'a>(decls: &'a dyn Lookup, item: &Item) -> Option<&'a [(Name, Ty)]> {
    match decls.type_info(item) {
        Some(TypeInfo {
            params,
            def: TypeDefInfo::Record(fields),
            ..
        }) if params.is_empty() && !item.is_record() => Some(fields),
        _ => None,
    }
}

/// How C holds the values of a type that `read` takes (c.element-types), with addresses of
/// `address` bytes: a number, `bool`, an address or a C record. `None` for any other. A type with
/// an error is held, since its error is reported (errors.error-type).
#[must_use]
pub fn layout(decls: &dyn Lookup, t: &Ty, address: u64) -> Option<Rc<Layout>> {
    if matches!(t, Ty::Con(item, _) if is_array(item)) {
        return None;
    }
    Rule::new(decls, address).settled(t)
}

/// Whether a `c.Ptr` that C takes may point at `t` (c.types-c-takes): at a type that [`layout`]
/// takes, `()` or a handle type.
#[must_use]
pub fn points(decls: &dyn Lookup, t: &Ty) -> bool {
    Rule::new(decls, WIDEST_ADDRESS).pointee(t)
}

/// Whether a type is a declared record without generics, whatever its fields.
#[must_use]
pub fn is_record(decls: &dyn Lookup, t: &Ty) -> bool {
    matches!(t, Ty::Con(item, args) if args.is_empty() && fields(decls, item).is_some())
}

/// Whether the type is a C record (c.records), whose lists are lent to C as copies
/// (c.lending-methods).
#[must_use]
pub fn is_c_record(decls: &dyn Lookup, t: &Ty) -> bool {
    is_record(decls, t) && layout(decls, t, WIDEST_ADDRESS).is_some()
}

/// Why C doesn't hold a type that [`layout`] gives `None` for.
#[must_use]
pub fn refusal(decls: &dyn Lookup, t: &Ty) -> Refusal {
    let Ty::Con(item, args) = t else {
        return Refusal::Whole;
    };
    match fields(decls, item).filter(|_| args.is_empty()) {
        None => Refusal::Whole,
        Some([]) => Refusal::Handle(item.clone()),
        Some(all) => all
            .iter()
            .find(|(_, t)| {
                let mut rule = Rule::new(decls, WIDEST_ADDRESS);
                rule.known.insert(item.clone(), Met::Placing(0));
                rule.settled(t).is_none()
            })
            .map_or(Refusal::Whole, |(name, t)| {
                Refusal::Field(item.clone(), *name, t.clone())
            }),
    }
}

/// What the rule knows of a record that it met.
enum Met {
    /// Its fields are being placed, inside this many arrays.
    Placing(usize),
    /// Its layout.
    Placed(Rc<Layout>),
}

/// The rule, while it computes one type's layout.
struct Rule<'a> {
    decls: &'a dyn Lookup,
    address: u64,
    /// Each record met so far.
    known: HashMap<Item, Met>,
    /// How many arrays the type being placed stands in.
    arrays: usize,
    /// What the addresses met so far point at, which waits until no record's fields are being
    /// placed, since it may hold a record that points at it.
    pointed: Vec<Ty>,
}

/// The first multiple of `align` from `at` on, unless no type that C holds is so large.
fn up(at: u64, align: u64) -> Option<u64> {
    at.checked_next_multiple_of(align).filter(|&n| n < SIZES)
}

/// A number, a `bool` or an address, which aligns to its size.
fn scalar(t: CType, address: u64) -> Rc<Layout> {
    let size = match t {
        CType::I8 | CType::U8 | CType::Bool => 1,
        CType::I16 | CType::U16 => 2,
        CType::I32 | CType::U32 | CType::F32 => 4,
        CType::I64 | CType::U64 | CType::F64 => 8,
        CType::Ptr => address,
    };
    Rc::new(Layout {
        size,
        align: size,
        form: Form::Scalar(t),
    })
}

/// The layout of a type with an error, or of a record inside itself with no array between, which is
/// E0309: no program with one runs.
fn unknown() -> Rc<Layout> {
    Rc::new(Layout {
        size: 0,
        align: 1,
        form: Form::Members(Vec::new()),
    })
}

impl<'a> Rule<'a> {
    fn new(decls: &'a dyn Lookup, address: u64) -> Self {
        Self {
            decls,
            address,
            known: HashMap::new(),
            arrays: 0,
            pointed: Vec::new(),
        }
    }

    /// The layout of `t`, when C takes all that its addresses point at.
    fn settled(&mut self, t: &Ty) -> Option<Rc<Layout>> {
        let layout = self.held(t)?;
        self.addresses().then_some(layout)
    }

    /// c.types-c-takes: whether a `c.Ptr` in a foreign function's signature points at `t`.
    fn pointee(&mut self, t: &Ty) -> bool {
        self.pointed.push(t.clone());
        self.addresses()
    }

    /// Whether C takes all that the addresses met so far point at.
    fn addresses(&mut self) -> bool {
        while let Some(t) = self.pointed.pop() {
            if !self.points_at(&t) {
                return false;
            }
        }
        true
    }

    fn held(&mut self, t: &Ty) -> Option<Rc<Layout>> {
        let (item, args) = match t {
            Ty::Error => return Some(unknown()),
            Ty::Con(item, args) => (item, args.as_slice()),
            _ => return None,
        };
        match args {
            [] if item.home.as_str() == crate::scope::PRELUDE => {
                CType::of(item.name.as_str()).map(|t| scalar(t, self.address))
            }
            [] if is_c(item, "Str") => Some(scalar(CType::Ptr, self.address)),
            [] => self.record(item),
            [inner] if is_c(item, "Ptr") => {
                self.pointed.push(inner.clone());
                Some(scalar(CType::Ptr, self.address))
            }
            [elem, size] if is_array(item) => self.elements(elem, size),
            _ => None,
        }
    }

    /// c.records: an array of at least one element, each after the one before.
    fn elements(&mut self, elem: &Ty, size: &Ty) -> Option<Rc<Layout>> {
        self.arrays += 1;
        let elem = self.held(elem);
        self.arrays -= 1;
        let elem = elem?;
        let n = match size {
            Ty::Error => return Some(unknown()),
            Ty::Value(Value::Int(n)) => u64::try_from(*n).ok().filter(|&n| n > 0)?,
            _ => return None,
        };
        Some(Rc::new(Layout {
            size: elem.size.checked_mul(n).filter(|&n| n < SIZES)?,
            align: elem.align,
            form: Form::Elements(elem, n),
        }))
    }

    /// The layout of a record, computed once for all its places. A record inside itself has no size
    /// (c.records): through an array it is `None`, and otherwise it is E0309
    /// (declarations.recursive-types).
    fn record(&mut self, item: &Item) -> Option<Rc<Layout>> {
        match self.known.get(item) {
            Some(Met::Placed(layout)) => return Some(Rc::clone(layout)),
            Some(Met::Placing(arrays)) => return (self.arrays == *arrays).then(unknown),
            None => {}
        }
        let fields = fields(self.decls, item).filter(|f| !f.is_empty())?;
        self.known.insert(item.clone(), Met::Placing(self.arrays));
        let layout = self.members(fields)?;
        self.known
            .insert(item.clone(), Met::Placed(Rc::clone(&layout)));
        Some(layout)
    }

    /// c.records: each field at the first multiple of its alignment after the field before it,
    /// and the whole a multiple of the greatest.
    fn members(&mut self, fields: &[(Name, Ty)]) -> Option<Rc<Layout>> {
        let (mut end, mut align) = (0u64, 1);
        let mut members = Vec::with_capacity(fields.len());
        for (name, t) in fields {
            let layout = self.held(t)?;
            let offset = up(end, layout.align)?;
            end = offset.checked_add(layout.size).filter(|&n| n < SIZES)?;
            align = align.max(layout.align);
            members.push(Member {
                name: *name,
                offset,
                layout,
            });
        }
        Some(Rc::new(Layout {
            size: up(end, align)?,
            align,
            form: Form::Members(members),
        }))
    }

    /// Whether an address may point at `t`, but for what the addresses in it point at.
    fn points_at(&mut self, t: &Ty) -> bool {
        match t {
            Ty::Tuple(ts) => ts.is_empty(),
            Ty::Con(item, _) if is_array(item) => false,
            Ty::Con(item, args)
                if args.is_empty() && fields(self.decls, item).is_some_and(<[_]>::is_empty) =>
            {
                true
            }
            _ => self.held(t).is_some(),
        }
    }
}

#[cfg(test)]
mod tests;
