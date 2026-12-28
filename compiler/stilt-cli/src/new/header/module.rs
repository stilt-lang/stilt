//! The text of the module of a header: its first line, what it imports, its items and what it
//! leaves out, with each name in Stilt's case (c.header-names).

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

use super::Read;
use super::items::{Item, LeftOut, What};
use super::names::{self, Taken};
use super::records::Form;
use super::types::Type;

/// The names of the prelude, which no module gives to an item of its own.
#[derive(Clone, Debug)]
pub(super) struct Prelude {
    pub(super) types: Taken,
    pub(super) values: Taken,
}

/// The module that starts with the comment `first` and holds `items`.
pub(super) fn text(
    first: &str,
    read: &Read<'_>,
    (items, left_out): (&[Item], &[LeftOut]),
    prelude: Prelude,
) -> Result<String, String> {
    let imports = imports(read, items);
    let mut module = Module {
        read,
        imports: imports.iter().map(|&m| m.to_owned()).collect(),
        types: prelude.types,
        values: prelude.values,
        records: HashMap::new(),
    };
    for import in &module.imports {
        module.values.take(import.clone());
    }
    for item in items {
        if let What::Record(at) = item.what {
            let name = module.types.take(module.record_name(at));
            module.records.insert(at, name);
        }
    }
    let mut text = format!("// {first}\n");
    for (n, import) in imports.iter().enumerate() {
        let gap = if n == 0 { "\n" } else { "" };
        let _ = writeln!(text, "{gap}use std.{import}");
    }
    // The kind of the item before, when no comment documents it.
    let mut before = None;
    for item in items {
        let (declaration, constant) = module.declaration(&item.what);
        let mut doc = item.doc.clone();
        if let Some(line) = pointing_at_const(&constant) {
            doc.extend((!doc.is_empty()).then(String::new));
            doc.push(line);
        }
        // Declarations of one kind that no comment documents stand on lines next to each other.
        let kind = doc.is_empty().then_some(std::mem::discriminant(&item.what));
        text.push_str(if kind.is_some() && kind == before {
            ""
        } else {
            "\n"
        });
        for line in &doc {
            let _ = writeln!(text, "{}", format!("/// {line}").trim_end());
        }
        let _ = writeln!(text, "{declaration}");
        before = kind;
    }
    if !left_out.is_empty() {
        text.push_str("\n// Left out:\n");
        for LeftOut { name, why, .. } in left_out {
            let _ = writeln!(text, "// - `{name}` {why}.");
        }
    }
    stilt_fmt::format(text.as_bytes()).map_err(|e| crate::bug::internal(format!("{e:?}\n{text}")))
}

/// The line of a doc comment that says which of a declaration's addresses, `names`, C declares to
/// be of `const` values, which a `c.Ptr` doesn't show.
fn pointing_at_const(names: &[String]) -> Option<String> {
    let (last, others) = names.split_last()?;
    let verb = if others.is_empty() { "points" } else { "point" };
    let names = match others {
        [] => last.clone(),
        _ => format!("{} and {last}", others.join(", ")),
    };
    Some(format!("In C, {names} {verb} at `const` values."))
}

struct Module<'a> {
    read: &'a Read<'a>,
    /// The names that `use` binds.
    imports: Vec<String>,
    types: Taken,
    values: Taken,
    /// The name of each struct and union that has one.
    records: HashMap<usize, String>,
}

impl Module<'_> {
    /// The declaration of `what`, and what C declares in it to point at `const` values.
    fn declaration(&mut self, what: &What) -> (String, Vec<String>) {
        match what {
            What::Function {
                name,
                symbol,
                parameters,
                result,
            } => self.function((name, symbol), parameters, result),
            What::Record(at) => self.record(*at),
            What::Constant { name, ty, value } => {
                let name = self.values.take(names::capitals(name));
                let value = match ty {
                    Type::Bool => (*value != 0).to_string(),
                    _ => value.to_string(),
                };
                let text = format!("pub const {name}: {} = {value}", self.shown(ty));
                (text, Vec::new())
            }
        }
    }

    fn function(
        &mut self,
        (name, symbol): (&str, &str),
        parameters: &[(String, Type)],
        result: &Type,
    ) -> (String, Vec<String>) {
        let name = self.values.take(names::snake(name));
        // A parameter can't take the name of an imported module, nor be named `escaping`.
        let mut taken = Taken::new(self.imports.iter().cloned().chain(["escaping".to_owned()]));
        let mut constant = Vec::new();
        let parameters: Vec<String> = (parameters.iter().enumerate())
            .map(|(n, (parameter, ty))| {
                let own = if names::has_letter(parameter) {
                    names::snake(parameter)
                } else {
                    format!("arg{}", n + 1)
                };
                let own = taken.take(own);
                constant.extend(is_of_const(ty).then(|| format!("`{own}`")));
                format!("{own}: {}", self.shown(ty))
            })
            .collect();
        let mut text = format!("pub extern fn {name}({})", parameters.join(", "));
        if *result != Type::Void {
            let _ = write!(text, " -> {}", self.shown(result));
        }
        if name != symbol {
            let _ = write!(text, " = \"{symbol}\"");
        }
        constant.extend(is_of_const(result).then(|| "the result".to_owned()));
        (text, constant)
    }

    fn record(&self, at: usize) -> (String, Vec<String>) {
        let name = &self.records[&at];
        let Form::Record(fields) = &self.read.forms[at] else {
            return (format!("pub type {name} = {{}}"), Vec::new());
        };
        let mut taken = Taken::default();
        let mut constant = Vec::new();
        let fields: Vec<String> = (fields.iter().enumerate())
            .map(|(n, (field, ty))| {
                let own = if names::has_letter(field) {
                    names::snake(field)
                } else {
                    format!("member{}", n + 1)
                };
                let own = taken.take(own);
                constant.extend(is_of_const(ty).then(|| format!("`{own}`")));
                format!("{own}: {}", self.shown(ty))
            })
            .collect();
        let text = format!("pub type {name} = {{ {} }}", fields.join(", "));
        (text, constant)
    }

    /// The name in camel case of a struct or a union, before it is made free.
    fn record_name(&self, at: usize) -> String {
        let tag = &self.read.declarations.records[at].tag;
        match (&tag.typedef, &tag.held) {
            (Some((name, _)), _) => names::camel(name),
            (None, Some((holder, member, _))) if tag.name.is_empty() => {
                self.record_name(*holder) + &names::camel(member)
            }
            _ => names::camel(&tag.name),
        }
    }

    /// `ty` as a declaration writes it.
    fn shown(&self, ty: &Type) -> String {
        match ty {
            Type::Void | Type::Other(_) => "()".to_owned(),
            Type::Bool => "bool".to_owned(),
            Type::Integer(bytes, true) => format!("i{}", bytes * 8),
            Type::Integer(bytes, false) => format!("u{}", bytes * 8),
            Type::Float(bytes) => format!("f{}", bytes * 8),
            Type::Text => "c.Str".to_owned(),
            Type::Address(to, _) => format!("c.Ptr<{}>", self.shown(to)),
            Type::Function => "c.Ptr<()>".to_owned(),
            Type::Array(element, length) => {
                format!("array.Array<{}, {length}>", self.shown(element))
            }
            Type::Record(at) => self.records.get(at).cloned().unwrap_or_default(),
        }
    }
}

/// Whether `ty` is a `c.Ptr` that C declares to point at `const` values.
fn is_of_const(ty: &Type) -> bool {
    matches!(ty, Type::Address(_, true))
}

/// The modules of `std` that the declarations name, in order.
fn imports(read: &Read<'_>, items: &[Item]) -> BTreeSet<&'static str> {
    let mut modules = BTreeSet::new();
    for item in items {
        match &item.what {
            What::Function {
                parameters, result, ..
            } => {
                for ty in parameters.iter().map(|(_, t)| t).chain([result]) {
                    import(ty, &mut modules);
                }
            }
            What::Record(at) => {
                if let Form::Record(fields) = &read.forms[*at] {
                    for (_, ty) in fields {
                        import(ty, &mut modules);
                    }
                }
            }
            What::Constant { .. } => {}
        }
    }
    modules
}

/// Adds the modules of `std` that `ty` names to `modules`.
fn import(ty: &Type, modules: &mut BTreeSet<&'static str>) {
    match ty {
        Type::Text | Type::Function => {
            modules.insert("c");
        }
        Type::Address(to, _) => {
            modules.insert("c");
            import(to, modules);
        }
        Type::Array(element, _) => {
            modules.insert("array");
            import(element, modules);
        }
        _ => {}
    }
}
