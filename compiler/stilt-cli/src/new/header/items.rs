//! What the module of a header holds, in the header's order, and what it leaves out, each with its
//! reason (c.header-declarations).

use std::collections::{BTreeSet, HashMap, HashSet};

use super::Read;
use super::decls::{Constant, Function};
use super::docs;
use super::names::has_letter;
use super::records::Form;
use super::source::{Macro, Order};
use super::tree::Spot;
use super::types::Type;

/// A declaration of the module.
#[derive(Debug)]
pub(super) struct Item {
    pub(super) order: Order,
    pub(super) doc: Vec<String>,
    pub(super) what: What,
}

#[derive(Debug)]
pub(super) enum What {
    /// A foreign function: its name in C, its C symbol, its parameters and its result.
    Function {
        name: String,
        symbol: String,
        parameters: Vec<(String, Type)>,
        result: Type,
    },
    /// A struct or a union, by its place in the declarations.
    Record(usize),
    /// A constant: its name in C, its type and its value.
    Constant { name: String, ty: Type, value: i128 },
}

/// What the module leaves out: its name in C, and the reason, which follows the name.
#[derive(Debug)]
pub(super) struct LeftOut {
    pub(super) order: Order,
    pub(super) name: String,
    pub(super) why: String,
}

/// The items of the module of a header, and what it leaves out, each in the header's order.
pub(super) fn items(read: &Read<'_>) -> (Vec<Item>, Vec<LeftOut>) {
    let mut found = Found {
        read,
        items: Vec::new(),
        left_out: Vec::new(),
        symbols: HashSet::new(),
    };
    for (n, function) in read.declarations.functions.iter().enumerate() {
        found.function(n, function);
    }
    found.records();
    let constants = found.constants();
    found.macros(&constants);
    for (name, spot) in &read.declarations.variables {
        found.leave_out(name, spot, "is a variable");
    }
    let Found {
        mut items,
        mut left_out,
        ..
    } = found;
    // A type that a function's own parameters declare comes before the function.
    items.sort_by_key(|i| (i.order, !matches!(i.what, What::Record(_))));
    left_out.sort_by(|a, b| (a.order, &a.name).cmp(&(b.order, &b.name)));
    (items, left_out)
}

struct Found<'a> {
    read: &'a Read<'a>,
    items: Vec<Item>,
    left_out: Vec<LeftOut>,
    /// The C symbols of the functions so far.
    symbols: HashSet<String>,
}

impl Found<'_> {
    fn leave_out(&mut self, name: &str, spot: &Spot, why: impl Into<String>) {
        self.left_out.push(LeftOut {
            order: self.read.source.order(spot),
            name: name.to_owned(),
            why: why.into(),
        });
    }

    /// Adds the function `n` of the header, or leaves it out.
    fn function(&mut self, n: usize, function: &Function) {
        match self.declared(n, function) {
            Ok(what) => self.items.push(Item {
                order: self.read.source.order(&function.spot),
                doc: self.read.doc(function.doc.as_ref()),
                what,
            }),
            Err(why) => self.leave_out(&function.name, &function.spot, why),
        }
    }

    /// The declaration of the function `n`, or why none gives it.
    fn declared(&mut self, n: usize, function: &Function) -> Result<What, String> {
        if function.inline {
            return Err("is an inline function, which no library holds".to_owned());
        }
        let node = self.read.answers.ty(&format!("f_{n}"));
        let signature = node.and_then(|node| self.read.types.signature(node));
        let signature = signature.ok_or("has several types")?;
        if signature.variadic {
            return Err("takes a variable number of arguments".to_owned());
        }
        for parameter in &signature.parameters {
            if let Some(what) = self.not_passed(parameter, "a callback") {
                return Err(format!("takes {what}"));
            }
        }
        if let Some(what) = self.not_passed(&signature.result, "the address of a function") {
            return Err(format!("gives {what}"));
        }
        let symbol = self.symbol(function)?;
        let names = function.parameters.iter().cloned();
        let names = names.chain(std::iter::repeat(String::new()));
        Ok(What::Function {
            name: function.name.clone(),
            symbol,
            parameters: names.zip(signature.parameters).collect(),
            result: signature.result,
        })
    }

    /// The C symbol of a function, which its declaration gives when its name differs, or why no
    /// declaration can give it (c.foreign-symbols).
    fn symbol(&mut self, function: &Function) -> Result<String, String> {
        let prefix = self.read.source.macros.get("__USER_LABEL_PREFIX__");
        let prefix = prefix.map_or("", |m| &m.body);
        let symbol = function.mangled.strip_prefix(prefix).unwrap_or("");
        let is_name = |c: char| c.is_ascii_alphanumeric() || c == '_';
        if symbol.is_empty() || !symbol.chars().all(is_name) || symbol.starts_with("stilt_") {
            return Err(format!(
                "has the symbol `{}`, which no declaration can give",
                function.mangled
            ));
        }
        if !has_letter(&function.name) {
            return Err("has no letter in its name".to_owned());
        }
        if !self.symbols.insert(symbol.to_owned()) {
            return Err(format!("has the symbol of another function, `{symbol}`"));
        }
        Ok(symbol.to_owned())
    }

    /// What a value of the type `ty` is when no declaration passes it, with `function` for the
    /// address of a function.
    fn not_passed(&self, ty: &Type, function: &str) -> Option<String> {
        match ty {
            Type::Function => Some(function.to_owned()),
            Type::Record(at) => {
                let keyword = &self.read.declarations.records[*at].tag.keyword;
                Some(format!("a {keyword} by value"))
            }
            Type::Other(name) => Some(format!("the type `{name}`, which Stilt doesn't have")),
            Type::Array(..) => Some("an array".to_owned()),
            _ => None,
        }
    }

    /// Adds each struct and union that a function of the module reaches.
    fn records(&mut self) {
        let mut reached = BTreeSet::new();
        let mut waiting: Vec<(usize, Order)> = Vec::new();
        for item in &self.items {
            if let What::Function {
                parameters, result, ..
            } = &item.what
            {
                let types = parameters.iter().map(|(_, t)| t).chain([result]);
                waiting.extend(types.filter_map(|t| Some((named(t)?, item.order))));
            }
        }
        while let Some((at, order)) = waiting.pop() {
            if !reached.insert(at) {
                continue;
            }
            if let Form::Record(fields) = &self.read.forms[at] {
                waiting.extend(fields.iter().filter_map(|(_, t)| Some((named(t)?, order))));
            }
            let record = &self.read.declarations.records[at];
            self.items.push(Item {
                order: (record.spot.as_ref()).map_or(order, |s| self.read.source.order(s)),
                doc: self.read.record_doc(at),
                what: What::Record(at),
            });
        }
    }

    /// Adds the constants of the header's enumerations, and gives the type of each one, those of
    /// other headers among them, by its name.
    fn constants(&mut self) -> HashMap<String, Type> {
        let mut known = HashMap::new();
        for (n, enumeration) in self.read.declarations.enumerations.iter().enumerate() {
            let own = self.read.types.enumerations.get(&n);
            let own = own.filter(|_| !enumeration.tag.is_unnamed());
            for constant in &enumeration.constants {
                let ty = own.or_else(|| self.read.types.numbers.get(constant.ty.as_str()));
                let Some(ty) = ty else { continue };
                known.insert(constant.name.clone(), ty.clone());
                self.constant(constant, ty);
            }
        }
        known
    }

    fn constant(&mut self, constant: &Constant, ty: &Type) {
        let Some(spot) = (constant.spot.as_ref()).filter(|s| self.read.counts(&s.file)) else {
            return;
        };
        if !has_letter(&constant.name) {
            self.leave_out(&constant.name, spot, "has no letter in its name");
            return;
        }
        self.items.push(Item {
            order: self.read.source.order(spot),
            doc: self.read.doc(constant.doc.as_ref()),
            what: What::Constant {
                name: constant.name.clone(),
                ty: ty.clone(),
                value: constant.value,
            },
        });
    }

    /// Adds the constants that macros give, and leaves the other macros out that stand for a value
    /// or take arguments. A macro with the name of another declaration is that declaration.
    fn macros(&mut self, constants: &HashMap<String, Type>) {
        let declarations = &self.read.declarations;
        let functions = declarations.functions.iter().map(|f| &f.name);
        let variables = declarations.variables.iter().map(|(name, _)| name);
        let names: HashSet<&String> = functions.chain(variables).chain(constants.keys()).collect();
        let macros = self.read.source.macros.values();
        for found in macros.filter(|m| self.read.counts(&m.spot.file) && !names.contains(&m.name)) {
            if found.takes_arguments {
                self.leave_out(&found.name, &found.spot, "is a macro that takes arguments");
            } else if let Ok(n) = self.read.macros.binary_search(&found.name.as_str()) {
                self.macro_constant(n, found, constants);
            }
        }
    }

    fn macro_constant(&mut self, n: usize, found: &Macro, constants: &HashMap<String, Type>) {
        let node = self.read.answers.ty(&format!("t_{n}"));
        // One that is no expression, such as a type or an attribute, stands for no value.
        let Some(node) = node.and_then(|node| node.inner.first()) else {
            return;
        };
        let named = constants.get(self.read.source.meant(&found.name));
        let ty = named.map_or_else(|| self.read.types.read(node), Type::clone);
        let value = self.read.answers.value(&format!("c_{n}"));
        match (value, &ty) {
            (Some(value), Type::Integer(..) | Type::Bool) if has_letter(&found.name) => {
                self.items.push(Item {
                    order: self.read.source.order(&found.spot),
                    doc: {
                        let text = self.read.text(&found.spot.file);
                        docs::of_macro(&String::from_utf8_lossy(&text), found.spot.line)
                    },
                    what: What::Constant {
                        name: found.name.clone(),
                        ty,
                        value,
                    },
                });
            }
            _ => self.leave_out(&found.name, &found.spot, "isn't an integer constant"),
        }
    }
}

/// The struct or the union that `ty` names, itself or behind addresses and arrays.
fn named(ty: &Type) -> Option<usize> {
    match ty {
        Type::Record(at) => Some(*at),
        Type::Address(to, _) | Type::Array(to, _) => named(to),
        _ => None,
    }
}
