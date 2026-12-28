//! Calls of foreign functions, which C gives (c.calls, c.finding-functions), as C calls them:
//! each argument converted from the word compiled code holds it in to its C type, and the result
//! back. Where the target's executables load libraries, the function is the one its symbol names
//! among those loaded, which the runtime finds at its first call; elsewhere the program declares it
//! under a name of its own, bound by an `asm` label to its symbol, which the target's C library
//! gives (c.build-targets), so that no declaration of a system header can clash with it. For
//! WebAssembly, where a call of a function with other types than its own is a trap, that declaration
//! has the function's own types, and each call gives and takes them (c.linked-functions).

use std::fmt::Write as _;

use stilt_mir::mir::{Arg, Const, Operand};
use stilt_mir::{CType, Foreign};

use crate::calls::{Results, Then};
use crate::exports::{c_type, to_word};
use crate::function::Emit;
use crate::{CFunctions, Signature};

/// A letter for each C type of `c`'s signature, its result first. A symbol that two packages declare
/// with other types has a name for each.
fn letters(c: &Foreign) -> String {
    let letter = |t: CType| match t {
        CType::I8 => 'a',
        CType::U8 => 'h',
        CType::I16 => 's',
        CType::U16 => 't',
        CType::I32 => 'i',
        CType::U32 => 'j',
        CType::I64 => 'l',
        CType::U64 => 'm',
        CType::F32 => 'f',
        CType::F64 => 'd',
        CType::Bool => 'b',
        CType::Ptr => 'p',
    };
    let result = c.result.map_or('v', letter);
    std::iter::once(result)
        .chain(c.params.iter().map(|&t| letter(t)))
        .collect()
}

/// The value of type `t` that the word `w` holds, as C takes it.
fn from_word(w: &str, t: CType) -> String {
    match t {
        CType::F64 => format!("({{ double x_; __builtin_memcpy(&x_, &(u64){{{w}}}, 8); x_; }})"),
        CType::F32 => format!(
            "({{ __UINT32_TYPE__ b_ = (__UINT32_TYPE__){w}; float x_; __builtin_memcpy(&x_, &b_, 4); x_; }})"
        ),
        CType::Bool => format!("({w} != 0)"),
        _ => format!("(({}){w})", c_type(t)),
    }
}

/// The list of a C function's parameters, of the types `params`.
fn list<'a>(params: impl Iterator<Item = &'a str>) -> String {
    let params: Vec<&str> = params.collect();
    if params.is_empty() {
        "void".to_owned()
    } else {
        params.join(", ")
    }
}

/// The words of a result of `c` that no C function gives.
fn zero(c: &Foreign) -> Vec<String> {
    c.result.map(|_| "0".to_owned()).into_iter().collect()
}

impl Emit<'_, '_> {
    /// Calls the foreign function `c` with `args`, the location first, and gives `dest` its
    /// result.
    pub(crate) fn call_foreign(
        &mut self,
        c: &Foreign,
        args: &[Arg],
        (dest, next, raised): Then,
    ) -> Result<(), String> {
        let mut words = Vec::with_capacity(args.len());
        for a in args {
            let (Arg::Borrow(o) | Arg::Own(o) | Arg::Ref(o)) = a else {
                return Err(format!("a call of {} lends a value", c.name));
            };
            words.push(self.word(o)?);
        }
        let Some((loc, words)) = words.split_first() else {
            return Err(format!("a call of {} has no location", c.name));
        };
        if let Some(results) = self.linked_call(c, words)? {
            self.returned(&Results::Words(results), None, dest, next, raised);
            self.out.push_str("}\n");
            return Ok(());
        }
        let list = list(c.params.iter().map(|&t| c_type(t)));
        let result = c.result.map_or("void", c_type);
        let callee = if self.prog.options.c_functions == CFunctions::Found {
            let find = self.prog.declare_extern("stilt_rt_c_function", 2, "u64");
            self.refs.externs.insert(find.clone());
            let name = self.word(&Operand::Const(Const::Str(c.name.as_str().into())))?;
            format!("(({result} (*)({list})){find}({loc}, {name}))")
        } else {
            let alias = format!("lt_c_{}_{}", letters(c), c.name);
            let decl = format!("extern {result} {alias}({list}) __asm__(\"{}\");", c.name);
            self.prog.externs.entry(alias.clone()).or_insert(decl);
            self.refs.externs.insert(alias.clone());
            alias
        };
        let values: Vec<String> = (words.iter().zip(&c.params))
            .map(|(w, &t)| from_word(w, t))
            .collect();
        let call = format!("{callee}({})", values.join(", "));
        let results = if let Some(t) = c.result {
            let _ = writeln!(self.out, "{result} c_ = {call};");
            to_word(&mut self.out, "w_", "c_", t);
            vec!["w_".to_owned()]
        } else {
            let _ = writeln!(self.out, "{call};");
            Vec::new()
        };
        self.returned(&Results::Words(results), None, dest, next, raised);
        self.out.push_str("}\n");
        Ok(())
    }

    /// Calls the foreign function `c` with the words `args`, when the target's C library asks for
    /// more than the types of its declaration, and gives the words of its result
    /// (c.linked-functions): a function that isn't there ends the program, and on WebAssembly, a
    /// call has the function's own types, and ends the program where they are others.
    fn linked_call(&mut self, c: &Foreign, args: &[String]) -> Result<Option<Vec<String>>, String> {
        let end = match &self.prog.options.c_functions {
            CFunctions::Linked(missing) if missing.contains(&c.name) => "stilt_rt_c_absent",
            CFunctions::Found | CFunctions::Linked(_) => return Ok(None),
            CFunctions::WebAssembly(library) => match library.get(&c.name).cloned() {
                None => "stilt_rt_c_absent",
                Some(s) if s.takes(&Signature::of(c)) => {
                    return Ok(Some(self.call_with(c, &s, args)));
                }
                Some(_) => "stilt_rt_c_other_types",
            },
        };
        let end = self.prog.declare_extern(end, 1, "void");
        self.refs.externs.insert(end.clone());
        let name = self.word(&Operand::Const(Const::Str(c.name.as_str().into())))?;
        let _ = writeln!(self.out, "{end}({name});");
        Ok(Some(zero(c)))
    }

    /// Calls the foreign function `c` with the types `signature`: `0` for a parameter that `c`
    /// lacks, and for the result when `c` has one that the function doesn't give.
    fn call_with(&mut self, c: &Foreign, signature: &Signature, args: &[String]) -> Vec<String> {
        let alias = format!("lt_c__{}", c.name);
        let list = list(signature.params.iter().map(|t| t.c_type()));
        let result = signature.result.map_or("void", |t| t.c_type());
        let decl = format!("extern {result} {alias}({list}) __asm__(\"{}\");", c.name);
        self.prog.externs.entry(alias.clone()).or_insert(decl);
        self.refs.externs.insert(alias.clone());
        let mut given = args.iter().zip(&c.params);
        let values: Vec<String> = (signature.params.iter())
            .map(|p| match given.next() {
                Some((w, &t)) => format!("({}){}", p.c_type(), from_word(w, t)),
                None => "0".to_owned(),
            })
            .collect();
        let call = format!("{alias}({})", values.join(", "));
        match c.result {
            Some(t) if signature.result.is_some() => {
                let _ = writeln!(self.out, "{0} c_ = ({0}){call};", c_type(t));
                to_word(&mut self.out, "w_", "c_", t);
                vec!["w_".to_owned()]
            }
            _ => {
                let _ = writeln!(self.out, "{call};");
                zero(c)
            }
        }
    }
}
