//! Tests of which functions a load compiles again for a closure whose code changed: in a
//! session's image, each that makes it, by an object it allocates or by static data, and what
//! makes that one if it is a closure too (repl.program-edits); in any other image, none when the
//! new code relies on what the old one did, and otherwise what makes it alone
//! (run.closures-across-edits).

use std::sync::Arc;

use stilt_mir::FnRef;
use stilt_mir::mir::{Const, Function, Operand, Terminator};

use crate::Image;
use crate::testing::{block, function};

/// The function `name`, which returns `value`, and which relies on no capture if it is a closure.
fn returning(name: FnRef, value: Const) -> Arc<Function> {
    let object = matches!(name, FnRef::Closure(..)).then(|| "[]fn()".into());
    relying(name, value, object)
}

/// The function `name`, which returns `value`, and which relies on `object`.
fn relying(name: FnRef, value: Const, object: Option<Box<str>>) -> Arc<Function> {
    let end = Terminator::Return(vec![Operand::Const(value)]);
    Arc::new(Function {
        name,
        object,
        ..function(&[], &[], vec![block(Vec::new(), end)])
    })
}

/// The closure `n` that `of` makes.
fn closure(of: FnRef, n: u32) -> FnRef {
    FnRef::Closure(Box::new(of), n)
}

/// A closure that captures nothing, as static data that holds the code of `f`.
fn object(f: FnRef) -> Const {
    Const::Data(0, vec![(Const::Code(f), false)])
}

/// The entry makes closure 0, which makes a closure of its own, and closure 1.
fn program() -> Vec<Arc<Function>> {
    let outer = closure(FnRef::Main, 0);
    let inner = closure(outer.clone(), 0);
    let both = Const::Data(
        0,
        vec![
            (object(outer.clone()), true),
            (object(closure(FnRef::Main, 1)), true),
        ],
    );
    vec![
        returning(FnRef::Main, both),
        returning(outer, object(inner.clone())),
        returning(inner, Const::Word(1)),
        returning(closure(FnRef::Main, 1), Const::Word(1)),
    ]
}

/// What `image` compiles of the program, once it holds it, for the new code of `f`.
fn compiled(image: &mut Image, f: FnRef) -> Vec<FnRef> {
    edited(image, returning(f, Const::Word(2)))
}

/// What `image` compiles of the program, once it holds it, for the new version `f` of a function.
fn edited(image: &mut Image, f: Arc<Function>) -> Vec<FnRef> {
    image.load(&program()).expect("the program compiles");
    let mut compiled = image.load(&[f]).expect("the edit compiles").compiled;
    compiled.sort_by_key(ToString::to_string);
    compiled
}

#[test]
fn a_session_compiles_what_makes_a_changed_closure_again() {
    let (outer, second) = (closure(FnRef::Main, 0), closure(FnRef::Main, 1));
    let inner = closure(outer.clone(), 0);
    let mut expected = vec![FnRef::Main, outer, inner.clone()];
    expected.sort_by_key(ToString::to_string);
    let mut image = Image::session().expect("the host is supported");
    assert_eq!(compiled(&mut image, inner), expected);
    let mut expected = vec![FnRef::Main, second.clone()];
    expected.sort_by_key(ToString::to_string);
    let mut image = Image::session().expect("the host is supported");
    assert_eq!(compiled(&mut image, second), expected);
}

#[test]
fn any_other_image_patches_a_closure_in_its_place() {
    let inner = closure(closure(FnRef::Main, 0), 0);
    let mut image = Image::new().expect("the host is supported");
    assert_eq!(compiled(&mut image, inner.clone()), [inner]);
}

#[test]
fn any_other_image_compiles_what_makes_a_closure_that_relies_on_other_captures() {
    let outer = closure(FnRef::Main, 0);
    let inner = closure(outer.clone(), 0);
    for object in [Some("[prelude.i64,]fn()".into()), None] {
        let mut image = Image::new().expect("the host is supported");
        let now = relying(inner.clone(), Const::Word(2), object);
        // The closure that makes it takes its new code in its place, so `main` stays as it is.
        assert_eq!(edited(&mut image, now), [outer.clone(), inner.clone()]);
    }
}
