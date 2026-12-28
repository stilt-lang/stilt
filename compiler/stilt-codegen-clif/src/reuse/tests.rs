use std::collections::BTreeSet;
use std::sync::Arc;

use stilt_mir::mir::{Arg, BlockId, Callee, Function, Terminator};
use stilt_mir::{FnRef, Foreign, Guards, Item};

use crate::testing::{block, float_loop, function, op, scalar};
use crate::{Built, Target, object};

/// A program of an entry and three loops, the second of which returns its count unchanged
/// when `edited`.
fn program(edited: bool) -> Vec<Arc<Function>> {
    let mut functions: Vec<Arc<Function>> = (0..3)
        .map(|k| {
            let mut f = if edited && k == 1 {
                function(
                    &[scalar()],
                    &[],
                    vec![block(Vec::new(), Terminator::Return(vec![op(1)]))],
                )
            } else {
                float_loop()
            };
            f.name = FnRef::Input(k);
            Arc::new(f)
        })
        .collect();
    functions.push(Arc::new(float_loop()));
    functions
}

fn build(functions: &[Arc<Function>], built: &mut Built) -> Vec<u8> {
    object(
        (functions, Guards::new()),
        &[],
        (&[], BTreeSet::new()),
        (Target::Aarch64Macos, built),
    )
    .expect("an object")
}

/// Whether `built` holds the same code of each of the loops as `before`.
fn same(built: &Built, before: &Built) -> [bool; 3] {
    [0, 1, 2].map(|k| {
        let f = FnRef::Input(k);
        Arc::ptr_eq(&built.functions[&f], &before.functions[&f])
    })
}

#[test]
fn a_build_compiles_only_the_functions_that_changed() {
    let mut built = Built::default();
    let first = build(&program(false), &mut built);
    let kept = Built {
        target: built.target,
        functions: built.functions.clone(),
        data: built.data,
    };
    assert_eq!(build(&program(false), &mut built), first);
    assert_eq!(same(&built, &kept), [true, true, true]);
    let edited = build(&program(true), &mut built);
    assert_eq!(edited, build(&program(true), &mut Built::default()));
    assert_eq!(same(&built, &kept), [true, false, true]);
}

#[test]
fn a_build_keeps_the_code_of_the_functions_it_reached_alone() {
    let mut built = Built::default();
    build(&program(false), &mut built);
    let fewer: Vec<Arc<Function>> = program(false).into_iter().skip(1).collect();
    build(&fewer, &mut built);
    assert!(!built.functions.contains_key(&FnRef::Input(0)));
    assert_eq!(built.functions.len(), 3);
}

#[test]
fn a_build_for_another_target_compiles_everything_again() {
    let mut built = Built::default();
    build(&program(false), &mut built);
    let kept = Built {
        target: built.target,
        functions: built.functions.clone(),
        data: built.data,
    };
    let linux = object(
        (&program(false), Guards::new()),
        &[],
        (&[], BTreeSet::new()),
        (Target::X86_64Linux, &mut built),
    );
    let clean = object(
        (&program(false), Guards::new()),
        &[],
        (&[], BTreeSet::new()),
        (Target::X86_64Linux, &mut Built::default()),
    );
    assert_eq!(linux.expect("an object"), clean.expect("an object"));
    assert_eq!(built.target, Some(Target::X86_64Linux));
    assert_eq!(same(&built, &kept), [false, false, false]);
}

/// An entry that calls the C function `far`, and returns its own parameter.
fn calling() -> Vec<Arc<Function>> {
    let far = Foreign {
        item: Item {
            home: "main".into(),
            name: "far".into(),
        },
        name: "far".to_owned(),
        params: Vec::new(),
        result: None,
    };
    let call = Terminator::Call {
        callee: Callee::Direct(FnRef::Foreign(Box::new(far))),
        args: vec![Arg::Borrow(op(0))],
        dest: Vec::new(),
        next: BlockId(1),
        raised: None,
    };
    let blocks = vec![
        block(Vec::new(), call),
        block(Vec::new(), Terminator::Return(vec![op(1)])),
    ];
    vec![Arc::new(function(&[scalar()], &[], blocks))]
}

/// A call of a C function that the library lacks ends the program (c.linked-functions), so its code
/// isn't that of a build whose library has the function.
#[test]
fn a_call_is_compiled_again_when_the_c_library_gains_its_function() {
    let build = |missing: &[&str], kept: &mut Built| {
        let missing = missing.iter().map(|&name| name.to_owned()).collect();
        let target = (Target::X86_64Linux, kept);
        object((&calling(), Guards::new()), &[], (&[], missing), target).expect("an object")
    };
    let holds =
        |object: &[u8], name: &str| object.windows(name.len()).any(|w| w == name.as_bytes());
    let mut kept = Built::default();
    let lacking = build(&["far"], &mut kept);
    assert!(holds(&lacking, "stilt_rt_c_absent"));
    let gained = build(&[], &mut kept);
    assert!(!holds(&gained, "stilt_rt_c_absent"));
    assert_eq!(gained, build(&[], &mut Built::default()));
    assert_eq!(lacking, build(&["far"], &mut kept));
}
