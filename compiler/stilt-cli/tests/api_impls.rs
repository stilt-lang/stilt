//! What an impl gains and loses with its trait, each with the package that depends on it. An impl has
//! each function and constant of its trait, the default where it writes none, so one that stays
//! changes with a trait of another package (versions.change-needed).

mod common;

use common::versions::{Case, JOB, MAIN_RUN};

/// A trait of the package `pool` with a function of its own and `more`, and the versions of `geo`
/// whose impl of it for `Job` writes `own`.
fn runner(more: &str, own: &str) -> (String, String) {
    let pool = format!("pub trait Runner {{\n  fn unit() -> i64 {{ 1 }}\n{more}}}\n");
    let geo = format!("use pool\n\n{JOB}\nimpl pool.Runner for Job {{{own}}}\n");
    (pool, geo)
}

/// An impl that stays gains and loses functions with a trait of another package, as the default
/// that it doesn't write. The type gains or loses them all the same: one that takes the calls of a
/// field, or the queries of `std.meta`, gives them another meaning with no error, whichever way it
/// goes, and so does one that the impl writes (versions.change-needed).
#[test]
fn what_an_impl_gains_from_a_trait_of_another_package_can_need_a_new_major_version() {
    let field = "use geo\nuse pool\n\nfn main() / io {\n  let j = geo.job()\n  \
                 print(\"{j.run(3)}\")\n}\n";
    let query = "use geo\nuse pool\nuse std.meta\n\nfn main() / io { print(geo.Job.name()) }\n";
    let run = ("fn run(self, n: i64) -> i64", "{ n * 100 }");
    let name = ("fn name() -> str", "{ \"pool\" }");
    let beside = "adds, beside the field of its name,";
    let before = "adds, before `std.meta`'s,";
    for (label, (head, body), main, (without, with), what) in [
        ("run", run, field, ("4\n", "300\n"), beside),
        ("name", name, query, ("Job\n", "pool\n"), before),
    ] {
        let (default, written) = (format!("\n  {head} {body}\n"), format!("\n  {head}\n"));
        let old = runner("", "");
        for (how, new) in [
            ("default", runner(&default, "")),
            ("written", runner(&written, &default)),
        ] {
            let case = Case::over(&format!("gains_{label}_{how}"), &old, &new, main);
            assert_eq!(
                (case.run("old"), case.run("new")),
                (without.into(), with.into())
            );
            let expected =
                format!("major  {what} `geo.Job.Runner.{label}`\nneeds a new major version\n");
            assert_eq!(case.diff(), expected, "gains {label}, {how}");

            let case = Case::over(&format!("loses_{label}_{how}"), &new, &old, main);
            assert_eq!(
                (case.run("old"), case.run("new")),
                (with.into(), without.into())
            );
            let expected =
                format!("major  removes `geo.Job.Runner.{label}`\nneeds a new major version\n");
            assert_eq!(case.diff(), expected, "loses {label}, {how}");
        }
    }
}

/// A default that takes over nothing is an addition for the packages whose impls gain it, and one
/// that they lose is a function of the type that is gone, without which its calls are errors
/// (versions.change-needed).
#[test]
fn an_impl_gains_and_loses_the_defaults_of_another_package() {
    let main = "use geo\nuse pool\n\nfn main() / io { print(\"{geo.job().other()}\") }\n";
    let (without, with) = (
        runner("", ""),
        runner("\n  fn other(self) -> i64 { 2 }\n", ""),
    );
    let case = Case::over("gains_other", &without, &with, main);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("E0314".into(), "2\n".into())
    );
    let expected = "minor  adds `geo.Job.Runner.other`\nneeds a new minor version\n";
    assert_eq!(case.diff(), expected);
    let case = Case::over("loses_other", &with, &without, main);
    assert_eq!(case.run("new"), "E0314");
    let expected = "major  removes `geo.Job.Runner.other`\nneeds a new major version\n";
    assert_eq!(case.diff(), expected);
}

/// The trait's own function answers for its default in each impl of the trait's package, and an
/// impl that comes or goes for its defaults, so each is one change (versions.change-needed).
#[test]
fn a_default_that_an_impl_inherits_is_no_second_change() {
    let geo = |more: &str, held: &str| {
        format!("{JOB}\npub trait Runner {{\n  fn unit() -> i64 {{ 1 }}\n{more}}}\n{held}")
    };
    let run = "\n  fn run(self, n: i64) -> i64 { n * 100 }\n";
    let held = "\nimpl Runner for Job {}\n";
    let diff = |name, old: &str, new: &str| Case::new(name, old, new, MAIN_RUN).diff();
    assert_eq!(
        diff("own_gains", &geo("", held), &geo(run, held)),
        "major  adds `geo.Runner.run`\nneeds a new major version\n"
    );
    assert_eq!(
        diff("own_loses", &geo(run, held), &geo("", held)),
        "major  removes `geo.Runner.run`\nneeds a new major version\n"
    );
    assert_eq!(
        diff("impl_comes", &geo(run, ""), &geo(run, held)),
        "major  adds, beside the field of its name, `geo.Job.Runner`\nneeds a new major version\n"
    );
    assert_eq!(
        diff("impl_goes", &geo(run, held), &geo(run, "")),
        "major  removes `geo.Job.Runner`\nneeds a new major version\n"
    );
}
