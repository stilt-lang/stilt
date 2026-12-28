//! Additions to a package's API, each with the package that depends on it (versions.change-needed
//! and versions.minor-changes-that-break): one that gives a dependent's code another meaning needs a
//! new major version, one that needs a minor version is an error in the dependent that it breaks,
//! and what a module keeps private changes nothing.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Two versions of a package `geo`, and a program that depends on it.
struct Case {
    dir: PathBuf,
}

impl Case {
    /// The versions whose module `main` is `old` and `new`, and the program `main`.
    fn new(name: &str, old: &str, new: &str, main: &str) -> Self {
        let dir = std::env::temp_dir().join(format!("stilt-names-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        for (side, geo) in [("old", old), ("new", new)] {
            write(
                &dir.join(side).join("geo/stilt.toml"),
                "[package]\nname = \"geo\"\n",
            );
            write(&dir.join(side).join("geo/src/main.lt"), geo);
            let entry = "[dependencies]\ngeo = { path = \"geo\" }\n";
            write(&dir.join(side).join("stilt.toml"), entry);
            write(&dir.join(side).join("src/main.lt"), main);
        }
        Self { dir }
    }

    /// What `stilt diff` prints of the two versions.
    fn diff(&self) -> String {
        let geo = |side: &str| self.dir.join(side).join("geo");
        text(&stilt(&["diff".as_ref(), &geo("old"), &geo("new")]).stdout)
    }

    /// What the program prints with a version, or its first error.
    fn run(&self, side: &str) -> String {
        let out = stilt(&["run".as_ref(), &self.dir.join(side)]);
        let err = text(&out.stderr);
        match err.find("[E") {
            Some(at) => err[at + 1..at + 6].to_owned(),
            None => text(&out.stdout),
        }
    }
}

fn write(path: &Path, content: &str) {
    std::fs::create_dir_all(path.parent().expect("a folder")).expect("the folder");
    std::fs::write(path, content).expect("a file");
}

fn stilt(args: &[&Path]) -> Output {
    let mut command = Command::new(env!("CARGO_BIN_EXE_stilt"));
    command.args(args).output().expect("stilt runs")
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

const JOB: &str = "pub type Job = { size: i64, name: str, run: fn(i64) -> i64 }\n\n\
                   pub fn job() -> Job { Job { size: 1, name: \"j\", run: |n| n + 1 } }\n";
const MAIN_RUN: &str = "use geo\n\nfn main() / io {\n  let j = geo.job()\n  \
                        print(\"{j.run(3)} {j.name}\")\n}\n";

/// A trait with a constant, whose module uses a feature of the advanced tier, so that adding another
/// one doesn't raise its tier (program.module-tier).
const HELD: &str = "trait Held {\n  const N: i64\n}\n";

/// A function with the name of a field that a call can call takes the call, and gives the program
/// another output with no error: it needs a new major version, inherent or a trait's.
#[test]
fn a_function_that_takes_the_calls_of_a_field_needs_a_new_major_version() {
    let run = "\nimpl Job {\n  pub fn run(self, n: i64) -> i64 { n * 100 }\n}\n";
    let case = Case::new("field", JOB, &format!("{JOB}{run}"), MAIN_RUN);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("4 j\n".into(), "300 j\n".into())
    );
    let expected = "major  adds, beside the field of its name, `geo.Job.run`\n\
                    needs a new major version\n";
    assert_eq!(case.diff(), expected);

    let run = "\npub trait Runner {\n  fn run(self, n: i64) -> i64\n}\n\n\
               impl Runner for Job {\n  fn run(self, n: i64) -> i64 { n * 100 }\n}\n";
    let case = Case::new("trait", JOB, &format!("{JOB}{run}"), MAIN_RUN);
    assert_eq!(case.run("new"), "300 j\n");
    let expected = "major  adds, beside the field of its name, `geo.Job.Runner`\n\
                    minor  adds `geo.Job.Runner.run`\nminor  adds `geo.Runner`\n\
                    minor  adds `geo.Runner.run`\nneeds a new major version\n";
    assert_eq!(case.diff(), expected);

    // A field of the type's parameter holds a function wherever a program says so.
    let held =
        "pub type Held<T> = { get: T }\n\npub fn held<T>(get: T) -> Held<T> { Held { get } }\n";
    let get = "\nimpl<T> Held<T> {\n  pub fn get(self) -> str { \"method\" }\n}\n";
    let main = "use geo\n\nfn main() / io {\n  let f: fn() -> str = || \"field\"\n  \
                let h = geo.held(f)\n  print(\"{h.get()}\")\n}\n";
    let case = Case::new("parameter", held, &format!("{held}{get}"), main);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("field\n".into(), "method\n".into())
    );
    assert!(
        case.diff().ends_with("needs a new major version\n"),
        "{}",
        case.diff()
    );
}

/// A method named as a field that nothing can call, and a type that the same version adds with its
/// functions, give no code another meaning.
#[test]
fn a_getter_and_the_functions_of_an_added_type_need_a_new_minor_version() {
    let name = "\nimpl Job {\n  pub fn name(self) -> str { \"getter\" }\n}\n";
    let case = Case::new("getter", JOB, &format!("{JOB}{name}"), MAIN_RUN);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("4 j\n".into(), "4 j\n".into())
    );
    let expected = "minor  adds `geo.Job.name`\nneeds a new minor version\n";
    assert_eq!(case.diff(), expected);

    let added = format!(
        "{JOB}\npub trait Timed {{\n  const LIMIT: i64\n\n  fn time(self) -> i64\n}}\n\n\
         impl Job {{\n  pub fn run(self, n: i64) -> i64 {{ n }}\n\n  \
         pub fn name() -> str {{ \"a job\" }}\n}}\n"
    );
    let case = Case::new("added", HELD, &format!("{HELD}\n{added}"), "fn main() {}\n");
    assert!(
        case.diff().ends_with("needs a new minor version\n"),
        "{}",
        case.diff()
    );
}

/// A type beside a constant or a variant of its name comes first in `geo.NAME.f()`.
#[test]
fn a_type_beside_a_value_needs_a_new_major_version() {
    let old = "pub type Size = | Small | Large\n\nimpl Size {\n  \
               pub fn letter(self) -> str { \"variant\" }\n}\n\npub const MAX: Size = Large\n";
    for (case, name) in [("constant", "MAX"), ("variant", "Small")] {
        let new = format!(
            "{old}\npub type {name} = {{ n: i64 }}\n\nimpl {name} {{\n  \
             pub fn letter() -> str {{ \"type\" }}\n}}\n"
        );
        let main = format!("use geo\n\nfn main() / io {{\n  print(geo.{name}.letter())\n}}\n");
        let case = Case::new(case, old, &new, &main);
        assert_eq!(
            (case.run("old"), case.run("new")),
            ("variant\n".into(), "type\n".into())
        );
        let expected = format!(
            "major  adds, beside the value of its name, `geo.{name}`\n\
             minor  adds `geo.{name}.letter`\nneeds a new major version\n"
        );
        assert_eq!(case.diff(), expected);
    }
}

/// `T.name()` of `std.meta` gives way to a function `name` of the type (meta.shape-and-name). One
/// that takes `self` is an error where the call gives no argument.
#[test]
fn a_function_that_takes_a_query_of_std_meta_needs_a_new_major_version() {
    let old = "pub type Point = { x: i64 }\n";
    let main = "use std.meta\nuse geo\n\nfn main() / io {\n  print(geo.Point.name())\n}\n";
    let name = "\nimpl Point {\n  pub fn name() -> str { \"mine\" }\n}\n";
    let case = Case::new("query", old, &format!("{old}{name}"), main);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("Point\n".into(), "mine\n".into())
    );
    let expected =
        "major  adds, before `std.meta`'s, `geo.Point.name`\nneeds a new major version\n";
    assert_eq!(case.diff(), expected);
    let name = "\nimpl Point {\n  pub fn name(self) -> str { \"mine\" }\n}\n";
    let case = Case::new("method", old, &format!("{old}{name}"), main);
    assert_eq!(case.run("new"), "E0315");
    assert!(
        case.diff().ends_with("needs a new minor version\n"),
        "{}",
        case.diff()
    );
}

/// Each addition that needs a minor version and can break a dependent is an error there
/// (versions.minor-changes-that-break).
#[test]
fn a_minor_version_breaks_a_dependent_only_with_an_error() {
    let point = "pub type Point = { x: i64 }\n\npub fn point() -> Point { Point { x: 1 } }\n";
    let with = |added: &str| format!("{point}\n{added}");
    let main = |body: &str| {
        format!(
            "use geo\n\n{body}\n\nfn main() / io {{\n  let p = geo.point()\n  print(\"{{f(p)}}\")\n}}\n"
        )
    };
    let own = "trait Named {\n  fn label(self) -> str\n}\n\nimpl Named for geo.Point {\n  \
               fn label(self) -> str { \"mine\" }\n}\n\nfn f(p: geo.Point) -> str { p.label() }";
    let cases = [
        // An added impl makes the call ambiguous.
        (
            "ambiguous",
            "pub trait Label {\n  fn label(self) -> str\n}\n\nimpl Label for Point {\n  \
                       fn label(self) -> str { \"geo\" }\n}\n",
            own,
            "E0319",
        ),
        // An added inherent member clashes with the dependent's impl.
        (
            "clash",
            "impl Point {\n  pub fn label(self) -> str { \"geo\" }\n}\n",
            own,
            "E0308",
        ),
        // A written `Show` has a fact that the structural one lacks.
        (
            "limit",
            "impl Show for Point {\n  fn show(self) -> str { \"{1 / self.x}\" }\n}\n",
            "fn f(p: geo.Point) -> str without panic { \"{p}\" }",
            "E0204",
        ),
        // A written `Eq` takes away the structural `Hash`.
        (
            "hash",
            "impl Eq for Point {\n  fn eq(self, other: Point) -> bool { self.x == other.x }\n}\n",
            "fn f(p: geo.Point) -> i64 {\n  var m = Map.new()\n  m.insert(p, 1)\n  m.len()\n}",
            "E0318",
        ),
    ];
    for (name, added, body, code) in cases {
        let case = Case::new(name, point, &with(added), &main(body));
        assert!(
            !case.run("old").starts_with('E'),
            "{name}: {}",
            case.run("old")
        );
        assert_eq!(case.run("new"), code, "{name}");
        assert!(
            case.diff().ends_with("needs a new minor version\n"),
            "{name}: {}",
            case.diff()
        );
    }
    // A function without `self` takes the calls of a field of its name, and refuses them.
    let run = "\nimpl Job {\n  pub fn run(n: i64) -> i64 { n }\n}\n";
    let case = Case::new("receiver", JOB, &format!("{JOB}{run}"), MAIN_RUN);
    assert_eq!(case.run("new"), "E0314");
    let expected = "minor  adds `geo.Job.run`\nneeds a new minor version\n";
    assert_eq!(case.diff(), expected);
}

/// Private items, members, traits and their impls are no part of the API, and change no meaning in
/// the packages that depend on it (program.visibility), so a patch version may add them.
#[test]
fn what_a_module_keeps_private_needs_no_new_version() {
    let private = "\ntype MAX = { n: i64 }\n\nconst LIMIT: i64 = 3\n\nimpl Job {\n  \
                   fn run(self, n: i64) -> i64 { n * LIMIT }\n\n  fn name() -> str { \"job\" }\n}\n\n\
                   trait Hidden {\n  fn label(self) -> str\n}\n\nimpl Hidden for Job {\n  \
                   fn label(self) -> str { \"geo\" }\n}\n";
    let old = format!("{JOB}\npub const MAX: i64 = 7\n");
    let main = "use std.meta\nuse geo\n\ntrait Named {\n  fn label(self) -> str\n}\n\n\
                impl Named for geo.Job {\n  fn label(self) -> str { \"mine\" }\n}\n\n\
                fn main() / io {\n  let j = geo.job()\n  \
                print(\"{j.run(3)} {j.label()} {geo.MAX.min(9)} {geo.Job.name()}\")\n}\n";
    let case = Case::new("private", &old, &format!("{old}{private}"), main);
    assert_eq!(case.run("old"), "4 mine 7 Job\n");
    assert_eq!(case.run("new"), "4 mine 7 Job\n");
    assert_eq!(case.diff(), "needs only a new patch version\n");
}

/// Entries that share an address are compared each with its own: a type and a constant, a module and
/// a function, and the impls of two traits of one name (versions.api).
#[test]
fn entries_of_one_address_are_told_apart() {
    let geo = |field: &str, bound: &str| {
        format!(
            "pub type MAX = {{ {field}: i64 }}\n\npub const MAX: i64 = 7\n\n\
             pub trait Wrap {{\n  fn wrap(self) -> i64\n}}\n\n\
             pub type Box<T> = {{ x: T }}\n\nimpl<T{bound}> Wrap for Box<T> {{\n  \
             fn wrap(self) -> i64 {{ 1 }}\n}}\n"
        )
    };
    let case = Case::new("shared", &geo("n", ""), &geo("m", ""), "fn main() {}\n");
    assert_eq!(
        case.diff(),
        "major  changes `geo.MAX`\nneeds a new major version\n"
    );
    let case = Case::new(
        "bounds",
        &geo("n", ""),
        &geo("n", ": Show"),
        "fn main() {}\n",
    );
    assert_eq!(
        case.diff(),
        "major  changes `geo.Box.Wrap`\nneeds a new major version\n"
    );
}

/// A trait's constants are part of the API as its functions are, and so are its parameters, the
/// arguments that bounds and impls give them, and whether a function takes `self` (versions.api).
#[test]
fn a_trait_s_constants_parameters_and_arguments_are_api() {
    let sized = |members: &str| {
        format!("{HELD}\npub trait Sized {{\n  fn size(self) -> i64\n{members}}}\n")
    };
    let limit = "\n  const LIMIT: i64\n";
    let defaulted = "\n  const LIMIT: i64 = 3\n";
    let verdict =
        |name: &str, old: &str, new: &str| Case::new(name, old, new, "fn main() {}\n").diff();
    let major = |what: &str| format!("major  {what}\nneeds a new major version\n");
    let adds = major("adds `geo.Sized.LIMIT`");
    assert_eq!(verdict("const", &sized(""), &sized(limit)), adds);
    assert_eq!(verdict("default", &sized(""), &sized(defaulted)), adds);
    let gives = "minor  gives a default to `geo.Sized.LIMIT`\nneeds a new minor version\n";
    assert_eq!(verdict("gives", &sized(limit), &sized(defaulted)), gives);
    let takes = major("takes the default from `geo.Sized.LIMIT`");
    assert_eq!(verdict("takes", &sized(defaulted), &sized(limit)), takes);

    let conv = |arg: &str| {
        format!(
            "pub trait Conv<T> {{\n  fn conv(self) -> i64\n}}\n\npub type A = {{ x: i64 }}\n\n\
             impl Conv<{arg}> for A {{\n  fn conv(self) -> i64 {{ 1 }}\n}}\n"
        )
    };
    let changes = major("changes `geo.A.Conv`");
    assert_eq!(verdict("argument", &conv("i64"), &conv("str")), changes);
    let f = |receiver: &str| {
        format!(
            "pub type A = {{ x: i64 }}\n\nimpl A {{\n  pub fn f({receiver}) -> i64 {{ 1 }}\n}}\n"
        )
    };
    let changes = major("changes `geo.A.f`");
    assert_eq!(verdict("receiver", &f("self"), &f("a: A")), changes);
}

/// An impl has each function of its trait, so one that it writes in place of the trait's default is
/// compared with the default: a limitable fact that it gains needs a new major version
/// (versions.limitable-facts).
#[test]
fn a_method_written_in_place_of_a_default_keeps_its_facts() {
    let geo = |label: &str| {
        format!(
            "pub trait Named {{\n  fn label(self) -> str {{ \"a\" }}\n}}\n\n\
             pub type Point = {{ x: i64 }}\n\nimpl Named for Point {{{label}}}\n\n\
             pub fn point() -> Point {{ Point {{ x: 1 }} }}\n"
        )
    };
    let main = "use geo\n\nfn f(p: geo.Point) -> str without panic { p.label() }\n\n\
                fn main() / io { print(f(geo.point())) }\n";
    let same = geo("\n  fn label(self) -> str { \"b\" }\n");
    let case = Case::new("override", &geo(""), &same, main);
    assert_eq!(case.run("new"), "b\n");
    assert_eq!(case.diff(), "needs only a new patch version\n");
    let divides = geo("\n  fn label(self) -> str { if 1 / self.x > 0 { \"b\" } else { \"c\" } }\n");
    let case = Case::new("override_gains", &geo(""), &divides, main);
    assert_eq!(
        (case.run("old"), case.run("new")),
        ("a\n".into(), "E0204".into())
    );
    let diff = case.diff();
    let gains = "major  gains `panic` in `geo.Point.Named.label`\n";
    assert!(diff.contains(gains), "{diff}");
}

/// Each capability of the package's own code is part of its API, as `io` without one is: a manifest
/// that grants one alone doesn't grant another (facts.own-capabilities).
#[test]
fn a_capability_that_the_package_s_own_code_gains_needs_a_new_major_version() {
    let prints = "pub fn log(s: str) / io { print(s) }\n\npub fn now() -> i64 / io { 0 }\n";
    let reads = "use std.clock\n\npub fn log(s: str) / io { print(s) }\n\n\
                 pub fn now() -> i64 / io { clock.unix_ms() }\n";
    let case = Case::new("clock", prints, reads, "fn main() {}\n");
    let expected = "major  makes the package's own code use `clock`\n\
                    major  gains `clock` in `geo.now`\nneeds a new major version\n";
    assert_eq!(case.diff(), expected);
    let back = Case::new("console", reads, prints, "fn main() {}\n");
    let expected = "minor  makes the package's own code stop using `clock`\n\
                    minor  loses `clock` in `geo.now`\nneeds a new minor version\n";
    assert_eq!(back.diff(), expected);
}
