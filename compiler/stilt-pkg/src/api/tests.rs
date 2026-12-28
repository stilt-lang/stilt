use super::{Api, Entry, Kind, MODULE, Place, TYPE, Taken, Takes, VALUE, changes, needed};
use crate::version::Change;

fn entry(kind: Kind, shape: &str) -> Entry {
    Entry {
        kind,
        shape: shape.to_owned(),
        facts: Vec::new(),
        stored: Vec::new(),
        default: false,
        declared: None,
        takes: None,
    }
}

fn at(address: &str, of: &str) -> Place {
    Place {
        address: address.to_owned(),
        of: of.to_owned(),
    }
}

/// The place of an entry in these tests: a module, a trait or its member, or else a value.
fn place(address: &str, entry: &Entry) -> Place {
    let of = match entry.kind {
        Kind::Module => MODULE,
        Kind::TraitMember | Kind::Member => TYPE,
        _ if entry.shape.starts_with("fn") || entry.shape.starts_with('<') => VALUE,
        _ => TYPE,
    };
    at(address, of)
}

fn api(entries: &[(&str, Entry)]) -> Api {
    Api {
        entries: entries
            .iter()
            .map(|(a, e)| (place(a, e), e.clone()))
            .collect(),
        ..Api::default()
    }
}

/// The entry of `json.parse`.
fn parse(api: &mut Api) -> &mut Entry {
    let place = at("json.parse", VALUE);
    api.entries.get_mut(&place).expect("json.parse")
}

/// What going from `old` to `new` needs, and the address of its first change.
fn verdict(old: &Api, new: &Api) -> (Change, String) {
    let steps = changes(old, new);
    let first = steps.first().map(|s| s.address.clone()).unwrap_or_default();
    (needed(&steps), first)
}

#[test]
fn classifies_each_change_of_rule_10() {
    let f = || entry(Kind::Item, "fn(i64) -> i64");
    let base = api(&[("json", entry(Kind::Module, "core")), ("json.parse", f())]);
    assert_eq!(verdict(&base, &base), (Change::Patch, String::new()));
    let removed = api(&[("json", entry(Kind::Module, "core"))]);
    assert_eq!(verdict(&base, &removed).0, Change::Major);
    let added = api(&[
        ("json", entry(Kind::Module, "core")),
        ("json.parse", f()),
        ("json.show", f()),
    ]);
    assert_eq!(
        verdict(&base, &added),
        (Change::Minor, "json.show".to_owned())
    );
    let changed = api(&[
        ("json", entry(Kind::Module, "core")),
        ("json.parse", entry(Kind::Item, "fn(str) -> i64")),
    ]);
    assert_eq!(verdict(&base, &changed).0, Change::Major);
    for fact in [
        "panic", "overflow", "alloc", "div", "copy", "locks", "clock",
    ] {
        let mut gained = base.clone();
        parse(&mut gained).facts = vec![fact.to_owned()];
        assert_eq!(verdict(&base, &gained).0, Change::Major, "gains `{fact}`");
        assert_eq!(verdict(&gained, &base).0, Change::Minor, "loses `{fact}`");
        let what: Vec<String> = changes(&base, &gained)
            .iter()
            .map(super::Step::described)
            .collect();
        assert_eq!(what, [format!("gains `{fact}` in `json.parse`")]);
    }
    let tier = |t| api(&[("json", entry(Kind::Module, t))]);
    assert_eq!(verdict(&tier("core"), &tier("advanced")).0, Change::Major);
    assert_eq!(verdict(&tier("advanced"), &tier("core")).0, Change::Minor);
    let needs = |needs: &[&str]| Api {
        needs: needs.iter().map(|n| (*n).to_owned()).collect(),
        ..base.clone()
    };
    let console = needs(&["console"]);
    for gained in [needs(&["console", "io"]), needs(&["clock", "console"])] {
        assert_eq!(verdict(&console, &gained).0, Change::Major);
        assert_eq!(verdict(&gained, &console).0, Change::Minor);
    }
    let wraps = Api {
        unsafe_code: true,
        ..base.clone()
    };
    assert_eq!(verdict(&base, &wraps).0, Change::Major);
    assert_eq!(verdict(&wraps, &base).0, Change::Minor);
}

/// A trait that the version adds is one addition. Each impl of an older trait lacks a member that
/// the trait gains, whether or not it has a default (versions.change-needed).
#[test]
fn a_member_that_a_trait_gains_is_major() {
    let method = |default| Entry {
        default,
        ..entry(Kind::TraitMember, "method (Self) -> str")
    };
    let pretty = || ("json.Pretty", entry(Kind::Item, "trait<0; 0>"));
    let with = api(&[pretty(), ("json.Pretty.pretty", method(false))]);
    let defaulted = api(&[pretty(), ("json.Pretty.pretty", method(true))]);
    assert_eq!(verdict(&api(&[]), &with).0, Change::Minor);
    assert_eq!(verdict(&api(&[pretty()]), &with).0, Change::Major);
    assert_eq!(verdict(&api(&[pretty()]), &defaulted).0, Change::Major);
    assert_eq!(verdict(&with, &defaulted).0, Change::Minor);
    assert_eq!(verdict(&defaulted, &with).0, Change::Major);
}

/// What an addition takes over from calls that named something else makes it major, unless the
/// version adds the type as well, whose name no earlier call has (versions.change-needed).
#[test]
fn additions_that_take_over_calls_are_major() {
    let job = || ("json.Job", entry(Kind::Item, "{run: fn}"));
    let run = |what| Entry {
        takes: Some(Takes {
            of: at("json.Job", TYPE),
            what,
        }),
        ..entry(Kind::Member, "method (Self) -> i64")
    };
    for what in [Taken::Field, Taken::Reflection] {
        let with = api(&[job(), ("json.Job.run", run(what))]);
        assert_eq!(verdict(&api(&[job()]), &with).0, Change::Major);
        assert_eq!(verdict(&api(&[]), &with).0, Change::Minor);
    }
    let value = Api {
        values: ["json.Job".to_owned()].into(),
        ..api(&[])
    };
    let both = Api {
        values: value.values.clone(),
        ..api(&[job()])
    };
    assert_eq!(verdict(&value, &both).0, Change::Major);
    assert_eq!(verdict(&both, &both).0, Change::Patch);
}

/// An impl that stays gains and loses members with the trait of another package, whether or not it
/// writes them. An impl that comes or goes, and a trait of the package, tell of the defaults
/// themselves (versions.change-needed).
#[test]
fn an_impl_gains_and_loses_members_with_its_trait() {
    let of = "pool.Runner for json.Job";
    let member = |default, of_trait: &str| Entry {
        default,
        declared: Some(at(&format!("{of_trait}.run"), TYPE)),
        takes: Some(Takes {
            of: at("json.Job", TYPE),
            what: Taken::Field,
        }),
        ..entry(Kind::Member, "")
    };
    let bare = api(&[("json.Job", entry(Kind::Item, "{run: fn}"))]);
    let mut held = bare.clone();
    let runner = at("json.Job.Runner", of);
    held.entries.insert(runner, entry(Kind::Impl, "impl"));
    let with = |run: Entry| {
        let mut api = held.clone();
        api.entries.insert(at("json.Job.Runner.run", of), run);
        api
    };
    for default in [true, false] {
        let run = with(member(default, "/pool.Runner"));
        let major = (Change::Major, "json.Job.Runner.run".to_owned());
        assert_eq!(verdict(&held, &run), major, "gains, default: {default}");
        assert_eq!(verdict(&run, &held), major, "loses, default: {default}");
        let plain = with(Entry {
            takes: None,
            ..member(default, "/pool.Runner")
        });
        assert_eq!(verdict(&held, &plain).0, Change::Minor);
        assert_eq!(verdict(&plain, &held).0, Change::Major);
        let with_impl = changes(&bare, &run).len();
        assert_eq!(with_impl, if default { 1 } else { 2 });
    }
    let mut own = with(member(true, "json.Runner"));
    let declared = entry(Kind::TraitMember, "fn(Self)");
    own.entries.insert(at("json.Runner.run", TYPE), declared);
    for steps in [changes(&held, &own), changes(&own, &held)] {
        let at: Vec<&str> = steps.iter().map(|s| &*s.address).collect();
        assert_eq!(at, ["json.Runner.run"]);
    }
}

/// A function that opens a stored call for a limit breaks the values of function types that name
/// it, as gaining the fact does, and one that closes it breaks none (versions.limitable-facts).
#[test]
fn stored_calls_open_for_a_limit_are_part_of_the_api() {
    let base = api(&[("json.parse", entry(Kind::Item, "fn(i64) -> i64"))]);
    let mut opened = base.clone();
    parse(&mut opened).stored = vec!["alloc".to_owned()];
    assert_eq!(verdict(&base, &opened).0, Change::Major);
    assert_eq!(verdict(&opened, &base).0, Change::Minor);
    let what: Vec<String> = changes(&base, &opened)
        .iter()
        .map(super::Step::described)
        .collect();
    assert_eq!(what, ["opens a stored call for `alloc` in `json.parse`"]);
}

/// The limits written on a function type are part of the signatures that hold it
/// (versions.limitable-facts).
#[test]
fn limits_of_function_types_are_part_of_signatures() {
    let f = |shape| api(&[("json.run", entry(Kind::Item, shape))]);
    let plain = f("<; 0> (Copy fn(i64) -> i64 / ) -> i64 / ");
    let limited = f("<; 0> (Copy fn(i64) -> i64 / without {alloc}) -> i64 / ");
    assert_eq!(verdict(&plain, &limited).0, Change::Major);
    assert_eq!(verdict(&limited, &plain).0, Change::Major);
}
