//! The editions of the language (editions.edition): each named for a year, with the methods of
//! `std`'s types that it renames, and what later releases added to those types, with the edition
//! it yields until. A package's manifest names its edition, and every edition is read with its
//! own meaning.

/// A type of `std`, by its module and its name, as `("std.prelude", "List")`.
pub type Owner<'a> = (&'a str, &'a str);

/// A method of a type of `std` that an edition renames (editions.renames).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rename {
    /// The type.
    pub owner: Owner<'static>,
    /// The name of the method in the earlier editions.
    pub from: &'static str,
    /// The name of the method in the edition that renames it.
    pub to: &'static str,
}

/// An edition: its name, a year, and the renames it makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Edition {
    /// The name of the edition.
    pub name: &'static str,
    /// The renames the edition makes.
    pub renames: &'static [Rename],
}

const LIST: Owner<'static> = ("std.prelude", "List");
const MAP: Owner<'static> = ("std.prelude", "Map");
const STR: Owner<'static> = ("std.prelude", "str");
const STREAM: Owner<'static> = ("std.net", "Stream");
const SOCKET: Owner<'static> = ("std.net", "Socket");

const fn rename(owner: Owner<'static>, from: &'static str, to: &'static str) -> Rename {
    Rename { owner, from, to }
}

/// The editions, oldest first (editions.edition), with what each renames (editions.renames).
pub const EDITIONS: &[Edition] = &[
    Edition {
        name: "2027",
        renames: &[],
    },
    Edition {
        name: "2028",
        renames: &[
            rename(MAP, "extend", "merge"),
            rename(STR, "find", "index_of"),
            rename(STR, "rfind", "last_index_of"),
            rename(STR, "count", "count_of"),
            rename(LIST, "remove", "remove_at"),
            rename(STREAM, "set_timeout", "set_timeout_ms"),
            rename(SOCKET, "set_timeout", "set_timeout_ms"),
        ],
    },
];

/// The first edition, which a package without an `edition` is of (editions.edition).
#[must_use]
pub fn first() -> &'static Edition {
    &EDITIONS[0]
}

/// The newest edition.
#[must_use]
pub fn newest() -> &'static Edition {
    &EDITIONS[EDITIONS.len() - 1]
}

/// The edition named `name`.
#[must_use]
pub fn named(name: &str) -> Option<&'static Edition> {
    EDITIONS.iter().find(|e| e.name == name)
}

/// A function or a constant that a release after the first added to an inherent `impl` block of
/// `std` (editions.added-methods).
struct Added {
    /// The type.
    owner: Owner<'static>,
    /// The name of the function or the constant.
    name: &'static str,
    /// Its first edition, the year of the first January release that has it.
    first: &'static str,
}

/// Everything that later releases than the first added to the inherent `impl` blocks of `std`,
/// but for the new names of renamed methods, which [`EDITIONS`] holds.
const ADDED: &[Added] = &[Added {
    owner: LIST,
    name: "pop_at",
    first: "2028",
}];

/// The first edition of the inherent function or constant `name` of the type `owner`, if a later
/// release than the first added it to `std`, or an edition gave a method that name
/// (editions.added-methods).
#[must_use]
pub fn added_in(owner: Owner<'_>, name: &str) -> Option<&'static str> {
    let added = ADDED.iter().find(|a| a.owner == owner && a.name == name);
    added.map(|a| a.first).or_else(|| {
        let gives = |e: &&Edition| e.renames.iter().any(|r| r.owner == owner && r.to == name);
        EDITIONS.iter().find(gives).map(|e| e.name)
    })
}

/// Whether the inherent function or constant `name` of the type `owner` is one that a release
/// added to `std` and that yields to a trait's in a package of `edition`: one whose first edition
/// is later (editions.added-methods). An edition is named for its year, so the names' order is
/// the editions'.
#[must_use]
pub fn yields(edition: &str, owner: Owner<'_>, name: &str) -> bool {
    added_in(owner, name).is_some_and(|first| edition < first)
}

/// Whether an edition after `edition` takes `name` from a method of a type of `std`
/// (editions.renames). No use of any other name is one that `stilt migrate` renames.
#[must_use]
pub fn takes(edition: &str, name: &str) -> bool {
    let mut later = EDITIONS.iter().filter(|e| e.name > edition);
    later.any(|e| e.renames.iter().any(|r| r.from == name))
}

/// Whether an edition takes `name` from a method of a type of `std` or gives it to one
/// (editions.renames and editions.added-methods), so that a use of it can mean something else in a
/// later edition.
#[must_use]
pub fn changes(name: &str) -> bool {
    let renames = |e: &Edition| e.renames.iter().any(|r| r.from == name || r.to == name);
    EDITIONS.iter().any(renames) || ADDED.iter().any(|a| a.name == name)
}

/// The other name of the method that `std` declares as `declared` on the type `owner`, in a package
/// of `edition`, which a later one takes away (editions.renames).
#[must_use]
pub fn old_name(edition: &str, owner: Owner<'_>, declared: &str) -> Option<&'static str> {
    let mut later = EDITIONS.iter().filter(|e| e.name > edition);
    later.find_map(|e| {
        let gives = |r: &&Rename| r.owner == owner && r.to == declared;
        e.renames.iter().find(gives).map(|r| r.from)
    })
}

/// The editions as messages list them: `2027 and 2028`.
#[must_use]
pub fn listed() -> String {
    let names: Vec<&str> = EDITIONS.iter().map(|e| e.name).collect();
    match names.as_slice() {
        [] => String::new(),
        [one] => (*one).to_owned(),
        [init @ .., last] => format!("{} and {last}", init.join(", ")),
    }
}

/// What a method's name written in a package means (editions.renames): `std` declares each method
/// by its newest name.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Named<'a> {
    /// What `std` declares by this name, if it declares it.
    Declared(&'a str),
    /// A name that the package's edition, or an earlier one, took away, and that names nothing.
    Renamed {
        /// The name that the package writes the method by.
        to: &'static str,
        /// The edition that gave it that name.
        edition: &'static str,
    },
}

/// What `written`, as a member of the type `owner`, names in a package of `edition`. In a package
/// of an edition before a rename's, both names name the method.
#[must_use]
pub fn resolve<'a>(edition: &str, owner: Owner<'_>, written: &'a str) -> Named<'a> {
    let mut name = written;
    let mut taken = None;
    for e in EDITIONS {
        // The package writes the name that its own edition gives, whatever a later one does.
        if taken.is_some() && e.name > edition {
            break;
        }
        let renamed = (e.renames.iter()).find(|r| r.owner == owner && r.from == name);
        let Some(r) = renamed else { continue };
        name = r.to;
        if e.name <= edition {
            taken = Some((r.to, e.name));
        }
    }
    match taken {
        Some((to, edition)) => Named::Renamed { to, edition },
        None => Named::Declared(name),
    }
}

#[cfg(test)]
mod tests {
    use super::{
        EDITIONS, LIST, MAP, Named, SOCKET, STR, STREAM, added_in, old_name, resolve, yields,
    };

    /// editions.added-methods. The interpreter's `test_editions.ml` checks the same.
    #[test]
    fn an_added_method_yields_before_its_first_edition() {
        assert!(yields("2027", LIST, "pop_at"));
        assert!(!yields("2028", LIST, "pop_at"));
        assert!(!yields("2031", LIST, "pop_at"));
        assert!(!yields("2027", LIST, "pop"));
        assert!(!yields("2027", ("main", "List"), "pop_at"));
    }

    /// editions.renames: each of the seven, by its type, its old name and its new one.
    const RENAMES: [(super::Owner<'static>, &str, &str); 7] = [
        (MAP, "extend", "merge"),
        (STR, "find", "index_of"),
        (STR, "rfind", "last_index_of"),
        (STR, "count", "count_of"),
        (LIST, "remove", "remove_at"),
        (STREAM, "set_timeout", "set_timeout_ms"),
        (SOCKET, "set_timeout", "set_timeout_ms"),
    ];

    #[test]
    fn both_names_name_the_method_before_the_rename_and_the_new_one_after() {
        for (owner, from, to) in RENAMES {
            assert_eq!(resolve("2027", owner, from), Named::Declared(to));
            assert_eq!(resolve("2027", owner, to), Named::Declared(to));
            let edition = "2028";
            assert_eq!(resolve("2028", owner, from), Named::Renamed { to, edition });
            assert_eq!(resolve("2028", owner, to), Named::Declared(to));
            // The old name was an inherent method's from the first release on.
            assert!(yields("2027", owner, to) && !yields("2028", owner, to));
            assert_eq!(added_in(owner, from), None);
            assert_eq!(old_name("2027", owner, to), Some(from));
            assert_eq!(old_name("2028", owner, to), None);
        }
    }

    #[test]
    fn a_method_of_another_type_keeps_its_name() {
        let set = ("std.prelude", "Set");
        for (owner, name) in [
            (LIST, "find"),
            (LIST, "extend"),
            (MAP, "remove"),
            (set, "remove"),
        ] {
            assert_eq!(resolve("2027", owner, name), Named::Declared(name));
            assert_eq!(resolve("2028", owner, name), Named::Declared(name));
        }
        let own = ("main", "Stream");
        assert_eq!(
            resolve("2028", own, "set_timeout"),
            Named::Declared("set_timeout")
        );
    }

    /// What `resolve` relies on: no edition gives a name that it also takes away.
    #[test]
    fn an_edition_gives_each_method_a_name_of_its_own() {
        for e in EDITIONS {
            for r in e.renames {
                let same = |o: &&super::Rename| o.owner == r.owner;
                assert!(!e.renames.iter().filter(same).any(|o| o.from == r.to));
                assert_eq!(
                    e.renames
                        .iter()
                        .filter(same)
                        .filter(|o| o.to == r.to)
                        .count(),
                    1
                );
            }
        }
    }
}
