//! Bindings whose keys name a type through another one's argument (repl.bindings-across-edits).

use super::Session;

/// A map of lists finds its keys by the hashes of their elements, so it goes when the elements'
/// `hash` answers otherwise, and stays through an edit that no `hash` reaches.
#[test]
fn a_map_of_lists_relies_on_what_their_elements_answer() {
    let main = "type Key = { id: i64 }\n\nfn mixed(n: i64) -> u64 { n.hash() }\n\nfn apart(n: i64) -> i64 { n + 1 }\n\nimpl Eq for Key {\n  fn eq(self, other: Key) -> bool { self.id == other.id }\n}\n\nimpl Hash for Key {\n  fn hash(self) -> u64 { mixed(self.id) }\n}\n\nfn key() -> Key { Key { id: 3 } }\n\nfn main() {}\n";
    let mut s = Session::start("lists_of_keys", &[("main.lt", main)]);
    s.answers(
        "let m = Map.from_entries([([key()], 7)])",
        "m: Map<List<Key>, i64>",
    );
    s.answers("let rows = [[key()]]", "rows: List<List<Key>>");
    s.edit("{ n + 1 }", "{ n + 2 }");
    s.answers("m.len() + apart(1)", "4: i64");
    assert!(!s.stderr().contains("note:"), "{}", s.stderr());
    s.edit("{ n.hash() }", "{ (n * 31 + 5).hash() }");
    s.reports("m", "Unknown name `m`");
    let note = "note: `m` is dropped, since its type, `Map<List<Key>, i64>`, relies on what `Hash` answers for `Key`, which the edit changed\n";
    assert!(s.stderr().contains(note), "{}", s.stderr());
    s.answers("rows.len()", "1: i64");
    assert_eq!(s.stderr().matches("note:").count(), 1, "{}", s.stderr());
    assert_eq!(s.end(), 0);
}
