//! Several Stilt libraries in one C program (c.library-names): every name a library defines
//! but its exported functions' takes a prefix of its own, so two libraries link together, each
//! with a runtime of its own, called from two threads at once, and a panic in one reports its
//! own file. The C programs are compiled by the system's `cc`.

use std::fs;
use std::path::{Path, PathBuf};

use object::read::archive::ArchiveFile;
use object::{Object, ObjectSymbol};

mod common;

use common::library::{library, link, run};

/// Two programs, `left` and `right`, each exporting a sum from 1 to `n` scaled by its own
/// factor, and `right` a function that panics in its own file.
fn two_libraries(group: &str, release: bool) -> PathBuf {
    let dir: PathBuf = common::directory("libraries", group);
    let left = "pub extern fn left_sum(n: i64) -> i64 {\n  var s = 0\n  for i in 1..=n { s += i }\n  s\n}\n";
    let right = "pub extern fn right_sum(n: i64) -> i64 {\n  var s = 0\n  for i in 1..=n { s += 2 * i }\n  s\n}\n\npub extern fn right_fail(n: i64) -> i64 / io {\n  let xs = [1, 2, 3]\n  xs[n]\n}\n";
    for (name, source) in [("left", left), ("right", right)] {
        let program = dir.join(name);
        fs::create_dir_all(&program).expect("a program directory");
        fs::write(program.join("main.lt"), source).expect("a program");
        let built = library(&program, &dir, name, release);
        assert!(built.status.success(), "{built:?}");
    }
    dir
}

const BOTH_C: &str = r#"#include <inttypes.h>
#include <pthread.h>
#include <stdio.h>
#include "left.h"
#include "right.h"

static void *work(void *arg) {
  int64_t *out = arg;
  *out = left_sum(100000) + right_sum(100000);
  return NULL;
}

int main(void) {
  pthread_t first, second;
  int64_t a = 0, b = 0;
  pthread_create(&first, NULL, work, &a);
  pthread_create(&second, NULL, work, &b);
  pthread_join(first, NULL);
  pthread_join(second, NULL);
  printf("%" PRId64 " %" PRId64 "\n", a, b);
  return 0;
}
"#;

#[test]
fn two_debug_libraries_link_into_one_c_program_called_from_two_threads() {
    let dir = two_libraries("debug", false);
    let linked = link(&dir, "both", BOTH_C, &["left", "right"]);
    assert!(linked.status.success(), "{linked:?}");
    let ran = run(&dir.join("both"));
    assert_eq!(common::stdout(&ran), "15000150000 15000150000\n", "{ran:?}");
}

#[test]
fn two_release_libraries_link_into_one_c_program_called_from_two_threads() {
    let dir = two_libraries("release", true);
    let linked = link(&dir, "both", BOTH_C, &["left", "right"]);
    assert!(linked.status.success(), "{linked:?}");
    let ran = run(&dir.join("both"));
    assert_eq!(common::stdout(&ran), "15000150000 15000150000\n", "{ran:?}");
}

const FAIL_C: &str = r#"#include <stdio.h>
#include "left.h"
#include "right.h"

int main(void) {
  printf("%lld\n", (long long)left_sum(3));
  fflush(stdout);
  printf("%lld\n", (long long)right_fail(7));
  return 0;
}
"#;

#[test]
fn a_panic_in_the_second_library_reports_its_own_file_and_ends_with_101() {
    let dir = two_libraries("panics", false);
    let linked = link(&dir, "fail", FAIL_C, &["left", "right"]);
    assert!(linked.status.success(), "{linked:?}");
    let ran = run(&dir.join("fail"));
    assert_eq!(ran.status.code(), Some(101), "{ran:?}");
    assert_eq!(common::stdout(&ran), "6\n", "{ran:?}");
    // `left`'s `main.lt` has five lines, so line 9 is `right`'s own file.
    let report = common::stderr(&ran);
    assert!(report.contains("index 7 is out of bounds"), "{report}");
    assert!(report.contains("at main.lt:9:3"), "{report}");
}

/// The names that the members of the archive at `path` define and a C program can name.
fn defined(path: &Path) -> Vec<String> {
    let bytes = fs::read(path).expect("the library reads");
    let archive = ArchiveFile::parse(&*bytes).expect("an archive");
    let mut found = Vec::new();
    for member in archive.members() {
        let data = member.expect("a member").data(&*bytes).expect("its bytes");
        let Ok(file) = object::File::parse(data) else {
            continue;
        };
        found.extend(
            (file.symbols())
                .filter(|s| s.is_global() && s.is_definition())
                .filter_map(|s| s.name().ok().map(str::to_owned)),
        );
    }
    found
}

/// Whether `name` starts with a library's prefix, after Mach-O's leading `_`.
fn prefixed(name: &str) -> bool {
    let name = if cfg!(target_os = "macos") {
        name.strip_prefix('_').unwrap_or(name)
    } else {
        name
    };
    let Some(rest) = name.strip_prefix("stilt_") else {
        return false;
    };
    rest.len() > 17
        && rest.as_bytes()[..16].iter().all(u8::is_ascii_hexdigit)
        && rest.as_bytes()[16] == b'_'
}

#[test]
fn a_library_defines_its_exports_and_otherwise_only_names_with_its_prefix() {
    let dir = two_libraries("names", false);
    let lead = if cfg!(target_os = "macos") { "_" } else { "" };
    let exports = [format!("{lead}right_sum"), format!("{lead}right_fail")];
    let names = defined(&dir.join("out").join("libright.a"));
    for export in &exports {
        assert!(names.contains(export), "{export} in {names:?}");
    }
    let other: Vec<&String> = (names.iter())
        .filter(|n| !exports.contains(n) && !prefixed(n))
        .collect();
    assert!(other.is_empty(), "{other:?}");
    let left = defined(&dir.join("out").join("libleft.a"));
    let prefix = |n: &str| {
        n.split('_')
            .nth(if lead.is_empty() { 1 } else { 2 })
            .map(str::to_owned)
    };
    let mine: Vec<_> = names
        .iter()
        .filter(|n| prefixed(n))
        .filter_map(|n| prefix(n))
        .collect();
    let theirs: Vec<_> = left
        .iter()
        .filter(|n| prefixed(n))
        .filter_map(|n| prefix(n))
        .collect();
    assert!(
        !mine.is_empty() && mine.iter().all(|p| *p == mine[0]),
        "{mine:?}"
    );
    assert!(theirs.iter().all(|p| *p != mine[0]), "{theirs:?}");
}
