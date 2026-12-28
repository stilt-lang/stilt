//! What a release may change of the tables (versions.unicode-kept): a release of January may
//! move them to a later version of Unicode, and every other holds those of the release before.

use std::process::Command;

use crate::pack::Tables;
use crate::root;

/// The numbers of a version, `YYYY.M.PATCH` of the toolchain or `A.B.C` of Unicode, which order
/// versions.
fn numbers(version: &str) -> Option<[u32; 3]> {
    let mut parts = version.trim().split('.').map(str::parse);
    let mut next = || parts.next()?.ok();
    let found = [next()?, next()?, next()?];
    parts.next().is_none().then_some(found)
}

/// The latest of `tags` that isn't later than `version`: the last release, when `VERSION` holds
/// `version`, whether that release or the next.
pub(crate) fn last<'a>(version: &str, tags: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let version = numbers(version)?;
    (tags.into_iter())
        .filter(|tag| numbers(tag).is_some_and(|tag| tag <= version))
        .max_by_key(|tag| numbers(tag))
}

/// Why a toolchain whose `VERSION` holds `version` can't hold the tables `now`, when the last
/// release, tagged `tag`, held `then`.
pub(crate) fn refusal(version: &str, tag: &str, now: &Tables, then: &Tables) -> Option<String> {
    if now == then {
        return None;
    }
    let held = if now.version == then.version {
        let unicode = &now.version;
        format!("std/text.lt's tables of Unicode {unicode} aren't those that release {tag} held.")
    } else {
        let (now, then) = (&now.version, &then.version);
        format!("std/text.lt holds Unicode {now}, and release {tag} held {then}.")
    };
    let [year, month, _] = numbers(version).expect("VERSION is YYYY.M.PATCH");
    if month != 1 || numbers(version) <= numbers(tag) {
        return Some(format!(
            "{held} Only a January release changes the tables (versions.unicode-kept): restore \
             them, or wait for {}.1.0.",
            year + 1
        ));
    }
    (numbers(&now.version) <= numbers(&then.version)).then(|| {
        format!(
            "{held} A January release changes the tables only to those of a later version of \
             Unicode (versions.unicode-kept)."
        )
    })
}

/// What `git` prints in the repository, if it succeeds.
pub(crate) fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git")
        .args(args)
        .current_dir(root())
        .output()
        .ok()?;
    out.status
        .success()
        .then(|| String::from_utf8_lossy(&out.stdout).into_owned())
}
