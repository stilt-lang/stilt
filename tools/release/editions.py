#!/usr/bin/env python3
"""Checks that a release introduces an edition only in January (editions.only-editions-break).

An edition is named for the year whose January release introduces it. So the release `TAG`, as
`2028.1.0`, is refused when the newest edition of the toolchain is of a later year than the tag's,
and when the tag is of another month than January and the release before it lacked that edition.
"""  # noqa: EXE001

import argparse
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EDITIONS = "compiler/stilt-pkg/src/edition.rs"


def editions(text):
    """The editions that the source of `stilt_pkg::edition` defines, oldest first."""
    block = text.split("pub const EDITIONS", 1)[1].split("];\n", 1)[0]
    found = re.findall(r'Edition \{\s*name: "(\d{4})"', block)
    if not found:
        sys.exit(f"error: {EDITIONS} defines no edition that this script can read")
    return found


def git(*args):
    """What a `git` command prints in the repository."""
    done = subprocess.run(["git", *args], cwd=ROOT, capture_output=True, text=True, check=True)
    return done.stdout


def before(tag):
    """The editions of the release `tag`, or of the last one before this commit."""
    tag = tag or git("describe", "--tags", "--abbrev=0", "HEAD^").strip()
    return editions(git("show", f"{tag}:{EDITIONS}"))


def problem(tag, newest, held):
    """Why `tag` can't be released with the newest edition `newest`, or None. `held` gives the
    editions of the release before it."""
    year, month, _ = (int(part) for part in tag.split("."))
    if int(newest) > year:
        return f"edition {newest} is introduced by {newest}.1.0, and {tag} comes before it"
    if month != 1 and newest not in held():
        return f"{tag} would introduce edition {newest}, which only a release of January may"
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("tag", help="the version to release, as 2028.1.0")
    parser.add_argument("--previous", help="the release before it, the latest tag by default")
    args = parser.parse_args()
    if not re.fullmatch(r"\d{4}\.\d{1,2}\.\d+", args.tag):
        sys.exit(f"error: {args.tag} is no version YYYY.M.PATCH")
    newest = editions((ROOT / EDITIONS).read_text())[-1]
    why = problem(args.tag, newest, lambda: before(args.previous))
    if why:
        sys.exit(f"error: {why}")
    print(f"{args.tag}: the newest edition is {newest}")


if __name__ == "__main__":
    main()
