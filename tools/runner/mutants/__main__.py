"""Check that the Lean model refuses programs with a mistake.

`mutants REFERENCE JUDGE` takes the programs of the conformance suite that the reference interpreter
exports (`stilt-ref model`) and that `stilt-mutants` derives accepted, puts one fault in each, and
gives `stilt-mutants` the result. The export leaves out the declarations that have an error, so no
program of the suite shows that the model refuses one: the mutants do.

A mutant is a fault of one kind at one place. Each program gets one of each kind that it has a place
for, the place that comes first by a hash of its name, so the same programs give the same mutants.
A mutant that is still derived is well typed after all, or a rule asks too little: explained.txt
lists those of the first sort, one by one, each with its reason. The check fails for one that isn't
listed, for a listed one that is refused or that no longer exists, and for one that the judge can't
read. `--one-in N` keeps one program in N, by the same hash.
"""

import argparse
import os
import sys
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

from judging import ROOT, Found, Mutant, judge_all, rank

EXPLAINED = Path(__file__).parent / "explained.txt"


def programs() -> list[str]:
    """The suite's programs, each a file or the folder of a `main.lt`."""
    found: list[str] = []
    for folder, below, files in os.walk(ROOT / "conformance"):
        below[:] = sorted(d for d in below if not d.startswith("_"))
        here = os.path.relpath(folder, ROOT)
        if "main.lt" in files:
            found.append(here)
            below.clear()
        else:
            found += [f"{here}/{f}" for f in sorted(files) if f.endswith(".lt")]
    return found


def explained() -> set[Mutant]:
    """The survivors that explained.txt lists, each with its reason."""
    listed = set()
    for line in EXPLAINED.read_text().splitlines():
        if line and not line.startswith("#"):
            program, kind, place, why = line.split("\t")
            if not why:
                sys.exit(f"ERROR explained.txt gives no reason: {line}")
            listed.add((program, kind, place))
    return listed


def report(parts: list[Found], left_out: set[str]) -> bool:
    """Shows what became of the mutants, and whether nothing is wrong. The programs `left_out` of a
    sample keep their reasons."""
    judged = {test for part in parts for test in part.judged}
    kinds = sum((part.kinds for part in parts), Counter())
    survivors = {mutant for part in parts for mutant in part.survivors}
    unread = [one for part in parts for one in part.unread]
    listed = {mutant for mutant in explained() if mutant[0] not in left_out}
    for mutant in sorted(survivors - listed):
        print("ERROR derived, and explained.txt gives no reason:", "\t".join(mutant))
    for mutant in sorted(listed - survivors):
        print("ERROR refused, or no longer a mutant, so explained.txt can drop it:", "\t".join(mutant))
    for mutant, why in unread:
        print("ERROR not a program that the model reads:", "\t".join(mutant), why)
    for test in sorted(test for part in parts for test in part.slow):
        print("The export took over 60 s, so no mutant is made of", test)
    print(
        f"{kinds.total()} mutants of {len(kinds)} kinds, of {len(judged)} programs: "
        f"{kinds.total() - len(survivors) - len(unread)} refused, {len(survivors)} derived, "
        f"{len(survivors & listed)} of them explained; "
        f"{sum(part.underived for part in parts)} programs aren't derived themselves"
    )
    return bool(judged) and survivors == listed and not unread


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("reference", type=os.path.abspath)
    parser.add_argument("judge", type=os.path.abspath)
    parser.add_argument("--one-in", type=int, default=1, metavar="N")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 1)
    options = parser.parse_args()
    ranked = sorted(programs(), key=rank)
    chosen = ranked[: -(-len(ranked) // options.one_in)]
    # Short lists, so that one slow program doesn't leave the other processes idle.
    lists = [chosen[k :: options.jobs * 8] for k in range(options.jobs * 8)]
    lists = [tests for tests in lists if tests]
    with ProcessPoolExecutor(options.jobs) as pool:
        n = len(lists)
        parts = list(pool.map(judge_all, [options.reference] * n, [options.judge] * n, lists))
    if not report(parts, set(ranked) - set(chosen)):
        sys.exit(1)


if __name__ == "__main__":
    main()
