# /// script
# requires-python = ">=3.12"
# dependencies = ["anthropic>=2.25", "numpy>=2", "openai>=3.76", "tiktoken>=0.12"]
# ///
"""The studies of how agents write Stilt: the agent study, the error-tax study and the macro study.

`uv run tools/study/study.py COMMAND`, where COMMAND is one of these:

- `check` checks the tasks and the mistakes: each solution passes its tests, and each start fails.
- `test` runs the unit tests of the harness and of the analysis.
- `guide` counts the tokens of the agent guide against the goal guide-fits-context.
- `estimate` gives the tokens and the price of a full run, and `power` what 100 tasks can show.
- `run STUDY` runs a study. A model that costs money needs `--budget`, in output tokens.
- `report FILE...` gives what the results say about the goals.
"""

import argparse
import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

from harness import errortax, macros, tasks, verify  # noqa: E402
from harness.conditions import CONDITIONS, FULL  # noqa: E402
from harness.item import Item, of_task  # noqa: E402
from harness.languages import LANGUAGES  # noqa: E402

# The most tokens of the guide (goal guide-fits-context).
GUIDE_LIMIT = 2500
RESULTS = tasks.ROOT / "target/study"
STUDIES = ("agent", errortax.STUDY, macros.STUDY)


def missing(languages: list[str]) -> list[str]:
    found = {key: LANGUAGES[key].available() for key in languages}
    return [f"{key}: {why}" for key, why in found.items() if why]


def check(args: argparse.Namespace) -> int:
    chosen = [t for t in tasks.load_all() if not args.only or t.name in args.only]
    wrong = missing(args.languages) or verify.verify(chosen, args.languages, args.jobs)
    said = f"{len(chosen)} tasks are sound in {', '.join(args.languages)}"
    if not wrong and not args.only and set(args.languages) == set(LANGUAGES):
        wrong = errortax.verify(args.jobs) + macros.verify()
        said += f", and so are {len(errortax.pairs())} mistakes and {len(macros.tasks())} tasks of the macro study"
    print("\n\n".join(wrong) or said)
    return bool(wrong)


def test(args: argparse.Namespace) -> int:
    suite = unittest.defaultTestLoader.discover(str(HERE / "tests"), top_level_dir=str(HERE))
    return not unittest.TextTestRunner(verbosity=args.verbose + 1).run(suite).wasSuccessful()


def guide(_: argparse.Namespace) -> int:
    from harness.prompts import page
    from harness.tokens import BASKET, count

    for name in ("stilt", "examples", "compile_time"):
        print(f"guide/{name}.md: " + ", ".join(f"{count(page(name), e)} tokens on {e}" for e in BASKET))
    size = count(page("stilt"))
    print(f"guide-fits-context: {size} of {GUIDE_LIMIT} tokens, {'met' if size <= GUIDE_LIMIT else 'not met'}")
    return size > GUIDE_LIMIT


def estimate(_: argparse.Namespace) -> int:
    from harness.estimate import table

    print(table())
    return 0


def power(args: argparse.Namespace) -> int:
    from harness.simulate import SCENARIOS, power as chance

    print(f"How often {args.tasks} tasks with {args.runs} runs find each goal met, over {args.rounds} studies:\n")
    for name, truth in SCENARIOS.items():
        found = ", ".join(f"{goal} {share:.0%}" for goal, share in
                          chance(truth, args.tasks, args.runs, args.rounds).items())
        print(f"- {name}: {found}")
    return 0


def items(args: argparse.Namespace) -> list[Item]:
    if args.study == errortax.STUDY:
        found = errortax.items()
    elif args.study == macros.STUDY:
        found = macros.items()
    else:
        found = [of_task(t, language, condition) for t in tasks.load_all() for language in args.languages
                 for condition in args.conditions if language == "stilt" or condition == FULL]
    return [i for i in found if not args.only or i.task.name in args.only]


def player(chosen: list[Item]) -> object:
    """A model that costs nothing: it hands in the reference solution, for a dry run."""
    from harness.models import Fake
    from harness.prompts import task

    def solution(item: Item) -> str:
        stem = macros.STEMS[item.name.split(":")[1]] if item.study == macros.STUDY else "solution"
        return item.task.solution(item.language, stem)

    known = {task(item): solution(item) for item in chosen}

    def script(prompt: str):
        yield "write_solution", {"text": known[prompt]}

    return Fake(script, "fake")


def run(args: argparse.Namespace) -> int:
    from harness.models import named
    from harness.runner import Store, study

    chosen = items(args)
    if why := missing(sorted({i.language for i in chosen})):
        sys.exit("\n".join(why))
    if args.models != ["fake"] and args.budget is None:
        sys.exit("a run with a real model costs money: give the most output tokens it may use, as `--budget 100000`, "
                 "after reading what `estimate` says")
    models = [player(chosen) if name == "fake" else named(name) for name in args.models]
    store = Store(args.out / args.study)
    errors = study(models, chosen, store, runs=args.runs, jobs=args.jobs, budget=args.budget)
    print("\n".join(errors), file=sys.stderr)
    print(store.path)
    return bool(errors)


def report(args: argparse.Namespace) -> int:
    from harness.analysis import analyse, table
    from harness.runner import read

    print(table(analyse([row for path in args.files for row in read(path)])))
    return 0


def parsed() -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(required=True, metavar="COMMAND")

    def command(function: object, name: str) -> argparse.ArgumentParser:
        added = commands.add_parser(name)
        added.set_defaults(function=function)
        return added

    def selection(added: argparse.ArgumentParser) -> None:
        added.add_argument("--only", nargs="*", metavar="TASK", help="the tasks to take, and not all")
        added.add_argument("--languages", nargs="*", default=list(LANGUAGES), choices=list(LANGUAGES))
        added.add_argument("--jobs", type=int, default=2, help="how many run at once")

    selection(command(check, "check"))
    command(test, "test").add_argument("--verbose", action="store_true")
    command(guide, "guide")
    command(estimate, "estimate")
    sized = command(power, "power")
    sized.add_argument("--tasks", type=int, default=100)
    sized.add_argument("--runs", type=int, default=5)
    sized.add_argument("--rounds", type=int, default=200)
    running = command(run, "run")
    running.add_argument("study", choices=STUDIES)
    running.add_argument("--models", nargs="+", required=True, metavar="MODEL",
                         help="`fake`, `claude:NAME@EFFORT` or `openai:NAME@EFFORT`")
    running.add_argument("--conditions", nargs="*", default=[FULL], choices=list(CONDITIONS))
    running.add_argument("--runs", type=int, default=5)
    running.add_argument("--budget", type=int, help="the most output tokens this command may use")
    running.add_argument("--out", type=Path, default=RESULTS)
    selection(running)
    command(report, "report").add_argument("files", nargs="+", type=Path)
    return parser.parse_args()


if __name__ == "__main__":
    arguments = parsed()
    sys.exit(arguments.function(arguments))
