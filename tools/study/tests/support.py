"""What the tests share: a small task in memory, and scripted agents."""

from pathlib import Path

from harness import tasks
from harness.item import Item, of_task
from harness.languages import LANGUAGES
from harness.models import Fake
from harness.spec import Type

DOUBLE = tasks.Task(
    name="double", path=Path("/nowhere"), title="Double a number", kind="algorithm", difficulty=1,
    statement="Give twice the number, and 0 for a negative one.", function="double",
    params=(("n", Type("int")),), returns=Type("int"),
    cases=(tasks.Case(True, [2], 4), tasks.Case(False, [0], 0), tasks.Case(False, [-3], 0)),
)

RIGHT = {
    "stilt": "pub fn double(n: i64) -> i64 { n.max(0) * 2 }\n",
    "python": "def double(n: int) -> int:\n    return max(n, 0) * 2\n",
    "rust": "pub fn double(n: i64) -> i64 {\n    n.max(0) * 2\n}\n",
    "typescript": "export function double(n: number): number {\n  return Math.max(n, 0) * 2;\n}\n",
}
# Passes the public test, and fails a hidden one.
NAIVE = {k: v.replace("n.max(0)", "n").replace("max(n, 0)", "n").replace("Math.n", "n") for k, v in RIGHT.items()}
WRONG = {k: v.replace("* 2", "* 3") for k, v in RIGHT.items()}
BROKEN = {
    "stilt": "pub fn double(n: i64) -> i64 { m * 2 }\n",
    "python": "def double(n: int) -> int\n    return 2 * n\n",
    "rust": "pub fn double(n: i64) -> i64 { m * 2 }\n",
    "typescript": "export function double(n: number): number { return m * 2; }\n",
}


def item(language: str, condition: str = "full") -> Item:
    return of_task(DOUBLE, language, condition)


def scripted(*steps: object, constrains: bool = False) -> Fake:
    """An agent that plays `steps`. A step that is a function gets the results of the step before it."""
    def script(_: str):
        seen = None
        for step in steps:
            seen = yield (step(seen) if callable(step) else step)

    return Fake(script, constrains=constrains)


def missing() -> list[str]:
    return [language.key for language in LANGUAGES.values() if language.available()]
