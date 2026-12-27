"""The macro study: the same tasks solved with compile-time code, and without it."""

import re

from .box import Box
from .item import Item
from .languages import LANGUAGES
from .tasks import MACRO, MACRO_KINDS, Task, load_all

STUDY = "macro"
WITH, WITHOUT = "compile-time", "by-hand"
VARIANTS = (WITH, WITHOUT)
# The stem of each variant's reference solution.
STEMS = {WITH: "compile_time", WITHOUT: "solution"}
ASKED = {
    "reflection": "read the fields or the variants of the type through its shape, `T.shape()`, "
                  "instead of naming them one by one",
    "pattern-macro": "declare a pattern macro with `syntax`, and use it for the part that repeats",
    "value-parameter": "declare a type or a function with a value parameter, as `p` in `Mod<p: i64>`, "
                       "and use it for the part that repeats",
}
MACRO_ITEM = re.compile(r"^\s*(pub\s+)?(syntax|macro)\s", re.MULTILINE)


def uses(task: Task, source: str) -> bool:
    """Whether a solution has compile-time code of its own: a macro, or a feature of the `meta` tier."""
    if MACRO_ITEM.search(source):
        return True
    stilt = LANGUAGES["stilt"]
    with Box() as box:
        return stilt.tier(box, task, source) == "meta"


def instructions(task: Task, variant: str) -> str:
    if variant == WITH:
        return f"Solve it with compile-time code: {ASKED[task.kind]}."
    return ("Solve it without compile-time code: no macro of your own, no `std.meta`, no `comptime` and "
            "no value parameter.")


def item(task: Task, variant: str) -> Item:
    def accept(source: str) -> str | None:
        if uses(task, source) == (variant == WITH):
            return None
        return f"the solution {'has no' if variant == WITH else 'has'} compile-time code"

    return Item(
        STUDY, f"{task.name}:{variant}", task, "stilt", start=LANGUAGES["stilt"].start(task),
        instructions=instructions(task, variant), accept=accept,
        pages=("compile_time",) if variant == WITH else (),
    )


def tasks() -> list[Task]:
    return load_all(MACRO, MACRO_KINDS)


def items() -> list[Item]:
    return [item(task, variant) for task in tasks() for variant in VARIANTS]


def verify() -> list[str]:
    """What is wrong with the study's tasks: each variant's solution passes, and is what it says."""
    wrong = []
    for task in tasks():
        for variant in VARIANTS:
            source = task.solution("stilt", STEMS[variant])
            with Box() as box:
                verdict = LANGUAGES["stilt"].check(box, task, source, task.cases, hidden=True)
            if not verdict.done:
                wrong.append(f"{task.name} ({variant}): the solution fails:\n{verdict.text}")
            elif why := item(task, variant).accept(source):
                wrong.append(f"{task.name} ({variant}): {why}")
    return wrong
