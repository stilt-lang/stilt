"""The error-tax study: agents repair the same mistakes in Stilt and in Rust."""

import re
import tomllib
from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass

from .box import Box
from .item import Item
from .languages import LANGUAGES
from .tasks import HERE, ROOT, TASKS, Task, load

STUDY = "error-tax"
PAIR = ("stilt", "rust")
MISTAKES = HERE / "error_tax/mistakes.toml"
SUITE = ROOT / "tools/generator/mutants.ml"
TESTS = "tests"
ASKED = "The file holds a working solution, except for one mistake that slipped in. Find it and repair it."
FIXED = re.compile(r'\(\s*"(E\d{4})",\s*\[(.*?)\]\s*\)', re.DOTALL)


class BadMistake(ValueError):
    """A mistake that doesn't fit the solution it goes into."""


@dataclass(frozen=True)
class Mistake:
    """One mistake in one language: the code it should give, and the source that holds it."""

    code: str
    source: str


@dataclass(frozen=True)
class Pair:
    name: str
    kind: str
    task: Task
    sides: dict[str, Mistake]


def data() -> dict:
    return tomllib.loads(MISTAKES.read_text())


def plant(task: Task, language: str, lines: Sequence[str]) -> str:
    """The solution with `lines` at the top of the task's function."""
    source = task.solution(language)
    head = re.search(rf"^pub fn {task.function}\b[^\n]*\{{\n", source, re.MULTILINE)
    if not head:
        raise BadMistake(f"{task.name} ({language}): the signature doesn't end its line with a brace")
    indent = {"stilt": "  ", "rust": "    "}[language]
    planted = "".join(f"{indent}{line}\n" for line in lines)
    return source[:head.end()] + planted + source[head.end():]


def weave(task: Task, language: str, old: str, new: str) -> str:
    """The solution with the first place of `old` replaced by `new`."""
    source = task.solution(language)
    if old not in source:
        raise BadMistake(f"{task.name} ({language}): the solution doesn't hold `{old}`")
    return source.replace(old, new, 1)


def pairs() -> list[Pair]:
    out = []
    for kind, rows in data().items():
        for row in rows:
            if "reason" in row:
                continue
            task = load(TASKS / row["task"])
            sides = {}
            for language in PAIR:
                side = row[language]
                source = plant(task, language, side["lines"]) if kind == "planted" else \
                    weave(task, language, side["old"], side["new"])
                sides[language] = Mistake(side["code"], source)
            out.append(Pair(row["name"], kind, task, sides))
    return out


def items() -> list[Item]:
    return [Item(STUDY, pair.name, pair.task, language, start=pair.sides[language].source, instructions=ASKED)
            for pair in pairs() for language in PAIR]


def suite() -> list[tuple[str, list[str]]]:
    """The fixed mistakes of the generator's mutation suite, each with its code and its lines."""
    text = SUITE.read_text().split("let mistakes", 1)[1].split("\nlet ", 1)[0]
    unquoted = re.compile(r'"((?:[^"\\]|\\.)*)"')
    return [(code, [line.replace('\\"', '"') for line in unquoted.findall(lines)])
            for code, lines in FIXED.findall(text)]


def wrong_with(pair: Pair, language: str) -> str | None:
    """Why a mistake isn't what the table says, or None when it is."""
    side = pair.sides[language]
    with Box() as box:
        verdict = LANGUAGES[language].check(box, pair.task, side.source, pair.task.cases)
    if verdict.done:
        return f"{pair.name} ({language}): the program with the mistake passes"
    if verdict.compiled != (side.code == TESTS) or (side.code != TESTS and side.code not in verdict.text):
        return f"{pair.name} ({language}): expected {side.code}, got:\n{verdict.text}"
    return None


def verify(jobs: int = 4) -> list[str]:
    cells = [(pair, language) for pair in pairs() for language in PAIR]
    with ThreadPoolExecutor(jobs) as pool:
        return [why for why in pool.map(lambda cell: wrong_with(*cell), cells) if why]
