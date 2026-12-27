"""What an agent reads before it starts, and the tools it gets."""

import re
from functools import cache

from .conditions import CONTEXT, GRAMMAR, PROPERTIES
from .item import Item
from .languages import LANGUAGES
from .languages.base import quoted
from .models import Tool
from .tasks import HERE, ROOT, Case

GUIDE = HERE / "guide"
SECTION = re.compile(r"<!-- (\w+) -->\n(.*?)<!-- end -->\n", re.DOTALL)
# The section of the guide that a feature owns.
OWNERS = {"holes": CONTEXT, "properties": PROPERTIES}

RULES = """\
You solve one programming task in {language}. The solution is one file, `{file}`, which uses only \
the language's standard library.

Work through the tools. `write_solution` and `edit_solution` change the file, then compile it and \
run its tests, and answer with what they found. The task ends by itself when everything passes. \
Hidden tests then check the solution against the whole statement, so follow the statement and not \
only the tests you see. You can't read other files or reach the network.
"""

VERSIONS = {
    "python": "The file runs with {version}, and its tests with `unittest`.",
    "rust": "The file compiles with {version}, in the 2024 edition, without other crates.",
    "typescript": "The file is checked with {version}, in strict mode, and runs in Node with its "
                  "types stripped, so it can't use `enum` or parameter properties.",
}


@cache
def page(name: str, on: frozenset[str] = frozenset((CONTEXT, PROPERTIES))) -> str:
    """A page of the guide, without the sections of the features that are off."""
    text = (GUIDE / f"{name}.md").read_text()
    return SECTION.sub(lambda m: m[2] if OWNERS[m[1]] in on else "", text)


def guide(item: Item, on: frozenset[str]) -> str:
    """The pages that teach the language: only Stilt needs them."""
    if item.language != "stilt":
        return VERSIONS[item.language].format(version=LANGUAGES[item.language].version())
    return "\n".join(page(name, on) for name in ("stilt", "examples", *item.pages))


def system(item: Item) -> str:
    language = LANGUAGES[item.language]
    return RULES.format(language=language.title, file=language.file(item.task))


def described(case: Case) -> str:
    """A run of a program, as an agent reads it."""
    lines = [f"- arguments: {quoted(' '.join(case.args)) if case.args else 'none'}"]
    if len(case.args) > 1:
        lines = [f"- arguments: {', '.join(map(quoted, case.args))}"]
    lines += [f"  file {name}: {quoted(text)}" for name, text in case.files.items()]
    lines += [f"  stdin: {quoted(case.stdin)}"] if case.stdin else []
    lines.append(f"  stdout: {quoted(case.stdout)}")
    lines += [f"  stderr: {quoted(case.stderr)}"] if case.stderr is not None else []
    lines += [f"  exit status: {case.status}"] if case.status else []
    lines += [f"  file {name} at the end: {quoted(text)}" for name, text in case.leaves.items()]
    return "\n".join(lines)


def task(item: Item) -> str:
    language, work = LANGUAGES[item.language], item.task
    public = [case for case in work.cases if case.public]
    fence = {"stilt": "stilt", "python": "python", "rust": "rust", "typescript": "ts"}[item.language]
    parts = [f"# {work.title}", work.statement]
    parts += [item.instructions] if item.instructions else []
    if item.start:
        parts.append(f"`{language.file(work)}` holds this now:\n\n```{fence}\n{item.start.strip()}\n```")
    else:
        parts.append(f"`{language.file(work)}` is empty now, and holds the whole program.")
    if work.program:
        parts.append("Some of the runs that check it:\n\n" + "\n".join(map(described, public)))
    else:
        tests = "\n\n".join(language.test(work, n, case) for n, case in enumerate(public, 1))
        parts.append(f"Some of its tests, which are in a file of their own:\n\n```{fence}\n{tests}\n```")
    return "\n\n".join(parts) + "\n"


@cache
def grammar() -> str:
    return (ROOT / "reference/grammar/stilt.lark").read_text()


def tools(item: Item, on: frozenset[str]) -> list[Tool]:
    """The tools of a run. Only Stilt has `show`, and edits that name a part by its hash."""
    file = LANGUAGES[item.language].file(item.task)
    out = [Tool(
        "write_solution", f"Replaces the whole text of `{file}`, then checks it.",
        {"text": "The new text of the file."}, text="text",
        grammar=grammar() if GRAMMAR in on else None,
    )]
    if item.language == "stilt":
        out.append(Tool(
            "edit_solution", "Replaces a declaration or a body, then checks the file.",
            {"at": "The address of the part with its hash, as `solution.area/body#c014`.",
             "new": "The new text of the part."},
        ))
        holes = ", and what a hole `?` expects and what fits it" if CONTEXT in on else ""
        out.append(Tool(
            "show", f"Shows a part of the file: its text, its address with its hash, what the "
                    f"compiler inferred{holes}.",
            {"address": "A module, as `solution`, or a part, as `solution.area`."},
        ))
    else:
        out.append(Tool(
            "edit_solution", "Replaces one place of the file, then checks the file.",
            {"old": "The text to replace, which must stand in the file once.", "new": "The new text."},
        ))
    out.append(Tool(
        "run_python", "Runs a Python script apart from the solution, and gives what it prints.",
        {"code": "The script."},
    ))
    return out
