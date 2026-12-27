"""Tasks: their format, and how they are read.

A task is a directory with `task.toml`, `cases.json`, a reference solution in each language, and,
when the task starts from code, the code it starts from in each language (`start.*`).
"""

import json
import tomllib
from dataclasses import dataclass, field
from pathlib import Path

from .spec import Declared, SpecError, Type, check, names, parse

HERE = Path(__file__).resolve().parents[1]
ROOT = HERE.parents[1]
TASKS = HERE / "tasks"
MACRO = HERE / "macro"
KINDS = ("algorithm", "text", "data", "model", "errors", "program", "repair", "extend")
MACRO_KINDS = ("reflection", "pattern-macro", "value-parameter")
KEYS = {"title", "kind", "difficulty", "statement", "function", "params", "returns", "raises", "types"}
EXTENSIONS = {"stilt": "lt", "python": "py", "rust": "rs", "typescript": "ts"}
# The files that a program's case may give, and what a case may expect of one.
PROGRAM_KEYS = {"public", "args", "stdin", "files", "stdout", "stderr", "status", "leaves"}
FUNCTION_KEYS = {"public", "args", "want", "raises"}


@dataclass(frozen=True)
class Case:
    """One test: a call of the function, or a run of the program."""

    public: bool
    args: list
    want: object = None
    raises: str | None = None
    stdin: str = ""
    files: dict[str, str] = field(default_factory=dict)
    stdout: str = ""
    stderr: str | None = None
    status: int = 0
    # The files that the run must leave, with their text.
    leaves: dict[str, str] = field(default_factory=dict)


@dataclass(frozen=True)
class Task:
    name: str
    path: Path
    title: str
    kind: str
    difficulty: int
    statement: str
    cases: tuple[Case, ...]
    function: str | None = None
    params: tuple[tuple[str, Type], ...] = ()
    returns: Type | None = None
    raises: bool = False
    types: dict[str, Declared] = field(default_factory=dict)

    @property
    def program(self) -> bool:
        return self.function is None

    def file(self, stem: str, language: str) -> Path:
        return self.path / f"{stem}.{EXTENSIONS[language]}"

    def start(self, language: str) -> str | None:
        """The code the task starts from, or None when it starts from a signature."""
        path = self.file("start", language)
        return path.read_text() if path.exists() else None

    def solution(self, language: str, stem: str = "solution") -> str:
        return self.file(stem, language).read_text()


def _declared(table: dict) -> dict[str, Declared]:
    out = {}
    for name, body in table.items():
        if set(body) == {"record"}:
            out[name] = Declared(name, fields={k: parse(t) for k, t in body["record"].items()})
        elif set(body) == {"variants"}:
            variants = {v: {k: parse(t) for k, t in f.items()} for v, f in body["variants"].items()}
            out[name] = Declared(name, variants=variants)
        else:
            raise SpecError(f"`{name}` holds `record` or `variants`")
    for d in out.values():
        if unknown := d.mentions() - set(out):
            raise SpecError(f"`{d.name}` names {sorted(unknown)}, which the task doesn't declare")
    return out


def _case(data: dict, task: Task) -> Case:
    allowed = PROGRAM_KEYS if task.program else FUNCTION_KEYS
    if extra := set(data) - allowed:
        raise SpecError(f"a case holds {sorted(extra)}")
    case = Case(**{"public": False, "args": [], **data})
    if task.program:
        return case
    if len(case.args) != len(task.params):
        raise SpecError(f"{case.args!r} doesn't give each parameter")
    for value, (_, t) in zip(case.args, task.params, strict=True):
        check(value, t, task.types)
    if ("raises" in data) == ("want" in data) or ("raises" in data and not task.raises):
        raise SpecError("a case holds `want`, or `raises` where the function can raise")
    if "want" in data:
        check(case.want, task.returns, task.types)
    return case


def _floats_at_top(t: Type, top: bool = True) -> bool:
    if t.name == "float":
        return top
    return all(_floats_at_top(a, False) for a in t.args)


def load(path: Path, kinds: tuple[str, ...] = KINDS) -> Task:
    """The task of the directory `path`. Raises SpecError, naming the task, if it isn't one."""
    try:
        data = tomllib.loads((path / "task.toml").read_text())
        if extra := set(data) - KEYS:
            raise SpecError(f"task.toml holds {sorted(extra)}")
        if data["kind"] not in kinds:
            raise SpecError(f"kind must be one of {', '.join(kinds)}")
        types = _declared(data.get("types", {}))
        function = data.get("function")
        task = Task(
            name=path.name, path=path, title=data["title"], kind=data["kind"],
            difficulty=data["difficulty"], statement=data["statement"].strip(), cases=(),
            function=function, types=types, raises=data.get("raises", False),
            params=tuple((n, parse(t)) for n, t in data.get("params", [])),
            returns=parse(data["returns"]) if function else None,
        )
        used = set().union(*(names(t) for _, t in task.params), names(task.returns or Type("int")))
        if used - set(types):
            raise SpecError(f"the signature names {sorted(used - set(types))}")
        if task.returns and not _floats_at_top(task.returns):
            raise SpecError("a float is compared with a tolerance only as the whole result")
        cases = [_case(c, task) for c in json.loads((path / "cases.json").read_text())]
        if not any(c.public for c in cases) or sum(not c.public for c in cases) < 3:
            raise SpecError("a task has a public case, and three hidden ones or more")
    except (SpecError, KeyError, TypeError, json.JSONDecodeError, tomllib.TOMLDecodeError) as e:
        raise SpecError(f"{path.name}: {type(e).__name__}: {e}") from e
    return Task(**{**task.__dict__, "cases": tuple(cases)})


def load_all(directory: Path = TASKS, kinds: tuple[str, ...] = KINDS) -> list[Task]:
    return [load(p.parent, kinds) for p in sorted(directory.glob("*/task.toml"))]


def planned() -> list[dict]:
    """The tasks still to write: each one's name, title and kind."""
    return tomllib.loads((TASKS / "planned.toml").read_text())["task"]
