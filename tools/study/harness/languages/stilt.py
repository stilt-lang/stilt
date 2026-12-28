"""Stilt: `stilt test --json`, whose verdict the agent reads as it is, and path-and-hash edits."""

import dataclasses
import json
import os
import subprocess
from collections.abc import Sequence
from functools import cached_property
from pathlib import Path

from ..box import Box
from ..spec import Declared, Type, variant
from ..tasks import ROOT, Case, Task
from .base import CHECK_SECONDS, Language, Verdict, clipped, tool_failed

SCALARS = {"int": "i64", "float": "f64", "bool": "bool", "str": "str"}
ESCAPES = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t", "\0": "\\0", "{": "\\{"}
# What an ablation turns off in what the compiler says.
CONTEXT = "context"
PROPERTIES = "properties"


def written(t: Type, module: str = "") -> str:
    args = [written(a, module) for a in t.args]
    if t.name == "tuple":
        return f"({', '.join(args)}{',' if len(args) == 1 else ''})"
    generic = {"list": "List", "option": "Option", "map": "Map"}.get(t.name)
    return f"{generic}<{', '.join(args)}>" if generic else SCALARS.get(t.name, module + t.name)


def string(text: str) -> str:
    return '"' + "".join(ESCAPES.get(c, c) for c in text) + '"'


def value(v: object, t: Type, declared: dict[str, Declared]) -> str:
    if t.name == "str":
        return string(v)
    if t.name == "float":
        return repr(float(v))
    if t.name in SCALARS:
        return str(v).lower()
    if t.name == "option":
        return "None" if v is None else f"Some({value(v, t.args[0], declared)})"
    if t.name in declared:
        d = declared[t.name]
        if not d.variants:
            fields = ", ".join(f"{k}: {value(v[k], x, declared)}" for k, x in d.fields.items())
            return f"solution.{d.name} {{ {fields} }}"
        name, fields = variant(v)
        payload = ", ".join(value(fields[k], x, declared) for k, x in d.variants[name].items())
        return f"solution.{name}({payload})" if payload else f"solution.{name}"
    if t.name == "tuple":
        items = [value(x, a, declared) for x, a in zip(v, t.args, strict=True)]
        return f"({', '.join(items)}{',' if len(items) == 1 else ''})"
    if t.name == "map":
        pairs = [f"({value(k, t.args[0], declared)}, {value(x, t.args[1], declared)})" for k, x in v]
        return f"Map.from_entries([{', '.join(pairs)}])"
    return f"[{', '.join(value(x, t.args[0], declared) for x in v)}]"


def declaration(d: Declared) -> str:
    def fields(types: dict[str, Type]) -> str:
        return ", ".join(f"{k}: {written(t)}" for k, t in types.items())

    if not d.variants:
        return f"pub type {d.name} = {{ {fields(d.fields)} }}\n"
    cases = [f"{name}({fields(types)})" if types else name for name, types in d.variants.items()]
    return f"pub type {d.name} = | {' | '.join(cases)}\n"


class Stilt(Language):
    key = "stilt"
    title = "Stilt"
    shows = True

    def __init__(self, off: frozenset[str] = frozenset()):
        self.off = off

    @cached_property
    def compiler(self) -> Path | None:
        """The compiler that STILT names, or the repository's."""
        places = [Path(os.environ["STILT"])] if "STILT" in os.environ else [
            ROOT / "target/release/stilt", ROOT / "target/bin/stilt",
        ]
        return next((p.resolve() for p in places if p.exists()), None)

    def available(self) -> str | None:
        return None if self.compiler else "no `stilt`: build it, or name one in STILT"

    def version(self) -> str:
        said = subprocess.run([self.compiler, "--version"], capture_output=True, text=True).stdout.strip()
        commit = subprocess.run(["git", "rev-parse", "--short", "HEAD"], cwd=ROOT, capture_output=True, text=True)
        return f"{said} ({commit.stdout.strip()})"

    def places(self) -> list[Path]:
        return [self.compiler]

    def file(self, task: Task) -> str:
        return "main.lt" if task.program else "solution.lt"

    def signature(self, task: Task) -> str:
        params = ", ".join(f"{n}: {written(t)}" for n, t in task.params)
        types = "\n".join(declaration(d) for d in task.types.values())
        row = " / raise<str>" if task.raises else ""
        head = f"pub fn {task.function}({params}) -> {written(task.returns)}{row}"
        return f"{types}{chr(10) if types else ''}{head} = ?\n"

    def test(self, task: Task, number: int, case: Case) -> str:
        args = ", ".join(value(v, t, task.types) for v, (_, t) in zip(case.args, task.params, strict=True))
        call = f"solution.{task.function}({args})"
        if task.raises:
            want = f"Err({string(case.raises)})" if case.raises is not None else \
                f"Ok({value(case.want, task.returns, task.types)})"
            body = f"Result.of(|| try {call}) == {want}"
        elif task.returns.name == "float":
            want = repr(float(case.want))
            body = f"({call} - {want}).abs() <= 1e-9 * ({want}).abs().max(1.0)"
        else:
            body = f"{call} == {value(case.want, task.returns, task.types)}"
        return f'test "case {number}" {{ assert {body} }}'

    def write_tests(self, box: Box, task: Task, cases: Sequence[Case]) -> None:
        tests = "\n\n".join(self.test(task, i, c) for i, c in enumerate(cases, 1))
        box.write("main.lt", f"use solution\n\n{tests}\n")

    def check_function(self, box: Box, task: Task, cases: Sequence[Case], hidden: bool) -> Verdict:
        self.write_tests(box, task, cases)
        verdict, data = self.verdict(box, ".")
        if hidden and verdict.compiled:
            ours = [t for t in data["tests"] if t["file"] == "main.lt"]
            done = len(ours) == len(cases) and all(t["passed"] for t in ours)
            return dataclasses.replace(verdict, done=done)
        return verdict

    def compile_program(self, box: Box, task: Task) -> tuple[Verdict, list[str]]:
        return self.verdict(box, "main.lt")[0], [str(self.compiler), "run", str(box.path / "main.lt")]

    def verdict(self, box: Box, program: str) -> tuple[Verdict, dict]:
        """The verdict of `stilt test --json`, without what an ablation turns off."""
        box.without_engine()
        ran = box.run([self.compiler, "test", "--json", program], seconds=CHECK_SECONDS)
        lines = [line for line in ran.out.splitlines() if line.startswith('{"done"')]
        if ran.stopped or not lines:
            return Verdict(done=False, compiled=True, text=tool_failed(ran)), {"tests": []}
        data = json.loads(lines[-1])
        if CONTEXT in self.off:
            for diagnostic in data["diagnostics"]:
                diagnostic.pop("alternatives", None)
        if PROPERTIES in self.off:
            data["tests"] = [t for t in data["tests"] if t["kind"] != "property"]
        compiled = not any(d["code"].startswith("E") for d in data["diagnostics"])
        data["done"] = compiled and all(t["passed"] for t in data["tests"])
        # The harness says itself, in every language, when a submission repeats a failing one.
        data.pop("repeat", None)
        return Verdict(done=data["done"], compiled=compiled, text=compact(data)), data

    def with_cases(self, verdict: Verdict, failures: list[str], count: int) -> Verdict:
        data = json.loads(verdict.text)
        data["done"] = not failures
        data["runs"] = {"passed": count - len(failures), "failed": [f.splitlines() for f in failures]}
        return Verdict(done=not failures, compiled=True, text=compact(data), failures=tuple(failures))

    def place(self, box: Box, task: Task, source: str) -> tuple[str, str]:
        """Writes a program that holds `source`, and gives its file and the path of the program."""
        file = self.file(task)
        box.write(file, source)
        box.without_engine()
        if task.program:
            return file, file
        self.write_tests(box, task, [case for case in task.cases if case.public])
        return file, "."

    def edited(self, box: Box, task: Task, source: str, edit: dict) -> tuple[str | None, str]:
        """The source after the path-and-hash edit `at` with the text `new`."""
        file, program = self.place(box, task, source)
        command = [self.compiler, "check", "--edit", edit["at"], edit["new"], program]
        ran = box.run(command, seconds=CHECK_SECONDS)
        if ran.stopped or ran.status not in (0, 1):
            return None, f"edit refused\n{tool_failed(ran)}"
        return box.read(file), ""

    def show(self, box: Box, task: Task, source: str, address: str) -> str:
        """What `stilt show ADDRESS --json` prints of the program."""
        _, program = self.place(box, task, source)
        command = [self.compiler, "show", "--json", address, program]
        ran = box.run(command, seconds=CHECK_SECONDS)
        if ran.status != 0:
            return tool_failed(ran)
        if CONTEXT not in self.off:
            return clipped(ran.out.strip())
        return clipped("\n".join(compact(_without(json.loads(line), "holes")) for line in ran.out.splitlines() if line))

    def tier(self, box: Box, task: Task, source: str) -> str:
        """The tier that the compiler infers for the solution (program.tiers)."""
        file, program = self.place(box, task, source)
        command = [self.compiler, "show", "--json", file.removesuffix(".lt"), program]
        ran = box.run(command, seconds=CHECK_SECONDS)
        return json.loads(ran.out.splitlines()[0])["tier"]


def _without(data: object, key: str) -> object:
    if isinstance(data, dict):
        return {k: _without(v, key) for k, v in data.items() if k != key}
    return [_without(v, key) for v in data] if isinstance(data, list) else data


def compact(data: object) -> str:
    return json.dumps(data, ensure_ascii=False, separators=(",", ":"))
