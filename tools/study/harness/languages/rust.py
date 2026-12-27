"""Rust: `rustc --test` on a crate of one file, without dependencies."""

import subprocess
import sys
from collections.abc import Sequence
from functools import cached_property
from pathlib import Path
from shutil import which

from ..box import Box
from ..spec import Declared, Type, variant
from ..tasks import ROOT, Case, Task
from .base import CHECK_SECONDS, NOT_WRITTEN, Language, Verdict, tool_failed

SCALARS = {"int": "i64", "float": "f64", "bool": "bool", "str": "String"}
EDITION = "2024"
ESCAPES = {"\\": "\\\\", '"': '\\"', "\n": "\\n", "\r": "\\r", "\t": "\\t", "\0": "\\0"}


def written(t: Type) -> str:
    args = [written(a) for a in t.args]
    if t.name == "tuple":
        return f"({', '.join(args)}{',' if len(args) == 1 else ''})"
    generic = {"list": "Vec", "option": "Option", "map": "HashMap"}.get(t.name)
    return f"{generic}<{', '.join(args)}>" if generic else SCALARS.get(t.name, t.name)


def parameter(t: Type) -> str:
    """The type of a parameter, which borrows what isn't cheap to copy."""
    if t.name == "str":
        return "&str"
    if t.name == "list":
        return f"&[{written(t.args[0])}]"
    return f"&{written(t)}" if t.name == "map" or t.name[0].isupper() else written(t)


def returned(task: Task) -> str:
    return f"Result<{written(task.returns)}, String>" if task.raises else written(task.returns)


def string(text: str) -> str:
    return '"' + "".join(ESCAPES.get(c, c) for c in text) + '"'


def boxed(t: Type, owner: str) -> bool:
    """Whether a field of type `t` needs a `Box` in the type `owner`, which it holds inline."""
    return t.name == owner or (t.name in ("option", "tuple") and any(boxed(a, owner) for a in t.args))


def value(v: object, t: Type, declared: dict[str, Declared]) -> str:
    if t.name == "str":
        return f"{string(v)}.to_string()"
    if t.name == "float":
        return repr(float(v))
    if t.name in SCALARS:
        return str(v).lower()
    if t.name == "option":
        return "None" if v is None else f"Some({value(v, t.args[0], declared)})"
    if t.name in declared:
        return _declared(v, declared[t.name], declared)
    if t.name == "tuple":
        items = [value(x, a, declared) for x, a in zip(v, t.args, strict=True)]
        return f"({', '.join(items)}{',' if len(items) == 1 else ''})"
    if t.name == "map":
        pairs = [f"({value(k, t.args[0], declared)}, {value(x, t.args[1], declared)})" for k, x in v]
        return f"HashMap::from([{', '.join(pairs)}])"
    return f"vec![{', '.join(value(x, t.args[0], declared) for x in v)}]"


def _declared(v: object, d: Declared, declared: dict[str, Declared]) -> str:
    path, fields, types = d.name, v, d.fields
    if d.variants:
        name, fields = variant(v)
        path, types = f"{d.name}::{name}", d.variants[name]
        if not types:
            return path
    parts = []
    for k, t in types.items():
        text = value(fields[k], t, declared)
        parts.append(f"{k}: Box::new({text})" if boxed(t, d.name) else f"{k}: {text}")
    return f"{path} {{ {', '.join(parts)} }}"


def argument(v: object, t: Type, declared: dict[str, Declared]) -> str:
    if t.name == "str":
        return string(v)
    text = value(v, t, declared)
    if t.name == "list":
        return f"&{text.removeprefix('vec!')}"
    return f"&{text}" if parameter(t).startswith("&") else text


def declaration(d: Declared, declared: dict[str, Declared]) -> str:
    reached, frontier = set(), {d.name}
    while frontier:
        reached |= frontier
        frontier = set().union(*(declared[n].mentions() for n in frontier)) - reached
    groups = [g for n in reached for g in (declared[n].fields, *declared[n].variants.values())]
    exact = not any("float" in str(t) or "map" in str(t) for g in groups for t in g.values())
    traits = "Debug, Clone, PartialEq" + (", Eq, Hash" if exact else "")

    def fields(types: dict[str, Type], pub: str) -> list[str]:
        return [f"{pub}{k}: {f'Box<{written(t)}>' if boxed(t, d.name) else written(t)}" for k, t in types.items()]

    if not d.variants:
        body = "".join(f"    {f},\n" for f in fields(d.fields, "pub "))
        return f"#[derive({traits})]\npub struct {d.name} {{\n{body}}}\n"
    body = "".join(
        f"    {name}{f' {{ {', '.join(fields(types, ''))} }}' if types else ''},\n"
        for name, types in d.variants.items()
    )
    return f"#[derive({traits})]\npub enum {d.name} {{\n{body}}}\n"


class Rust(Language):
    key = "rust"
    title = "Rust"

    @cached_property
    def rustc(self) -> str:
        """The compiler of the toolchain that the repository pins, or the one on PATH."""
        rustup = which("rustup") or str(Path.home() / ".cargo/bin/rustup")
        if Path(rustup).exists():
            found = subprocess.run([rustup, "which", "rustc"], cwd=ROOT, capture_output=True, text=True)
            if found.returncode == 0:
                return found.stdout.strip()
        return which("rustc") or ""

    @cached_property
    def linking(self) -> tuple[list[str], dict[str, str]]:
        """The linker and the SDK, found outside the box, where `xcrun` can't run."""
        if sys.platform != "darwin":
            return [], {}
        linker, sdk = (
            subprocess.run(["xcrun", *args], capture_output=True, text=True, check=True).stdout.strip()
            for args in (["-f", "clang"], ["--show-sdk-path"])
        )
        return ["-C", f"linker={linker}"], {"SDKROOT": sdk}

    def available(self) -> str | None:
        return None if self.rustc else "rustc isn't installed"

    def version(self) -> str:
        return subprocess.run([self.rustc, "--version"], capture_output=True, text=True).stdout.strip()

    def places(self) -> list[Path]:
        return [Path(self.rustc).resolve().parents[1]]

    def file(self, task: Task) -> str:
        return "main.rs" if task.program else "solution.rs"

    def signature(self, task: Task) -> str:
        params = ", ".join(f"{n}: {parameter(t)}" for n, t in task.params)
        types = "\n".join(declaration(d, task.types) for d in task.types.values())
        maps = any("map" in str(t) for t in [task.returns, *(t for _, t in task.params)])
        return (("use std::collections::HashMap;\n\n" if maps else "") + (f"{types}\n" if types else "")
                + f'pub fn {task.function}({params}) -> {returned(task)} {{\n    panic!("{NOT_WRITTEN}")\n}}\n')

    def test(self, task: Task, number: int, case: Case) -> str:
        args = ", ".join(argument(v, t, task.types) for v, (_, t) in zip(case.args, task.params, strict=True))
        call = f"{task.function}({args})"
        if case.raises is not None:
            body = f"assert_eq!({call}.map(|_| ()), Err({string(case.raises)}.to_string()));"
        else:
            want = value(case.want, task.returns, task.types)
            if task.returns.name == "float" and not task.raises:
                near = f"(got - {want}).abs() <= 1e-9 * {want}_f64.abs().max(1.0)"
                body = f'let got = {call};\n    assert!({near}, "{{got}}");'
            else:
                result = f"Ok({want})" if task.raises else want
                body = f"let want: {returned(task)} = {result};\n    assert_eq!({call}, want);"
        return f"#[test]\nfn study_case_{number}() {{\n    {body}\n}}"

    def check_function(self, box: Box, task: Task, cases: Sequence[Case], hidden: bool) -> Verdict:
        tests = "\n\n".join(self.test(task, i, c) for i, c in enumerate(cases, 1))
        box.write("tests.rs", "#![allow(dead_code, unused_imports)]\nmod solution;\nuse solution::*;\n"
                  f"use std::collections::HashMap;\n\n{tests}\n")
        if wrong := self.compiles(box, ["--test", "tests.rs", "-o", "tests"]):
            return wrong
        only = ["study_case_"] if hidden else []
        ran = box.run([box.path / "tests", "--test-threads=1", *only], seconds=CHECK_SECONDS)
        return Verdict(done=ran.status == 0 and not ran.stopped, compiled=True, text=tool_failed(ran))

    def compiles(self, box: Box, args: list[str]) -> Verdict | None:
        flags, env = self.linking
        command = [self.rustc, "--edition", EDITION, "--color=never", *flags, *args]
        ran = box.run(command, seconds=CHECK_SECONDS, env=env, forks=True)
        if ran.status == 0 and not ran.stopped:
            return None
        return Verdict(done=False, compiled=False, text=tool_failed(ran))

    def compile_program(self, box: Box, task: Task) -> tuple[Verdict, list[str]]:
        command = [str(box.path / "program")]
        if wrong := self.compiles(box, ["-O", "main.rs", "-o", "program"]):
            return wrong, command
        if wrong := self.compiles(box, ["--test", "main.rs", "-o", "tests"]):
            return wrong, command
        ran = box.run([box.path / "tests"], seconds=CHECK_SECONDS)
        ok = ran.status == 0 and not ran.stopped
        return Verdict(done=ok, compiled=True, text="" if ok else tool_failed(ran)), command
