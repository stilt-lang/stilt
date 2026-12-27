"""TypeScript: `tsc --noEmit` in strict mode, then `node --test`, as an `npm test` runs them."""

import json
import subprocess
from collections.abc import Sequence
from functools import cached_property
from pathlib import Path
from shutil import which

from ..box import Box
from ..spec import Declared, Type, variant
from ..tasks import HERE, Case, Task
from .base import CHECK_SECONDS, NOT_WRITTEN, Language, Verdict, tool_failed

SCALARS = {"int": "number", "float": "number", "bool": "boolean", "str": "string"}
MODULES = HERE / "typescript" / "node_modules"
NODE_FLAGS = ["--experimental-strip-types", "--no-warnings"]


def camel(name: str) -> str:
    head, *rest = name.split("_")
    return head + "".join(part.capitalize() for part in rest)


def written(t: Type) -> str:
    args = [written(a) for a in t.args]
    if t.name == "list":
        return f"({args[0]})[]" if " " in args[0] and args[0][0] != "[" else f"{args[0]}[]"
    if t.name == "tuple":
        return f"[{', '.join(args)}]"
    if t.name == "option":
        return f"{args[0]} | null"
    return f"Map<{', '.join(args)}>" if t.name == "map" else SCALARS.get(t.name, t.name)


def value(v: object, t: Type, declared: dict[str, Declared]) -> str:
    if v is None or t.name in SCALARS:
        return json.dumps(v, ensure_ascii=False)
    if t.name == "option":
        return value(v, t.args[0], declared)
    if t.name in declared:
        d = declared[t.name]
        fields, types, tag = v, d.fields, []
        if d.variants:
            name, fields = variant(v)
            types, tag = d.variants[name], [f"kind: {json.dumps(name)}"]
        return f"{{ {', '.join(tag + [f'{camel(k)}: {value(fields[k], x, declared)}' for k, x in types.items()])} }}"
    if t.name == "map":
        pairs = [f"[{value(k, t.args[0], declared)}, {value(x, t.args[1], declared)}]" for k, x in v]
        return f"new Map([{', '.join(pairs)}])"
    if t.name == "tuple":
        return f"[{', '.join(value(x, a, declared) for x, a in zip(v, t.args, strict=True))}]"
    return f"[{', '.join(value(x, t.args[0], declared) for x in v)}]"


def declaration(d: Declared) -> str:
    def body(types: dict[str, Type], tag: list[str]) -> str:
        return f"{{ {'; '.join(tag + [f'{camel(k)}: {written(t)}' for k, t in types.items()])} }}"

    if not d.variants:
        return f"export type {d.name} = {body(d.fields, [])};\n"
    cases = [body(types, [f"kind: {json.dumps(name)}"]) for name, types in d.variants.items()]
    return f"export type {d.name} =\n" + "\n".join(f"  | {c}" for c in cases) + ";\n"


class TypeScript(Language):
    key = "typescript"
    title = "TypeScript"

    @cached_property
    def node(self) -> str:
        return str(Path(which("node") or "").resolve()) if which("node") else ""

    def available(self) -> str | None:
        if not self.node:
            return "node isn't installed"
        if not (MODULES / "typescript").exists():
            return f"run `npm ci --ignore-scripts` in {MODULES.parent}"
        major, minor = map(int, self._node_version().split(".")[:2])
        return None if (major, minor) >= (22, 6) else "node 22.6 or later is needed"

    def _node_version(self) -> str:
        return subprocess.run([self.node, "--version"], capture_output=True, text=True).stdout.strip()[1:]

    def version(self) -> str:
        package = json.loads((MODULES / "typescript" / "package.json").read_text())
        return f"tsc {package['version']}, node {self._node_version()}"

    def places(self) -> list[Path]:
        return [Path(self.node), MODULES]

    def file(self, task: Task) -> str:
        return "main.ts" if task.program else "solution.ts"

    def signature(self, task: Task) -> str:
        params = ", ".join(f"{camel(n)}: {written(t)}" for n, t in task.params)
        types = "\n".join(declaration(d) for d in task.types.values())
        note = "/** Throws an Error with the message as its text. */\n" if task.raises else ""
        head = f"export function {camel(task.function)}({params}): {written(task.returns)}"
        types += "\n" if types else ""
        return f'{types}{note}{head} {{\n  throw new Error("{NOT_WRITTEN}");\n}}\n'

    def test(self, task: Task, number: int, case: Case) -> str:
        args = ", ".join(value(v, t, task.types) for v, (_, t) in zip(case.args, task.params, strict=True))
        call = f"solution.{camel(task.function)}({args})"
        if case.raises is not None:
            message = json.dumps(case.raises, ensure_ascii=False)
            body = f"assert.throws(() => {call}, {{ message: {message} }});"
        elif task.returns.name == "float":
            want = json.dumps(case.want)
            near = f"Math.abs(got - {want}) <= 1e-9 * Math.max(1, Math.abs({want}))"
            body = f"const got = {call};\n  assert.ok({near}, String(got));"
        else:
            body = f"assert.deepStrictEqual({call}, {value(case.want, task.returns, task.types)});"
        return f'test("case {number}", () => {{\n  {body}\n}});'

    def check_function(self, box: Box, task: Task, cases: Sequence[Case], hidden: bool) -> Verdict:
        tests = "\n\n".join(self.test(task, i, c) for i, c in enumerate(cases, 1))
        box.write("solution.test.ts", 'import assert from "node:assert/strict";\n'
                  'import { test } from "node:test";\n\n'
                  f'import * as solution from "./solution.ts";\n\n{tests}\n')
        if wrong := self.compiles(box):
            return wrong
        only = ["--test-name-pattern=^case \\d+$"] if hidden else []
        command = [self.node, *NODE_FLAGS, "--test-reporter=spec", *only, "solution.test.ts"]
        ran = box.run(command, seconds=CHECK_SECONDS)
        return Verdict(done=ran.status == 0 and not ran.stopped, compiled=True, text=tool_failed(ran))

    def compiles(self, box: Box) -> Verdict | None:
        config = {
            "compilerOptions": {
                "strict": True, "noEmit": True, "target": "es2024", "module": "nodenext",
                "allowImportingTsExtensions": True, "erasableSyntaxOnly": True,
                "typeRoots": [str(MODULES / "@types")], "types": ["node"],
            },
            "include": ["*.ts"],
        }
        box.write("tsconfig.json", json.dumps(config))
        box.write("package.json", '{"type": "module"}')
        command = [self.node, MODULES / "typescript/bin/tsc", "--pretty", "false"]
        ran = box.run(command, seconds=CHECK_SECONDS)
        if ran.status == 0 and not ran.stopped:
            return None
        return Verdict(done=False, compiled=False, text=tool_failed(ran))

    def compile_program(self, box: Box, task: Task) -> tuple[Verdict, list[str]]:
        command = [self.node, *NODE_FLAGS, str(box.path / "main.ts")]
        return self.compiles(box) or Verdict(done=True, compiled=True, text=""), command
