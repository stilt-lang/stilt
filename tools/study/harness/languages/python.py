"""Python: `py_compile`, then `unittest`."""

import subprocess
import sys
from collections.abc import Sequence
from pathlib import Path

from ..box import Box
from ..spec import Declared, Type, variant
from ..tasks import Case, Task
from .base import CHECK_SECONDS, NOT_WRITTEN, Language, Verdict, tool_failed

SCALARS = {"int": "int", "float": "float", "bool": "bool", "str": "str"}
# The interpreter itself, not the virtual environment that uv runs the harness in.
INTERPRETER = Path(sys._base_executable).resolve()


def written(t: Type) -> str:
    args = [written(a) for a in t.args]
    if t.name == "option":
        return f"{args[0]} | None"
    if t.name in ("list", "tuple"):
        return f"{t.name}[{', '.join(args)}]"
    if t.name == "map":
        return f"dict[{args[0]}, {args[1]}]"
    return SCALARS.get(t.name, t.name)


def value(v: object, t: Type, declared: dict[str, Declared]) -> str:
    if t.name in SCALARS or v is None:
        return repr(float(v) if t.name == "float" else v)
    if t.name == "option":
        return value(v, t.args[0], declared)
    if t.name in declared:
        d = declared[t.name]
        name, fields, types = d.name, v, d.fields
        if d.variants:
            name, fields = variant(v)
            types = d.variants[name]
        return f"solution.{name}({', '.join(value(fields[k], x, declared) for k, x in types.items())})"
    if t.name == "map":
        pairs = [f"{value(k, t.args[0], declared)}: {value(x, t.args[1], declared)}" for k, x in v]
        return f"{{{', '.join(pairs)}}}"
    if t.name == "tuple":
        items = [value(x, a, declared) for x, a in zip(v, t.args, strict=True)]
        return f"({', '.join(items)}{',' if len(items) == 1 else ''})"
    return f"[{', '.join(value(x, t.args[0], declared) for x in v)}]"


def dataclass(name: str, fields: dict[str, Type]) -> str:
    body = "\n".join(f"    {k}: {written(t)}" for k, t in fields.items()) or "    pass"
    return f"@dataclass(frozen=True)\nclass {name}:\n{body}\n"


def declarations(task: Task) -> str:
    if not task.types:
        return ""
    parts = ["from __future__ import annotations\n", "from dataclasses import dataclass\n"]
    for d in task.types.values():
        if d.variants:
            parts += [f"\n{dataclass(name, fields)}" for name, fields in d.variants.items()]
            parts.append(f"\ntype {d.name} = {' | '.join(d.variants)}\n")
        else:
            parts.append(f"\n{dataclass(d.name, d.fields)}")
    return "\n".join(parts) + "\n\n"


class Python(Language):
    key = "python"
    title = "Python"

    def available(self) -> str | None:
        return None if sys.version_info >= (3, 12) else "Python 3.12 or later is needed"

    def version(self) -> str:
        return subprocess.run([INTERPRETER, "--version"], capture_output=True, text=True).stdout.strip()

    def places(self) -> list[Path]:
        return [Path(sys.base_prefix).resolve()]

    def file(self, task: Task) -> str:
        return "solution.py"

    def signature(self, task: Task) -> str:
        params = ", ".join(f"{n}: {written(t)}" for n, t in task.params)
        head = f"def {task.function}({params}) -> {written(task.returns)}:"
        note = '    """Raises ValueError, with the message as its text."""\n' if task.raises else ""
        body = f'{note}    raise NotImplementedError("{NOT_WRITTEN}")\n'
        return f"{declarations(task)}{head}\n{body}"

    def test(self, task: Task, number: int, case: Case) -> str:
        args = ", ".join(value(v, t, task.types) for v, (_, t) in zip(case.args, task.params, strict=True))
        call = f"solution.{task.function}({args})"
        lines = [f"    def test_case_{number}(self):"]
        if case.raises is not None:
            lines += ["        with self.assertRaises(ValueError) as raised:", f"            {call}",
                      f"        self.assertEqual(str(raised.exception), {case.raises!r})"]
        elif task.returns.name == "float":
            lines.append(f"        self.assertTrue(math.isclose({call}, {float(case.want)!r}, "
                         "rel_tol=1e-9, abs_tol=1e-9))")
        else:
            lines.append(f"        self.assertEqual({call}, {value(case.want, task.returns, task.types)})")
        return "\n".join(lines)

    def check_function(self, box: Box, task: Task, cases: Sequence[Case], hidden: bool) -> Verdict:
        if wrong := self.compiles(box):
            return wrong
        tests = "\n\n".join(self.test(task, i, c) for i, c in enumerate(cases, 1))
        box.write("test_solution.py", "import math\nimport unittest\n\nimport solution\n\n\n"
                  f"class Cases(unittest.TestCase):\n    maxDiff = None\n\n{tests}\n")
        modules = ["test_solution"] if hidden else ["test_solution", "solution"]
        ran = box.run([INTERPRETER, "-m", "unittest", *modules], seconds=CHECK_SECONDS)
        done = ran.status == 0 and not ran.stopped
        return Verdict(done=done, compiled=True, text=tool_failed(ran))

    def compiles(self, box: Box) -> Verdict | None:
        ran = box.run([INTERPRETER, "-m", "py_compile", "solution.py"], seconds=CHECK_SECONDS)
        if ran.status == 0 and not ran.stopped:
            return None
        return Verdict(done=False, compiled=False, text=tool_failed(ran))

    def compile_program(self, box: Box, task: Task) -> tuple[Verdict, list[str]]:
        command = [str(INTERPRETER), str(box.path / "solution.py")]
        return self.compiles(box) or Verdict(done=True, compiled=True, text=""), command
