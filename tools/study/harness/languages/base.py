"""What every language gives the harness: how it writes a task, and how it checks a solution."""

import json
from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field
from pathlib import Path

from ..box import Box, Ran
from ..tasks import Case, Task

# What a check may use: seconds of a compiler or a test run, and seconds of one run of a program.
CHECK_SECONDS = 60
CASE_SECONDS = 10
# The most characters of a tool's output that an agent reads, in every language.
MOST_TEXT = 12_000
NOT_WRITTEN = "not written yet"


@dataclass(frozen=True)
class Verdict:
    """What checking a solution says. `text` is what the agent reads."""

    done: bool
    compiled: bool
    text: str
    failures: tuple[str, ...] = field(default=())

    @property
    def compile_loop(self) -> bool:
        """Whether this attempt ended at the compiler, before any test ran."""
        return not self.compiled


def quoted(text: str) -> str:
    return json.dumps(text, ensure_ascii=False)


def clipped(text: str) -> str:
    """`text`, without its middle when it is longer than an agent should read."""
    if len(text) <= MOST_TEXT:
        return text
    half = MOST_TEXT // 2
    return f"{text[:half]}\n… {len(text) - 2 * half} characters left out …\n{text[-half:]}"


class Language(ABC):
    key: str
    title: str
    # The name of the tool an agent calls to learn more, or None where the language has none.
    shows: bool = False

    @abstractmethod
    def available(self) -> str | None:
        """Why this machine can't check the language, or None when it can."""

    @abstractmethod
    def version(self) -> str: ...

    @abstractmethod
    def places(self) -> list[Path]:
        """What the toolchain holds outside the system, which a box lets programs read and start."""

    @abstractmethod
    def file(self, task: Task) -> str:
        """The name of the file an agent writes."""

    @abstractmethod
    def signature(self, task: Task) -> str:
        """The types and the function that the task asks for, with a body that isn't written."""

    @abstractmethod
    def check_function(self, box: Box, task: Task, cases: Sequence[Case], hidden: bool) -> Verdict:
        """Checks the file in `box` and calls the function on `cases`.

        With `hidden`, only `cases` count, and not the tests the agent wrote.
        """

    @abstractmethod
    def compile_program(self, box: Box, task: Task) -> tuple[Verdict, list[str]]:
        """Checks the program in `box`, and gives the command that runs it."""

    def start(self, task: Task) -> str:
        """The text of the file as the agent finds it."""
        given = task.start(self.key)
        if given is not None:
            return given
        return "" if task.program else self.signature(task)

    def edited(self, box: Box, task: Task, source: str, edit: dict) -> tuple[str | None, str]:
        """The source after `edit`, or None and why the edit is refused.

        The edit replaces the one place where the text `old` stands by `new`.
        """
        places = source.count(edit["old"]) if edit["old"] else 0
        if places != 1:
            return None, f"edit refused: the text to replace stands in {places} places, not in one"
        return source.replace(edit["old"], edit["new"]), ""

    def check(
        self, box: Box, task: Task, source: str, cases: Sequence[Case], hidden: bool = False
    ) -> Verdict:
        """Checks `source` as the solution of `task`, on `cases`."""
        box.write(self.file(task), source)
        if not task.program:
            return self.check_function(box, task, cases, hidden)
        verdict, command = self.compile_program(box, task)
        if not verdict.compiled or not (hidden or verdict.done):
            return verdict
        failures = []
        for number, case in enumerate(cases, 1):
            why = run_case(box, command, case, number)
            if why:
                failures.append(why)
        return self.with_cases(verdict, failures, len(cases))

    def with_cases(self, verdict: Verdict, failures: list[str], count: int) -> Verdict:
        """`verdict`, with the runs of a program added to it."""
        lines = [verdict.text.strip(), *failures, f"{count - len(failures)} of {count} runs passed"]
        return Verdict(
            done=not failures, compiled=True, failures=tuple(failures),
            text=clipped("\n".join(line for line in lines if line)),
        )


def run_case(box: Box, command: list[str], case: Case, number: int) -> str | None:
    """Runs the program on `case`, in a folder of its own, and says how it differs."""
    folder = box.fresh(f"run-{number}")
    for name, text in case.files.items():
        box.write(f"{folder}/{name}", text)
    ran = box.run([*command, *case.args], stdin=case.stdin, seconds=CASE_SECONDS, folder=folder)
    wrong = []
    if ran.stopped:
        wrong.append(ran.stopped)
    else:
        if ran.status != case.status:
            wrong.append(f"exit status: expected {case.status}, got {ran.status}")
        if ran.out != case.stdout:
            wrong.append(f"stdout: expected {quoted(case.stdout)}, got {quoted(ran.out)}")
        if case.stderr is not None and ran.err != case.stderr:
            wrong.append(f"stderr: expected {quoted(case.stderr)}, got {quoted(ran.err)}")
        elif wrong and ran.err:
            wrong.append(f"stderr: {quoted(clipped(ran.err))}")
        for name, want in case.leaves.items():
            path = box.inside(f"{folder}/{name}")
            left = quoted(path.read_text(errors="replace")) if path.is_file() else "no such file"
            if left != quoted(want):
                wrong.append(f"file {name} at the end: expected {quoted(want)}, got {left}")
    if not wrong:
        return None
    given = [f"arguments: {json.dumps(case.args, ensure_ascii=False)}"] if case.args else []
    given += [f"stdin: {quoted(case.stdin)}"] if case.stdin else []
    given += [f"file {name}: {quoted(text)}" for name, text in case.files.items()]
    return "\n".join([f"run {number} failed", *(f"  {line}" for line in given + wrong)])


def tool_failed(ran: Ran) -> str:
    """The output of a tool that found something wrong, as an agent reads it."""
    return clipped("\n".join(part for part in (ran.out, ran.err, ran.stopped or "") if part).strip())
