"""One run: an agent works on an item until its solution passes, or a limit stops it."""

import hashlib
import json
import time
from collections.abc import Sequence
from dataclasses import asdict, dataclass, field, replace

from .box import Box
from .conditions import FEATURES, features
from .item import Item
from .languages import LANGUAGES, Stilt, Verdict
from .languages.base import CHECK_SECONDS, clipped, tool_failed
from .languages.python import INTERPRETER
from .models import END, TOOLS, Call, Model, Result, Usage
from .prompts import guide, system, task, tools
from .tokens import BASKET, count

SCRATCH = "scratch"
REPEATED = "This submission repeats one that already failed."
UNFINISHED = "The tests don't all pass yet. Go on, or answer once more without a tool to give up."


@dataclass(frozen=True)
class Limits:
    turns: int = 40
    output_tokens: int = 60_000
    seconds: int = 1200


@dataclass
class Record:
    """What a run leaves for the analysis."""

    study: str
    item: str
    language: str
    condition: str
    model: str
    run: int
    features: list[str]
    success: bool = False
    # Whether every test the agent saw passed. A run can pass them and fail the hidden ones.
    done: bool = False
    stop: str = ""
    output_tokens: int = 0
    input_tokens: int = 0
    cache_read_tokens: int = 0
    cache_write_tokens: int = 0
    guide_tokens: int = 0
    prompt_tokens: int = 0
    turns: int = 0
    attempts: int = 0
    compile_loops: int = 0
    refused_edits: int = 0
    repeats: int = 0
    python_runs: int = 0
    shows: int = 0
    seconds: float = 0.0
    toolchain: str = ""
    solution_tokens: dict[str, int] = field(default_factory=dict)
    solution: str = ""


class Work:
    """The file of a run, and what the tools do to it."""

    def __init__(self, item: Item, box: Box, on: frozenset[str], record: Record):
        self.item, self.box, self.record = item, box, record
        self.language = Stilt(frozenset(FEATURES) - on) if item.language == "stilt" else LANGUAGES[item.language]
        self.public = [case for case in item.task.cases if case.public]
        self.source = item.start
        self.failed: set[str] = set()
        self.done = False

    def answers(self, calls: Sequence[Call]) -> list[Result]:
        """The results of the calls, up to the one that finishes the task."""
        results = []
        for call in calls:
            results.append(self.answer(call))
            if self.done:
                break
        return results

    def answer(self, call: Call) -> Result:
        """Runs a tool. A call that names none, or gives it a wrong input, is an error."""
        wanted = {t.name: t for t in tools(self.item, frozenset())}.get(call.name)
        if not wanted:
            return Result(call, f"there is no tool `{call.name}`", error=True)
        if set(call.input) != set(wanted.fields) or not all(isinstance(v, str) for v in call.input.values()):
            return Result(call, f"`{call.name}` takes the texts {', '.join(wanted.fields)}", error=True)
        return getattr(self, call.name)(call)

    def write_solution(self, call: Call) -> Result:
        return self.submit(call, call.input["text"])

    def edit_solution(self, call: Call) -> Result:
        source, why = self.language.edited(self.box, self.item.task, self.source, call.input)
        if source is None:
            self.record.refused_edits += 1
            return Result(call, why, error=True)
        return self.submit(call, source)

    def submit(self, call: Call, source: str) -> Result:
        self.source = source
        verdict = self.language.check(self.box, self.item.task, source, self.public)
        self.record.attempts += 1
        self.record.compile_loops += verdict.compile_loop
        if verdict.done and self.item.accept and (why := self.item.accept(source)):
            verdict = Verdict(done=False, compiled=True, text=f"The tests pass, but {why}.")
        self.done = verdict.done
        text = verdict.text
        digest = hashlib.sha256(source.encode()).hexdigest()
        if not verdict.done:
            if digest in self.failed:
                self.record.repeats += 1
                text = f"{REPEATED}\n{text}"
            self.failed.add(digest)
        return Result(call, clipped(text) or "Everything passes.")

    def show(self, call: Call) -> Result:
        self.record.shows += 1
        return Result(call, self.language.show(self.box, self.item.task, self.source, call.input["address"]))

    def run_python(self, call: Call) -> Result:
        self.record.python_runs += 1
        folder = self.box.fresh(SCRATCH)
        script = self.box.write(f"{folder}/script.py", call.input["code"])
        ran = self.box.run([INTERPRETER, script], seconds=CHECK_SECONDS, folder=folder)
        return Result(call, tool_failed(ran) or f"no output, exit status {ran.status}")


def judged(item: Item, source: str) -> bool:
    """Whether the solution passes every test, hidden ones included, in a box of its own."""
    with Box() as box:
        return LANGUAGES[item.language].check(box, item.task, source, item.task.cases, hidden=True).done


def run(model: Model, item: Item, number: int = 0, limits: Limits = Limits()) -> tuple[Record, list[dict]]:
    """Runs an agent on `item`, and gives its record and its transcript."""
    on = features(item.condition, item.language, model.constrains)
    pages, prompt = guide(item, on), task(item)
    record = Record(
        item.study, item.name, item.language, item.condition, model.name, number, sorted(on),
        guide_tokens=count(pages), prompt_tokens=count(prompt),
        toolchain=LANGUAGES[item.language].version(),
    )
    started, transcript, used = time.monotonic(), [], Usage()
    with Box() as box:
        work = Work(item, box, on, record)
        session = model.start(f"{system(item)}\n{pages}", prompt, tools(item, on))
        results, note, asked = [], "", False
        while not record.stop:
            reply = session.send(results, note)
            used += reply.usage
            record.turns += 1
            results, note = [], ""
            if reply.stop == TOOLS:
                results = work.answers(reply.calls)
            elif reply.stop == END and not asked:
                asked, note = True, UNFINISHED
            else:
                record.stop = "gave up" if reply.stop == END else reply.stop
            transcript.append({"text": reply.text, "calls": [asdict(c) for c in reply.calls],
                               "results": [r.text for r in results], "usage": asdict(reply.usage)})
            record.stop = record.stop or stopped(work, record, used, time.monotonic() - started, limits)
    return finished(record, work, used, time.monotonic() - started), transcript


def stopped(work: Work, record: Record, used: Usage, seconds: float, limits: Limits) -> str:
    """Why the run ends now, or an empty text when it goes on."""
    if work.done:
        return "done"
    if record.turns >= limits.turns:
        return "too many turns"
    if used.output >= limits.output_tokens:
        return "too many tokens"
    return "too long" if seconds > limits.seconds else ""


def finished(record: Record, work: Work, used: Usage, seconds: float) -> Record:
    return replace(
        record, done=work.done, success=work.done and judged(work.item, work.source),
        output_tokens=used.output, input_tokens=used.input, cache_read_tokens=used.cache_read,
        cache_write_tokens=used.cache_write, seconds=round(seconds, 1), solution=work.source,
        solution_tokens={name: count(work.source, name) for name in BASKET},
    )


def line(record: Record) -> str:
    return json.dumps(asdict(record), ensure_ascii=False)
