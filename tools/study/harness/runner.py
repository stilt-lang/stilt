"""Runs a study: every item, several times, with each result kept as soon as it is known."""

import json
import random
import sys
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field
from pathlib import Path
from threading import Lock

from .agent import Limits, Record, line, run
from .item import Item
from .models import Model

# Runs that fail in a row, for a reason of the provider or the network, before the study stops.
MOST_ERRORS = 3


class Unpaid(RuntimeError):
    """A run would cost money, and nothing said that it may."""


@dataclass
class Store:
    """The results of a study, in a folder: `runs.jsonl`, and a transcript for each run."""

    folder: Path
    lock: Lock = field(default_factory=Lock)

    @property
    def path(self) -> Path:
        return self.folder / "runs.jsonl"

    def known(self) -> set[tuple[str, str, int]]:
        return {identity(row) for row in read(self.path)}

    def add(self, record: Record, transcript: list[dict]) -> None:
        name = "-".join([record.study, record.item, record.language, record.condition,
                         record.model.replace("/", "_"), str(record.run)])
        folder = self.folder / "transcripts"
        with self.lock:
            folder.mkdir(parents=True, exist_ok=True)
            (folder / f"{name}.json").write_text(json.dumps(transcript, ensure_ascii=False, indent=1))
            with self.path.open("a") as out:
                out.write(line(record) + "\n")


def read(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return [json.loads(row) for row in path.read_text().splitlines() if row]


def identity(row: dict) -> tuple[str, str, int]:
    return f"{row['study']}/{row['item']}/{row['language']}/{row['condition']}", row["model"], row["run"]


def study(
    models: Sequence[Model], items: Iterable[Item], store: Store, *, runs: int = 5, jobs: int = 1,
    budget: int | None = None, limits: Limits = Limits(), seed: int = 0,
    say: Callable[[str], None] = lambda text: print(text, file=sys.stderr),
) -> list[str]:
    """Runs what `store` doesn't hold yet, and gives the runs that failed for an outside reason.

    `budget` is the most output tokens this call may use. A paid model needs one. The order is
    shuffled, so that a change of the provider during the study touches every language alike.
    """
    if budget is None and any(m.paid for m in models):
        raise Unpaid("these runs cost money: give the most output tokens they may use")
    known = store.known()
    cells = [(m, item, n) for m in models for item in items for n in range(runs)
             if (item.key, m.name, n) not in known]
    random.Random(seed).shuffle(cells)
    state = Progress(len(cells), budget)

    def one(cell: tuple[Model, Item, int]) -> None:
        model, item, number = cell
        if state.over():
            return
        try:
            record, transcript = run(model, item, number, limits)
        except Exception as error:  # The provider's or the network's: the run is left for later.
            state.failed(f"{item.key} #{number} ({model.name}): {type(error).__name__}: {error}")
            return
        store.add(record, transcript)
        say(state.passed(record))

    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(one, cells))
    if state.done < state.total:
        say(f"{state.total - state.done} of {state.total} runs are left: {state.why()}")
    return state.errors


@dataclass
class Progress:
    total: int
    budget: int | None
    done: int = 0
    spent: int = 0
    in_a_row: int = 0
    errors: list[str] = field(default_factory=list)
    lock: Lock = field(default_factory=Lock)

    def over(self) -> bool:
        with self.lock:
            return self.in_a_row >= MOST_ERRORS or (self.budget is not None and self.spent >= self.budget)

    def failed(self, why: str) -> None:
        with self.lock:
            self.errors.append(why)
            self.in_a_row += 1

    def passed(self, record: Record) -> str:
        with self.lock:
            self.done += 1
            self.in_a_row = 0
            self.spent += record.output_tokens
            how = "solved" if record.success else record.stop
            return (f"{self.done}/{self.total} {record.item} {record.language} {record.condition} "
                    f"#{record.run}: {how}, {record.attempts} attempts, {record.output_tokens} tokens")

    def why(self) -> str:
        if self.in_a_row >= MOST_ERRORS:
            return f"{self.in_a_row} failed in a row, the last with: {self.errors[-1]}"
        if self.budget is not None and self.spent >= self.budget:
            return f"the budget of {self.budget} output tokens is used"
        return f"{len(self.errors)} failed"
