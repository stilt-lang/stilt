"""Judging the mutants of some programs, in a process of its own (`judge_all`)."""

import hashlib
import json
import subprocess
import sys
from collections import Counter
from dataclasses import dataclass, field
from pathlib import Path

from mutate import mutants

ROOT = Path(__file__).resolve().parents[3]

# What names a mutant: its program, its kind and its place.
Mutant = tuple[str, str, str]


@dataclass
class Found:
    """What became of the mutants of some programs."""

    # The programs that gave mutants, those that the model doesn't derive accepted itself, and those
    # whose export takes too long.
    judged: list[str] = field(default_factory=list)
    underived: int = 0
    slow: list[str] = field(default_factory=list)
    kinds: Counter[str] = field(default_factory=Counter)
    survivors: list[Mutant] = field(default_factory=list)
    unread: list[tuple[Mutant, str]] = field(default_factory=list)


def rank(*names: str) -> str:
    """What orders programs and places: a hash, so that the choice depends on nothing else."""
    return hashlib.sha256("\n".join(names).encode()).hexdigest()


class Judge:
    """A running `stilt-mutants`, which answers each program on a line with a line."""

    def __init__(self, path: str) -> None:
        self.process = subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)

    def verdict(self, program: object) -> tuple[str, str]:
        """`derived`, `refused` or `unread`, and why."""
        assert self.process.stdin and self.process.stdout
        print(json.dumps(program, separators=(",", ":")), file=self.process.stdin, flush=True)
        line = self.process.stdout.readline()
        if not line:
            sys.exit("ERROR the judge ended before its answer")
        word, _, why = line.rstrip("\n").partition("\t")
        return word, why


def exported(reference: str, program: str) -> dict | None:
    """The program as the calculus writes it, if it has no error and the calculus can write it."""
    command = [reference, "model", program]
    run = subprocess.run(command, cwd=ROOT, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=60)
    if run.returncode != 0:
        return None
    model = json.loads(run.stdout)
    return None if model.get("erroneous") else model


def judge_all(reference: str, judge_path: str, tests: list[str]) -> Found:
    """The mutants of some programs, judged."""
    found, judge = Found(), Judge(judge_path)
    for test in tests:
        try:
            model = exported(reference, test)
        except subprocess.TimeoutExpired:
            found.slow.append(test)
            continue
        if model is None:
            continue
        if judge.verdict(model)[0] != "derived":
            found.underived += 1
            continue
        found.judged.append(test)
        for kind, place, mutant in mutants(model, lambda kind, place: rank(test, kind, place)):
            word, why = judge.verdict(mutant)
            found.kinds[kind] += 1
            if word == "derived":
                found.survivors.append((test, kind, place))
            elif word != "refused":
                found.unread.append(((test, kind, place), why))
    return found
