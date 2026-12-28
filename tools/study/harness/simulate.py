"""Made-up results whose truth is known, to test the analysis and to size the study."""

import math
from collections.abc import Mapping
from dataclasses import dataclass, field

import numpy as np

from .conditions import FULL
from .stats import MET, at_least, at_most, success_difference
from .tokens import BASKET


@dataclass(frozen=True)
class Truth:
    """What the made-up runs are drawn from.

    `tokens` is each language's median for a solved run, and `solves` its success rate. The three
    spreads are standard deviations: between tasks, between languages on one task, and between the
    runs of one task in one language. Wu et al. found 73% to 97% of the variance between tasks.
    """

    tokens: Mapping[str, float] = field(default_factory=lambda: {"stilt": 800, "python": 800})
    solves: Mapping[str, float] = field(default_factory=lambda: {"stilt": 0.93, "python": 0.93})
    task_spread: float = 0.6
    language_spread: float = 0.2
    run_spread: float = 0.25
    # How much harder than others a hard task is, on the scale of the logit of the success rate.
    difficulty_spread: float = 1.5


def runs(truth: Truth, tasks: int, repeats: int, seed: int, study: str = "agent") -> list[dict]:
    """The rows of a study of `tasks` tasks, as the harness would write them."""
    rng = np.random.default_rng(seed)
    out = []
    for t in range(tasks):
        size, hard = rng.normal(0, truth.task_spread), rng.normal(0, truth.difficulty_spread)
        for language, median in truth.tokens.items():
            own = rng.normal(0, truth.language_spread)
            rate = _with_mean(truth.solves[language], hard, truth.difficulty_spread)
            for n in range(repeats):
                tokens = median * math.exp(size + own + rng.normal(0, truth.run_spread))
                out.append({
                    "study": study, "item": f"task-{t}", "language": language, "condition": FULL,
                    "model": "made-up", "run": n, "success": bool(rng.random() < rate),
                    "output_tokens": tokens, "attempts": 1 + int(rng.poisson(0.5)), "python_runs": 0,
                    "compile_loops": 0, "refused_edits": 0, "solution_tokens": dict.fromkeys(BASKET, tokens / 2),
                })
    return out


def _with_mean(rate: float, hard: float, spread: float) -> float:
    """The success rate of a task, whose mean over all tasks is close to `rate`.

    The mean of a logistic of a normal is near the logistic of its centre shrunk by the usual
    factor, so the centre is stretched by it.
    """
    if rate in (0.0, 1.0):
        return rate
    stretch = math.sqrt(1 + 3 * (spread / math.pi) ** 2)
    return 1 / (1 + math.exp(-(math.log(rate / (1 - rate)) * stretch - hard)))


def named(tokens: float, solves: float) -> Truth:
    """Python at 800 tokens and 93% solved, and Stilt at `tokens` times the first and `solves`."""
    return Truth({"stilt": 800 * tokens, "python": 800}, {"stilt": solves, "python": 0.93})


SCENARIOS = {
    "the same as Python": named(1.0, 0.93),
    "5% fewer tokens, 1 point fewer solved": named(0.95, 0.92),
    "10% fewer tokens, 2 points fewer solved": named(0.90, 0.91),
    "10% more tokens, 5 points fewer solved": named(1.10, 0.88),
}


def power(truth: Truth, tasks: int, repeats: int, rounds: int = 200) -> dict[str, float]:
    """How often a study of this size would find each goal met."""
    from .analysis import MARGIN, ratio, success

    met = {"tokens-per-task": 0, "agent-success-rate": 0}
    for seed in range(rounds):
        rows = runs(truth, tasks, repeats, seed)
        rates = success(rows, "language")
        solved = [r for r in rows if r["success"]]
        tokens = ratio(solved, "language", "stilt", "python", lambda r: r["output_tokens"])
        met["tokens-per-task"] += at_most(tokens, 1.0) == MET
        met["agent-success-rate"] += at_least(success_difference(rates["stilt"], rates["python"]), MARGIN) == MET
    return {goal: count / rounds for goal, count in met.items()}
