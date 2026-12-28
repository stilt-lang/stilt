"""The tokens and the price of a full run of each study, from assumptions that this file states.

No run has been made, so the sizes of the replies come from published work: 600 to 900 output tokens
for a typical task in Python (docs/design/goals.md), and 1,700 to 3,200 with reasoning counted, for
the models of Wu et al. that think at length. The sizes of the prompts are measured here.
"""

from collections.abc import Sequence
from dataclasses import dataclass

from . import errortax, macros
from .conditions import CONDITIONS, FULL
from .item import Item, of_task
from .languages import LANGUAGES
from .prompts import guide, system, task, tools
from .tasks import load_all
from .tokens import count

TASKS = 100
RUNS = 5
# Dollars for a million tokens: output, input, read from the cache, written to it. From Claude's
# price list of December 2026; check it before a run.
PRICES = {
    "claude-opus-5-6": (20.0, 4.0, 0.20, 5.0),
    "claude-sonnet-5-6": (10.0, 2.0, 0.10, 2.5),
    "claude-haiku-5-5": (0.5, 0.1, 0.01, 0.125),
}


@dataclass(frozen=True)
class Assumed:
    """A run of one kind of model: its turns, and the output tokens of each.

    `results` is the tokens of a tool's answer. `heavier` is how many more tokens the model's own
    tokenizer counts than o200k_base, which the prompts are measured on.
    """

    name: str
    turns: float
    output: int
    results: int = 400
    heavier: float = 1.3


SCENARIOS = (Assumed("terse", 2, 450), Assumed("typical", 3, 800), Assumed("long reasoning", 5, 1600))
# A model needs less text to repair a solution than to write one.
REPAIR = 0.6


@dataclass(frozen=True)
class Study:
    name: str
    runs: int
    prompt: float
    output: float = 1.0


@dataclass(frozen=True)
class Cost:
    output: int
    fresh: int
    read: int

    def dollars(self, model: str) -> float:
        out, _, read, write = PRICES[model]
        # Every new token of a turn is written to the cache, and the next turn reads it from there.
        return (self.output * out + self.fresh * write + self.read * read) / 1e6


def opening(item: Item) -> int:
    """The tokens an agent reads before it starts, the tools included."""
    on = CONDITIONS[item.condition]
    # A grammar goes to the decoder and not to the model, so it isn't counted.
    listed = "".join(f"{t.name} {t.description} {t.fields}" for t in tools(item, on))
    return count("\n".join([system(item), guide(item, on), task(item), listed]))


def average(items: Sequence[Item]) -> float:
    return sum(map(opening, items)) / len(items)


def studies() -> list[Study]:
    written = load_all()
    everywhere = [of_task(t, language) for t in written for language in LANGUAGES]
    ablated = [of_task(t, "stilt", c) for t in written for c in CONDITIONS if c != FULL]
    repairs, variants = errortax.items(), macros.items()
    return [
        Study("Agent study", TASKS * len(LANGUAGES) * RUNS, average(everywhere)),
        Study("Its three ablations, in Stilt", TASKS * (len(CONDITIONS) - 1) * RUNS, average(ablated)),
        Study("Error-tax study", len(repairs) * RUNS, average(repairs), REPAIR),
        Study("Macro study", len(variants) * RUNS, average(variants)),
    ]


def cost(study: Study, assumed: Assumed) -> Cost:
    """The tokens of all the runs. Each turn reads again, from the cache, what came before it."""
    output = assumed.output * study.output
    start = study.prompt * assumed.heavier
    fresh = start + (assumed.turns - 1) * (output + assumed.results)
    read = sum(start + k * (output + assumed.results) for k in range(int(assumed.turns) - 1))
    return Cost(round(study.runs * assumed.turns * output), round(study.runs * fresh), round(study.runs * read))


def table(models: Sequence[str] = tuple(PRICES)) -> str:
    lines = [f"| Study | Runs | Prompt | Run | Output | New input | Cached input | {' | '.join(models)} |",
             f"| --- | --- | --- | --- | --- | --- | --- | {' | '.join('---' for _ in models)} |"]
    listed = studies()
    for assumed in SCENARIOS:
        costs = [cost(s, assumed) for s in listed]
        whole = Cost(*(sum(getattr(c, k) for c in costs) for k in ("output", "fresh", "read")))
        rows = [(s.name, s.runs, f"{s.prompt:,.0f}", c) for s, c in zip(listed, costs, strict=True)]
        rows.append(("**All, for one model**", sum(s.runs for s in listed), "", whole))
        for name, runs, prompt, c in rows:
            prices = " | ".join(f"${c.dollars(m):,.0f}" for m in models)
            lines.append(f"| {name} | {runs:,} | {prompt} | {assumed.name} | {millions(c.output)} | "
                         f"{millions(c.fresh)} | {millions(c.read)} | {prices} |")
    return "\n".join(lines) + "\n"


def millions(tokens: int) -> str:
    return f"{tokens / 1e6:.2f}M"
