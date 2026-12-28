"""What the results say about the goals of docs/design/goals.md."""

import math
from collections import defaultdict
from collections.abc import Callable, Iterable, Sequence
from dataclasses import dataclass

from .conditions import FULL
from .stats import Estimate, at_least, at_most, bootstrap, fit, mean_with_bounds, success_difference
from .tokens import BASKET

# How far below Python's the success rate may lie (goal agent-success-rate), and below the rate
# without compile-time code, for which the goal states no margin.
MARGIN = -0.05

Row = dict
Rows = Sequence[Row]


@dataclass(frozen=True)
class Finding:
    """One line of the report: a quantity, its estimate, and what it says of a goal if it has one."""

    model: str
    what: str
    found: Estimate
    goal: str = ""
    limit: float | None = None
    verdict: str = ""


def by(rows: Iterable[Row], *keys: str) -> dict[tuple, list[Row]]:
    out: dict[tuple, list[Row]] = defaultdict(list)
    for row in rows:
        out[tuple(row[k] for k in keys)].append(row)
    return out


def mean(values: Iterable[float]) -> float:
    listed = list(values)
    return sum(listed) / len(listed)


def success(rows: Rows, group: str) -> dict[str, dict[str, float]]:
    """The success rate by group, then by item."""
    out: dict[str, dict[str, float]] = defaultdict(dict)
    for (name, item), cell in by(rows, group, "item").items():
        out[name][item] = mean(r["success"] for r in cell)
    return out


def ratio(rows: Rows, group: str, ours: str, theirs: str, value: Callable[[Row], float]) -> Estimate:
    """The ratio of a positive quantity between two groups, with a random effect for each item."""
    cells = {(item, name): mean(math.log(value(r)) for r in cell)
             for (item, name), cell in by(rows, "item", group).items()}
    return fit(cells).difference(ours, theirs).exp()


def spent_per_solved(rows: Rows, group: str, ours: str, theirs: str) -> Estimate:
    """The ratio of all output tokens to solved runs, where a failed run costs without solving."""
    cells = by(rows, group, "item")
    items = sorted({i for g, i in cells if g == ours} & {i for g, i in cells if g == theirs})
    totals = {key: (sum(r["output_tokens"] for r in cell), sum(r["success"] for r in cell))
              for key, cell in cells.items()}

    def of(chosen: Sequence[str]) -> float:
        cost = {}
        for name in (ours, theirs):
            tokens, solved = (sum(totals[name, i][k] for i in chosen) for k in (0, 1))
            cost[name] = tokens / solved if solved else math.inf
        return cost[ours] / cost[theirs] if math.isfinite(cost[theirs]) else math.nan

    low, high = bootstrap(items, of)
    return Estimate(of(items), low, high, len(items))


def difference(rows: Rows, group: str, ours: str, theirs: str, value: Callable[[Row], float]) -> Estimate:
    """The mean difference of a quantity between two groups, over the items that both have."""
    cells = {key: mean(map(value, cell)) for key, cell in by(rows, group, "item").items()}
    items = sorted({i for g, i in cells if g == ours} & {i for g, i in cells if g == theirs})
    return mean_with_bounds([cells[ours, i] - cells[theirs, i] for i in items])


def agent_study(rows: Rows, model: str) -> list[Finding]:
    full = [r for r in rows if r["condition"] == FULL]
    solved = [r for r in full if r["success"]]
    rates = success(full, "language")
    out = []
    for other in ("python", "rust", "typescript"):
        if other not in rates or "stilt" not in rates:
            continue
        gap = success_difference(rates["stilt"], rates[other])
        tokens = ratio(solved, "language", "stilt", other, lambda r: r["output_tokens"])
        spent = spent_per_solved(full, "language", "stilt", other)
        judged = other == "python"
        out += [
            Finding(model, f"success rate, Stilt - {other}", gap, *(
                ("agent-success-rate", MARGIN, at_least(gap, MARGIN)) if judged else ())),
            Finding(model, f"output tokens of a solved run, Stilt / {other}", tokens, *(
                ("tokens-per-task", 1.0, at_most(tokens, 1.0)) if judged else ())),
            Finding(model, f"output tokens spent for each solved run, Stilt / {other}", spent),
        ]
        out += solutions(solved, model, other)
    for language in sorted(rates):
        runs = [r for r in full if r["language"] == language]
        scratch = mean_with_bounds([mean(r["python_runs"] > 0 for r in cell) for cell in by(runs, "item").values()])
        out.append(Finding(model, f"runs that use Python as a scratchpad, {language}", scratch))
    return out + ablations(rows, model)


def solutions(solved: Rows, model: str, other: str) -> list[Finding]:
    """The size of the solutions alone on each tokenizer of the basket, without reasoning or repairs."""
    return [
        Finding(model, f"tokens of the solution on {name}, Stilt / {other}",
                ratio(solved, "language", "stilt", other, lambda r, name=name: r["solution_tokens"][name]))
        for name in BASKET
    ]


def ablations(rows: Rows, model: str) -> list[Finding]:
    """What each feature turned off changes: tokens, compile loops and refused edits, in Stilt."""
    ours = [r for r in rows if r["language"] == "stilt"]
    out = []
    for condition in sorted({r["condition"] for r in ours} - {FULL}):
        pair = [r for r in ours if r["condition"] in (condition, FULL)]
        solved = [r for r in pair if r["success"]]
        rates = success(pair, "condition")
        out += [
            Finding(model, f"{condition}: success rate, {condition} - full",
                    success_difference(rates[condition], rates[FULL])),
            Finding(model, f"{condition}: output tokens of a solved run, {condition} / full",
                    ratio(solved, "condition", condition, FULL, lambda r: r["output_tokens"])),
        ]
        out += [Finding(model, f"{condition}: {what}, {condition} - full",
                        difference(pair, "condition", condition, FULL, lambda r, key=key: r[key]))
                for what, key in (("compile loops", "compile_loops"), ("refused edits", "refused_edits"))]
    return out


def error_tax(rows: Rows, model: str) -> list[Finding]:
    solved = [r for r in rows if r["success"]]
    rates = success(rows, "language")
    attempts = difference(solved, "language", "stilt", "rust", lambda r: r["attempts"])
    return [
        Finding(model, "attempts to repair a mistake, Stilt - Rust", attempts, "quick-fixes", 0.0,
                at_most(attempts, 0.0)),
        Finding(model, "output tokens to repair a mistake, Stilt / Rust",
                ratio(solved, "language", "stilt", "rust", lambda r: r["output_tokens"])),
        Finding(model, "mistakes repaired, Stilt - Rust", success_difference(rates["stilt"], rates["rust"])),
    ]


def macro_study(rows: Rows, model: str) -> list[Finding]:
    from .macros import WITH, WITHOUT

    split = [{**r, "item": r["item"].split(":")[0], "variant": r["item"].split(":")[1]} for r in rows]
    rates = success(split, "variant")
    gap = success_difference(rates[WITH], rates[WITHOUT])
    solved = [r for r in split if r["success"]]
    return [
        Finding(model, "success rate, compile-time code - by hand", gap, "agents-use-compile-time-code",
                MARGIN, at_least(gap, MARGIN)),
        Finding(model, "output tokens of a solved run, compile-time code / by hand",
                ratio(solved, "variant", WITH, WITHOUT, lambda r: r["output_tokens"])),
    ]


STUDIES = {"agent": agent_study, "error-tax": error_tax, "macro": macro_study}


def analyse(rows: Rows) -> list[Finding]:
    """The findings of every study that `rows` holds, for each model apart."""
    out = []
    for (study, model), some in sorted(by(rows, "study", "model").items()):
        out += STUDIES[study](some, model)
    return out


def table(findings: Sequence[Finding]) -> str:
    lines = ["| Model | Measure | Estimate | 90% interval | Items | Goal |", "| --- | --- | --- | --- | --- | --- |"]
    for f in findings:
        goal = f"`{f.goal}`, limit {f.limit:g}: {f.verdict}" if f.goal else ""
        e = f.found
        lines.append(f"| {f.model} | {f.what} | {e.value:.3f} | {e.low:.3f} to {e.high:.3f} | {e.count} | {goal} |")
    return "\n".join(lines) + "\n"
