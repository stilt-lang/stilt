"""The statistics of the studies: ratios with a random effect for each task, and bounds.

The runs of one task in one language resemble each other, so they are averaged into a cell first,
and the model is fitted on the cells. What a language does better or worse on a given task then
counts as noise, as it must when the claim is about tasks in general.
"""

import math
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from statistics import NormalDist

import numpy as np

MET, NOT_MET, UNDECIDED = "met", "not met", "undecided"


@dataclass(frozen=True)
class Estimate:
    """An estimate, and its two-sided 90% interval, whose ends are one-sided 95% bounds."""

    value: float
    low: float
    high: float
    count: int

    def exp(self) -> "Estimate":
        return Estimate(*(math.exp(x) for x in (self.value, self.low, self.high)), self.count)


def t_quantile(p: float, freedom: float) -> float:
    """The quantile of Student's t, by Hill's expansion around the normal's."""
    if freedom <= 0:
        return math.inf
    z = NormalDist().inv_cdf(p)
    terms = (
        z,
        (z**3 + z) / 4,
        (5 * z**5 + 16 * z**3 + 3 * z) / 96,
        (3 * z**7 + 19 * z**5 + 17 * z**3 - 15 * z) / 384,
        (79 * z**9 + 776 * z**7 + 1482 * z**5 - 1920 * z**3 - 945 * z) / 92160,
    )
    return sum(term / freedom**k for k, term in enumerate(terms))


def mean_with_bounds(values: Sequence[float], level: float = 0.95) -> Estimate:
    """The mean of independent values, with a t bound on each side."""
    n = len(values)
    mean = float(np.mean(values))
    if n < 2:
        return Estimate(mean, -math.inf, math.inf, n)
    reach = t_quantile(level, n - 1) * float(np.std(values, ddof=1)) / math.sqrt(n)
    return Estimate(mean, mean - reach, mean + reach, n)


@dataclass(frozen=True)
class Mixed:
    """The fit of `y = effect of the language + effect of the task + noise`."""

    effects: dict[str, float]
    covariance: np.ndarray
    task_variance: float
    noise_variance: float
    tasks: int
    freedom: int

    @property
    def shared(self) -> float:
        """The share of the variance that the task explains."""
        total = self.task_variance + self.noise_variance
        return self.task_variance / total if total else 0.0

    def difference(self, a: str, b: str, level: float = 0.95) -> Estimate:
        names = list(self.effects)
        pick = np.array([(n == a) - (n == b) for n in names], dtype=float)
        value = self.effects[a] - self.effects[b]
        reach = t_quantile(level, self.freedom) * math.sqrt(max(float(pick @ self.covariance @ pick), 0.0))
        return Estimate(value, value - reach, value + reach, self.tasks)


def fit(cells: Mapping[tuple[str, str], float]) -> Mixed:
    """Fits the model by restricted maximum likelihood on `cells`, a value by task and language.

    A task may lack a language. The ratio of the two variances is searched on a grid, then around
    its best point, and the rest has a closed form.
    """
    languages = sorted({language for _, language in cells})
    tasks = sorted({task for task, _ in cells})
    row, column = ({name: i for i, name in enumerate(names)} for names in (tasks, languages))
    x, y = np.zeros((len(cells), len(languages))), np.array(list(cells.values()), dtype=float)
    member = np.zeros((len(tasks), len(cells)))
    for i, (task, language) in enumerate(cells):
        x[i, column[language]] = 1
        member[row[task], i] = 1
    if len(cells) <= len(languages) or len(tasks) < 2:
        raise ValueError("too few results to fit")
    sums = Sums(x.T @ x, x.T @ y, float(y @ y), member.sum(1), member @ x, member @ y)
    ratios = [0.0, *np.geomspace(1e-4, 1e4, 81)]
    best = max(ratios, key=lambda r: _likelihood(sums, r)[0])
    for step in (0.1, 0.01, 0.001):
        near = [best * (1 + step * k) for k in range(-12, 13)]
        best = max(near, key=lambda r: _likelihood(sums, max(r, 0.0))[0])
    _, beta, inverse, noise = _likelihood(sums, best)
    freedom = max(len(cells) - len(tasks) - len(languages) + 1, 1)
    return Mixed(
        dict(zip(languages, map(float, beta), strict=True)), noise * inverse, best * noise, noise,
        len(tasks), freedom,
    )


@dataclass(frozen=True)
class Sums:
    """What the likelihood needs of the cells: products over all of them, and sums for each task."""

    xx: np.ndarray
    xy: np.ndarray
    yy: float
    sizes: np.ndarray
    x: np.ndarray
    y: np.ndarray


def _likelihood(sums: Sums, ratio: float) -> tuple[float, np.ndarray, np.ndarray, float]:
    """The restricted log-likelihood for a ratio of variances, with what maximizes the rest of it."""
    # The inverse of `I + ratio * ones`, for a task of `m` cells, is `I - shrink * ones`.
    shrink = ratio / (1 + ratio * sums.sizes)
    left = sums.xx - (sums.x * shrink[:, None]).T @ sums.x
    right = sums.xy - sums.x.T @ (shrink * sums.y)
    square = sums.yy - float(shrink @ sums.y**2)
    inverse = np.linalg.inv(left)
    beta = inverse @ right
    free = int(sums.sizes.sum()) - len(beta)
    noise = max(square - float(right @ beta), 1e-300) / free
    logs = float(np.log1p(ratio * sums.sizes).sum())
    value = -0.5 * (free * math.log(noise) + logs + np.linalg.slogdet(left)[1])
    return float(value), beta, inverse, noise


def success_difference(ours: Mapping[str, float], theirs: Mapping[str, float]) -> Estimate:
    """The difference of two success rates, each given by task, over the tasks that both have.

    When every task agrees, a t bound would claim certainty. If the languages differed by a whole
    success on a share `s` of all tasks, `n` tasks would show none with probability `(1 - s)^n`, so
    the bounds are at least as far as the `s` that makes this 5%.
    """
    values = [ours[task] - theirs[task] for task in sorted(ours.keys() & theirs.keys())]
    found = mean_with_bounds(values)
    unseen = 1 - 0.05 ** (1 / len(values))
    return Estimate(
        found.value, min(found.low, found.value - unseen), max(found.high, found.value + unseen), found.count,
    )


def at_most(found: Estimate, limit: float) -> str:
    """Whether the true value is at most `limit`, at one-sided 95% confidence."""
    return MET if found.high <= limit else NOT_MET if found.low > limit else UNDECIDED


def at_least(found: Estimate, limit: float) -> str:
    return MET if found.low >= limit else NOT_MET if found.high < limit else UNDECIDED


def bootstrap(tasks: Sequence[str], of: object, rounds: int = 4000, seed: int = 0) -> tuple[float, float]:
    """One-sided 95% bounds of `of(tasks)`, by drawing the tasks again with replacement."""
    rng = np.random.default_rng(seed)
    drawn = [of([tasks[i] for i in rng.integers(0, len(tasks), len(tasks))]) for _ in range(rounds)]
    return tuple(float(x) for x in np.quantile(drawn, [0.05, 0.95]))
