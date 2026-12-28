"""The statistics on made-up data whose answer is known."""

import math
import unittest

import numpy as np

from harness import simulate
from harness.analysis import ratio, success
from harness.stats import (
    MET, NOT_MET, UNDECIDED, Estimate, at_least, at_most, bootstrap, fit, mean_with_bounds, success_difference,
    t_quantile,
)


def cells(tasks: int, effect: float, rng: np.random.Generator, task_spread: float = 1.0) -> dict:
    out = {}
    for t in range(tasks):
        own = rng.normal(0, task_spread)
        out[f"t{t}", "a"] = own + effect + rng.normal(0, 0.3)
        out[f"t{t}", "b"] = own + rng.normal(0, 0.3)
    return out


class Quantiles(unittest.TestCase):
    def test_table_of_t(self):
        for p, freedom, known in [(0.95, 9, 1.8331), (0.95, 24, 1.7109), (0.95, 99, 1.6604), (0.975, 99, 1.9842)]:
            self.assertAlmostEqual(t_quantile(p, freedom), known, places=3)


class MixedModel(unittest.TestCase):
    def test_balanced_fit_is_the_paired_t_test(self):
        data = cells(30, 0.5, np.random.default_rng(1))
        paired = mean_with_bounds([data[f"t{t}", "a"] - data[f"t{t}", "b"] for t in range(30)])
        found = fit(data).difference("a", "b")
        for part in ("value", "low", "high"):
            self.assertAlmostEqual(getattr(found, part), getattr(paired, part), places=4)

    def test_variances_are_found_again(self):
        found = fit(cells(3000, 0.5, np.random.default_rng(2)))
        self.assertAlmostEqual(found.effects["a"] - found.effects["b"], 0.5, delta=0.02)
        self.assertAlmostEqual(found.task_variance, 1.0, delta=0.08)
        self.assertAlmostEqual(found.noise_variance, 0.09, delta=0.01)
        self.assertAlmostEqual(found.shared, 1 / 1.09, delta=0.02)

    def test_no_task_effect(self):
        found = fit(cells(500, 0.0, np.random.default_rng(3), task_spread=0.0))
        self.assertLess(found.task_variance, 0.02)

    def test_missing_cells_dont_bias_the_ratio(self):
        # Language `a` fails the hard tasks, whose solutions are long: a plain mean would favour it.
        data = cells(2000, 0.0, np.random.default_rng(4))
        kept = {k: y for k, y in data.items() if k[1] == "b" or data[k[0], "b"] < 0.5}
        means = [np.mean([y for (_, name), y in kept.items() if name == language]) for language in "ab"]
        plain = means[0] - means[1]
        self.assertLess(plain, -0.3)
        self.assertAlmostEqual(fit(kept).difference("a", "b").value, 0.0, delta=0.05)

    def test_too_little_data(self):
        with self.assertRaises(ValueError):
            fit({("t", "a"): 1.0, ("t", "b"): 2.0})


class Coverage(unittest.TestCase):
    """The one-sided bounds hold in about 95% of made-up studies, though the runs of a cell share its luck."""

    def share(self, of: object, rounds: int = 300) -> float:
        return sum(of(seed) for seed in range(rounds)) / rounds

    def test_ratio_of_tokens(self):
        truth = simulate.Truth(tokens={"stilt": 900, "python": 1000}, solves={"stilt": 1.0, "python": 1.0})

        def holds(seed: int) -> bool:
            rows = simulate.runs(truth, 25, 5, seed)
            return ratio(rows, "language", "stilt", "python", lambda r: r["output_tokens"]).high >= 0.9

        self.assertGreater(self.share(holds), 0.91)
        self.assertLess(self.share(holds), 0.99)

    def test_success_rate(self):
        # Both languages have one rate, so the true difference is 0.
        def holds(seed: int) -> bool:
            rates = success(simulate.runs(simulate.Truth(), 100, 5, seed), "language")
            return success_difference(rates["stilt"], rates["python"]).low <= 0.0

        self.assertGreater(self.share(holds), 0.91)


class Bounds(unittest.TestCase):
    def test_agreement_on_every_task_isnt_certainty(self):
        same = {f"t{i}": 1.0 for i in range(100)}
        found = success_difference(same, same)
        self.assertEqual(found.value, 0.0)
        self.assertAlmostEqual(found.low, -(1 - 0.05 ** 0.01), places=9)
        self.assertEqual(at_least(found, -0.05), MET)
        few = {f"t{i}": 1.0 for i in range(25)}
        self.assertEqual(at_least(success_difference(few, few), -0.05), UNDECIDED)

    def test_verdicts(self):
        self.assertEqual(at_most(Estimate(0.8, 0.7, 0.9, 9), 1.0), MET)
        self.assertEqual(at_most(Estimate(1.3, 1.1, 1.5, 9), 1.0), NOT_MET)
        self.assertEqual(at_most(Estimate(1.0, 0.9, 1.1, 9), 1.0), UNDECIDED)
        self.assertEqual(at_least(Estimate(-0.2, -0.3, -0.1, 9), -0.05), NOT_MET)

    def test_bootstrap_of_a_mean(self):
        values = dict(enumerate(np.random.default_rng(5).normal(10, 2, 200)))
        low, high = bootstrap(list(values), lambda chosen: np.mean([values[i] for i in chosen]))
        known = mean_with_bounds(list(values.values()))
        self.assertAlmostEqual(low, known.low, delta=0.03)
        self.assertAlmostEqual(high, known.high, delta=0.03)

    def test_one_value(self):
        self.assertEqual(mean_with_bounds([3.0]), Estimate(3.0, -math.inf, math.inf, 1))


if __name__ == "__main__":
    unittest.main()
