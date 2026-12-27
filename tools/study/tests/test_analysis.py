"""The findings on made-up results whose answer is known."""

import unittest

from harness import simulate
from harness.analysis import Finding, analyse, table
from harness.stats import MET, NOT_MET


def row(study: str, item: str, language: str, run: int = 0, **given: object) -> dict:
    return {"study": study, "item": item, "language": language, "condition": "full", "model": "m", "run": run,
            "success": True, "output_tokens": 100, "attempts": 1, "python_runs": 0, "compile_loops": 0,
            "refused_edits": 0, "solution_tokens": {"o200k_base": 50, "cl100k_base": 60}, **given}


def found(findings: list[Finding], what: str) -> Finding:
    return next(f for f in findings if f.what.startswith(what))


class AgentStudy(unittest.TestCase):
    def test_a_language_that_is_better(self):
        truth = simulate.Truth({"stilt": 600, "python": 900}, {"stilt": 0.97, "python": 0.93})
        findings = analyse(simulate.runs(truth, 100, 5, seed=7))
        tokens = found(findings, "output tokens of a solved run")
        self.assertAlmostEqual(tokens.found.value, 2 / 3, delta=0.05)
        self.assertEqual((tokens.goal, tokens.verdict), ("tokens-per-task", MET))
        rate = found(findings, "success rate")
        self.assertEqual((rate.goal, rate.verdict), ("agent-success-rate", MET))

    def test_a_language_that_is_worse(self):
        truth = simulate.Truth({"stilt": 1200, "python": 900}, {"stilt": 0.70, "python": 0.93})
        findings = analyse(simulate.runs(truth, 100, 5, seed=8))
        self.assertEqual(found(findings, "output tokens of a solved run").verdict, NOT_MET)
        self.assertEqual(found(findings, "success rate").verdict, NOT_MET)

    def test_failed_runs_count_in_the_tokens_spent(self):
        # Every run costs 100 tokens, and Stilt solves half of them: each solved run costs 200.
        rows = [row("agent", f"t{t}", "python", n) for t in range(10) for n in range(2)]
        rows += [row("agent", f"t{t}", "stilt", n, success=n == 0) for t in range(10) for n in range(2)]
        findings = analyse(rows)
        self.assertAlmostEqual(found(findings, "output tokens spent").found.value, 2.0)
        self.assertAlmostEqual(found(findings, "output tokens of a solved run").found.value, 1.0)

    def test_solutions_on_the_basket(self):
        rows = [row("agent", f"t{t}", language, solution_tokens={"o200k_base": 40 * k, "cl100k_base": 30})
                for t in range(5) for language, k in (("stilt", 3), ("python", 2))]
        findings = analyse(rows)
        self.assertAlmostEqual(found(findings, "tokens of the solution on o200k_base").found.value, 1.5)
        self.assertAlmostEqual(found(findings, "tokens of the solution on cl100k_base").found.value, 1.0)

    def test_scratchpad(self):
        rows = [row("agent", f"t{t}", language, python_runs=int(language == "stilt" and t < 3))
                for t in range(10) for language in ("stilt", "python")]
        used = found(analyse(rows), "runs that use Python as a scratchpad, stilt")
        self.assertAlmostEqual(used.found.value, 0.3)

    def test_ablation(self):
        rows = [row("agent", f"t{t}", "stilt", condition=c, output_tokens=(100 + t) * k, compile_loops=k - 1)
                for t in range(10) for c, k in (("full", 1), ("no-context", 2))]
        findings = analyse(rows)
        self.assertAlmostEqual(found(findings, "no-context: output tokens").found.value, 2.0)
        self.assertAlmostEqual(found(findings, "no-context: compile loops").found.value, 1.0)
        self.assertAlmostEqual(found(findings, "no-context: refused edits").found.value, 0.0)


class OtherStudies(unittest.TestCase):
    def test_error_tax(self):
        rows = [row("error-tax", f"e{e}", language, attempts=1 + (language == "rust") * (1 + e % 2))
                for e in range(12) for language in ("stilt", "rust")]
        attempts = found(analyse(rows), "attempts")
        self.assertAlmostEqual(attempts.found.value, -1.5)
        self.assertEqual((attempts.goal, attempts.verdict), ("quick-fixes", MET))

    def test_macro_study(self):
        rows = [row("macro", f"m{m}:{variant}", "stilt", n, success=variant == "by-hand" or n > 0)
                for m in range(6) for variant in ("compile-time", "by-hand") for n in range(5)]
        rate = found(analyse(rows), "success rate")
        self.assertAlmostEqual(rate.found.value, -0.2)
        self.assertEqual(rate.goal, "agents-use-compile-time-code")

    def test_models_stay_apart(self):
        rows = [row("error-tax", f"e{e}", language, model=model, output_tokens=100 + e)
                for e in range(5) for language in ("stilt", "rust") for model in ("m", "n")]
        findings = analyse(rows)
        self.assertEqual({f.model for f in findings}, {"m", "n"})
        self.assertEqual(len(table(findings).splitlines()), len(findings) + 2)


if __name__ == "__main__":
    unittest.main()
