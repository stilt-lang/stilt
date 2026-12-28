"""Runs of scripted agents, whose records are known."""

import json
import re
import unittest

from harness.agent import REPEATED, UNFINISHED, Limits, run
from harness.languages import LANGUAGES
from harness.prompts import page, tools
from tests.support import BROKEN, NAIVE, RIGHT, WRONG, item, scripted


def write(text: str) -> tuple[str, dict]:
    return "write_solution", {"text": text}


class Runs(unittest.TestCase):
    def test_solved_at_once_in_each_language(self):
        for language in LANGUAGES:
            with self.subTest(language):
                record, _ = run(scripted(write(RIGHT[language])), item(language))
                self.assertEqual((record.success, record.done, record.stop), (True, True, "done"))
                self.assertEqual((record.attempts, record.turns, record.compile_loops), (1, 1, 0))
                self.assertGreater(record.solution_tokens["o200k_base"], 5)

    def test_repaired_after_two_attempts(self):
        for language in LANGUAGES:
            with self.subTest(language):
                model = scripted(write(BROKEN[language]), write(WRONG[language]), write(RIGHT[language]))
                record, transcript = run(model, item(language))
                self.assertEqual((record.success, record.attempts, record.compile_loops), (True, 3, 1))
                self.assertEqual(record.output_tokens, sum(t["usage"]["output"] for t in transcript))

    def test_hidden_tests_decide(self):
        for language in LANGUAGES:
            with self.subTest(language):
                record, _ = run(scripted(write(NAIVE[language])), item(language))
                self.assertEqual((record.done, record.success), (True, False))

    def test_an_agent_that_gives_up(self):
        model = scripted("I am done.", "Really.")
        record, _ = run(model, item("python"))
        self.assertEqual((record.stop, record.success, record.attempts), ("gave up", False, 0))
        self.assertEqual(model.sessions[0].notes, [UNFINISHED])

    def test_a_failure_submitted_twice_is_said(self):
        model = scripted(write(WRONG["python"]), write(WRONG["python"]), write(RIGHT["python"]))
        record, transcript = run(model, item("python"))
        self.assertEqual((record.repeats, record.success), (1, True))
        self.assertTrue(transcript[1]["results"][0].startswith(REPEATED))

    def test_limits(self):
        def endless(_: str):
            while True:
                yield write(WRONG["python"])

        from harness.models import Fake

        record, _ = run(Fake(endless), item("python"), limits=Limits(turns=3))
        self.assertEqual((record.stop, record.turns), ("too many turns", 3))
        record, _ = run(Fake(endless), item("python"), limits=Limits(output_tokens=30))
        self.assertEqual(record.stop, "too many tokens")

    def test_calls_that_arent_right(self):
        model = scripted(("delete", {}), ("write_solution", {"code": "x"}), write(RIGHT["python"]))
        record, transcript = run(model, item("python"))
        self.assertIn("no tool `delete`", transcript[0]["results"][0])
        self.assertIn("takes the texts text", transcript[1]["results"][0])
        self.assertEqual((record.attempts, record.success), (1, True))

    def test_python_as_a_scratchpad(self):
        model = scripted(("run_python", {"code": "print(6 * 7)"}), write(RIGHT["stilt"]))
        record, transcript = run(model, item("stilt"))
        self.assertEqual((record.python_runs, transcript[0]["results"]), (1, ["42"]))


class Edits(unittest.TestCase):
    def test_text_edits(self):
        model = scripted(
            write(WRONG["python"]), ("edit_solution", {"old": "missing", "new": "x"}),
            ("edit_solution", {"old": "n", "new": "x"}), ("edit_solution", {"old": "* 3", "new": "* 2"}),
        )
        record, transcript = run(model, item("python"))
        self.assertEqual((record.refused_edits, record.attempts, record.success), (2, 2, True))
        self.assertIn("stands in 0 places", transcript[1]["results"][0])

    def test_edits_by_address_and_hash(self):
        def right_edit(shown: list[str]) -> tuple[str, dict]:
            at = json.loads(shown[0].splitlines()[0])["body"]
            return "edit_solution", {"at": at, "new": "{ n.max(0) * 2 }"}

        model = scripted(
            write(WRONG["stilt"]), ("edit_solution", {"at": "solution.double/body#0000", "new": "{ n }"}),
            ("show", {"address": "solution.double"}), right_edit,
        )
        record, transcript = run(model, item("stilt"))
        self.assertIn("E0703", transcript[1]["results"][0])
        self.assertEqual((record.refused_edits, record.shows, record.attempts, record.success), (1, 1, 2, True))


class Ablations(unittest.TestCase):
    LAW = "/// prop: |n: i64| double(n) == n\n" + RIGHT["stilt"]

    def verdict(self, condition: str, source: str) -> dict:
        _, transcript = run(scripted(write(source), "stop", "stop"), item("stilt", condition))
        return json.loads(transcript[0]["results"][0])

    def test_context(self):
        source = "pub fn double(n: i64) -> i64 { n.maxi(0) * 2 }\n"
        self.assertTrue(self.verdict("full", source)["diagnostics"][0]["alternatives"])
        self.assertNotIn("alternatives", self.verdict("no-context", source)["diagnostics"][0])

    def test_holes(self):
        for condition, there in (("full", True), ("no-context", False)):
            model = scripted(("show", {"address": "solution.double"}), "stop", "stop")
            _, transcript = run(model, item("stilt", condition))
            self.assertEqual("holes" in json.loads(transcript[0]["results"][0]), there)

    def test_properties(self):
        full = self.verdict("full", self.LAW)
        self.assertFalse(full["done"])
        self.assertIn("counterexample", json.dumps(full))
        without, _ = run(scripted(write(self.LAW)), item("stilt", "no-properties"))
        self.assertTrue(without.done)

    def test_what_was_on_is_recorded(self):
        constrained, _ = run(scripted("stop", "stop", constrains=True), item("stilt"))
        self.assertEqual(constrained.features, ["context", "grammar", "properties"])
        free, _ = run(scripted("stop", "stop"), item("stilt"))
        self.assertEqual(free.features, ["context", "properties"])
        other, _ = run(scripted("stop", "stop", constrains=True), item("rust"))
        self.assertEqual(other.features, [])

    def test_the_guide_drops_what_is_off(self):
        self.assertIn("counterexample", page("stilt"))
        self.assertNotIn("counterexample", page("stilt", frozenset({"context"})))
        self.assertNotIn("Write `?`", page("stilt", frozenset({"properties"})))
        self.assertIsNone(re.search("<!--", page("stilt")))

    def test_only_a_constrained_text_has_a_grammar(self):
        listed = tools(item("stilt"), frozenset({"grammar"}))
        self.assertEqual([bool(t.grammar) for t in listed], [True, False, False, False])


if __name__ == "__main__":
    unittest.main()
