"""The studies' own data, and the runner that keeps their results."""

import re
import tempfile
import unittest
from pathlib import Path

from harness import errortax, macros, runner, tasks
from harness.box import Box
from harness.languages import LANGUAGES
from harness.languages.base import CHECK_SECONDS
from harness.models import Fake
from harness.prompts import page
from harness.tokens import count
from tests.support import RIGHT, item, scripted

BLOCK = re.compile(r"```stilt\n(.*?)```", re.DOTALL)
# What the guide says is an error, with the code of the Reference's paragraph for it.
REFUSED = {
    "E0403": 'fn f() { let a = 1; a = 2 }',
    "E0400": "fn g(inout n: i64) { n = 1 }\nfn f() { var a = 0; g(a) }",
    "E0317": 'fn f() -> str { "a" + "b" }',
    "E0322": 'fn f() { "a".len(); g() }\nfn g() {}',
    "E0505": "fn g() -> i64 / raise<str> { raise \"x\" }\nfn f() -> i64 / raise<str> { g() }",
    "E0502": 'fn f() -> i64 { raise "x" }',
    "E0329": "fn f(b: bool) -> i64 { match b { true => 1 } }",
}


def answer(source: str) -> str:
    """What `stilt test` says of a program of one file."""
    stilt = LANGUAGES["stilt"]
    with Box() as box:
        box.write("main.lt", source)
        box.without_engine()
        ran = box.run([stilt.compiler, "test", "--json", "main.lt"], seconds=CHECK_SECONDS)
        return ran.out


class Tasks(unittest.TestCase):
    def test_the_study_has_a_hundred(self):
        written, planned = tasks.load_all(), tasks.planned()
        self.assertEqual((len(written), len(planned)), (25, 75))
        names = [t.name for t in written] + [t["name"] for t in planned]
        self.assertEqual(len(set(names)), 100)
        self.assertLessEqual({t["kind"] for t in planned}, set(tasks.KINDS))
        self.assertEqual({t.kind for t in written}, set(tasks.KINDS))
        self.assertEqual({t.difficulty for t in written}, {1, 2, 3})

    def test_a_bad_case_is_named(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "bad"
            path.mkdir()
            (path / "task.toml").write_text(
                'title = "t"\nkind = "data"\ndifficulty = 1\nstatement = "s"\nfunction = "f"\n'
                'params = [["n", "int"]]\nreturns = "int"\n')
            (path / "cases.json").write_text('[{"args": ["x"], "want": 1}]')
            with self.assertRaisesRegex(tasks.SpecError, "bad: .*'x' isn't a value of `int`"):
                tasks.load(path)


class Guide(unittest.TestCase):
    def test_it_fits_the_goal(self):
        self.assertLessEqual(count(page("stilt")), 2500)

    def test_every_snippet_passes(self):
        for name in ("stilt", "examples", "compile_time"):
            for source in BLOCK.findall(page(name)):
                with self.subTest(name, source=source[:40]):
                    self.assertIn('"done":true', answer(source))

    def test_what_it_lists_holds(self):
        self.assertIn('"done":true', answer((Path(__file__).parent / "guide_claims.lt").read_text()))

    def test_what_it_calls_an_error_is_one(self):
        for code, source in REFUSED.items():
            with self.subTest(code):
                self.assertIn(f'"{code}"', answer(source + "\n\nfn main() {}\n"))


class ErrorTax(unittest.TestCase):
    def test_the_table_follows_the_mutation_suite(self):
        listed = [(row["stilt"]["code"], row["stilt"]["lines"]) for row in errortax.data()["planted"]]
        self.assertEqual(listed, errortax.suite())

    def test_each_mistake_is_in_both_languages(self):
        pairs = errortax.pairs()
        self.assertEqual(len({p.name for p in pairs}), len(pairs))
        for pair in pairs:
            for language, side in pair.sides.items():
                self.assertNotEqual(side.source, pair.task.solution(language))


class Macros(unittest.TestCase):
    def test_a_solution_of_the_wrong_kind_isnt_accepted(self):
        task = macros.tasks()[0]
        asked = macros.item(task, macros.WITH)
        self.assertIsNone(asked.accept(task.solution("stilt", "compile_time")))
        self.assertIn("has no compile-time code", asked.accept(task.solution("stilt")))
        by_hand = macros.item(task, macros.WITHOUT)
        self.assertIn("has compile-time code", by_hand.accept(task.solution("stilt", "compile_time")))


class Runner(unittest.TestCase):
    def study(self, folder: str, model: Fake, **given: object) -> tuple[list[str], list[dict]]:
        store = runner.Store(Path(folder))
        errors = runner.study([model], [item("python")], store, say=lambda _: None, **given)
        return errors, runner.read(store.path)

    def test_runs_are_kept_and_not_run_again(self):
        with tempfile.TemporaryDirectory() as folder:
            first = scripted(("write_solution", {"text": RIGHT["python"]}))
            _, rows = self.study(folder, first, runs=2)
            self.assertEqual([r["success"] for r in rows], [True, True])
            again = scripted(("write_solution", {"text": RIGHT["python"]}))
            _, rows = self.study(folder, again, runs=3)
            self.assertEqual((len(rows), len(again.sessions)), (3, 1))
            self.assertEqual(len(list(Path(folder).glob("transcripts/*.json"))), 3)

    def test_a_paid_model_needs_a_budget(self):
        model = scripted("x")
        model.paid = True
        with tempfile.TemporaryDirectory() as folder, self.assertRaises(runner.Unpaid):
            self.study(folder, model)
        self.assertEqual(model.sessions, [])

    def test_the_budget_stops_the_study(self):
        with tempfile.TemporaryDirectory() as folder:
            _, rows = self.study(folder, scripted(("write_solution", {"text": RIGHT["python"]})), runs=5, budget=1)
            self.assertEqual(len(rows), 1)

    def test_errors_of_the_provider_arent_results(self):
        def failing(_: str):
            raise ConnectionError("no network")
            yield

        with tempfile.TemporaryDirectory() as folder:
            errors, rows = self.study(folder, Fake(failing), runs=9)
            self.assertEqual((len(errors), rows), (runner.MOST_ERRORS, []))


if __name__ == "__main__":
    unittest.main()
