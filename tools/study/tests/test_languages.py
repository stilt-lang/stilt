"""Every type and value of the task format, rendered in the four languages and compiled there."""

import unittest
from pathlib import Path

from harness.box import Box
from harness.languages import LANGUAGES
from harness.spec import Declared, SpecError, Type, check, parse
from harness.tasks import Case, Task
from tests.support import BROKEN, DOUBLE, RIGHT, WRONG

TREE = Declared("Tree", variants={"Leaf": {}, "Node": {"value": parse("int"), "next": parse("Tree")}})
PART = Declared("Part", fields={"name": parse("str"), "sizes": parse("list<float>"), "of": parse("option<str>")})
ALL = "(int, bool, str, list<(int, str)>, option<int>, map<str, list<int>>, Part, Tree)"
VALUE = [
    -5, True, "a \"b\" {c} \\ \n\té", [[1, "x"], [2, ""]], None, [["k", [1, 2]], ["", []]],
    {"name": "p", "sizes": [0.5, 2.0], "of": "q"},
    {"Node": {"value": 1, "next": {"Node": {"value": 2, "next": "Leaf"}}}},
]
# The function gives back its parameter, so that a value written two ways must be one value.
BODIES = {
    "stilt": "= ?", "python": 'raise NotImplementedError("not written yet")',
    "rust": 'panic!("not written yet")', "typescript": 'throw new Error("not written yet");',
}
SAME = {"stilt": "{ all }", "python": "return all", "rust": "all", "typescript": "return all;"}


def echo(value: object) -> Task:
    return Task(
        name="echo", path=Path("/nowhere"), title="", kind="data", difficulty=1, statement="",
        function="echo", params=(("all", parse(ALL)),), returns=parse(ALL), types={"Part": PART, "Tree": TREE},
        cases=(Case(True, [value], value),),
    )


class Renderers(unittest.TestCase):
    def test_every_value_comes_back(self):
        task = echo(VALUE)
        for key, language in LANGUAGES.items():
            with self.subTest(key), Box() as box:
                source = language.signature(task).replace(BODIES[key], SAME[key])
                self.assertIn(SAME[key], source)
                verdict = language.check(box, task, source, task.cases)
                self.assertTrue(verdict.done, verdict.text)

    def test_a_wrong_value_is_seen(self):
        task = echo(VALUE)
        other = [*VALUE[:7], {"Node": {"value": 1, "next": "Leaf"}}]
        for key, language in LANGUAGES.items():
            with self.subTest(key), Box() as box:
                source = language.signature(task).replace(BODIES[key], SAME[key])
                verdict = language.check(box, task, source, [Case(True, [VALUE], other)])
                self.assertEqual((verdict.compiled, verdict.done), (True, False), verdict.text)


class Verdicts(unittest.TestCase):
    def test_right_wrong_and_broken(self):
        for key, language in LANGUAGES.items():
            for sources, compiled, done in ((RIGHT, True, True), (WRONG, True, False), (BROKEN, False, False)):
                with self.subTest(key, compiled=compiled, done=done), Box() as box:
                    verdict = language.check(box, DOUBLE, sources[key], DOUBLE.cases)
                    self.assertEqual((verdict.compiled, verdict.done), (compiled, done), verdict.text)

    def test_an_endless_solution_is_stopped(self):
        from harness.languages import python

        found, python.CHECK_SECONDS = python.CHECK_SECONDS, 1
        try:
            with Box() as box:
                source = "def double(n: int) -> int:\n    while True:\n        pass\n"
                verdict = LANGUAGES["python"].check(box, DOUBLE, source, DOUBLE.cases)
        finally:
            python.CHECK_SECONDS = found
        self.assertFalse(verdict.done)
        self.assertIn("ran for more than 1 seconds", verdict.text)


class Types(unittest.TestCase):
    def test_types_that_arent(self):
        for text in ("", "list", "list<int", "list<int, int>", "int int", "number", "(int", "int)", "map<str>"):
            with self.subTest(text), self.assertRaises(SpecError):
                parse(text)

    def test_type_as_written(self):
        self.assertEqual(str(parse("map<str,list<(int,str)>>")), "map<str, list<(int, str)>>")

    def test_values_that_dont_fit(self):
        for value, text in ((True, "int"), (1, "bool"), (2**60, "int"), ("a", "int"), ([1], "(int, int)"),
                            ([["a"]], "map<str, int>"), (None, "int"), ({"name": "p"}, "Part"), ("Bush", "Tree")):
            with self.subTest(text), self.assertRaises(SpecError):
                check(value, parse(text), {"Part": PART, "Tree": TREE})
        check(None, Type("option", (Type("int"),)), {})


if __name__ == "__main__":
    unittest.main()
