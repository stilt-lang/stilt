"""Checks the tasks themselves: each solution passes, and the code a task starts from doesn't."""

from collections.abc import Sequence
from concurrent.futures import ThreadPoolExecutor

from .box import Box
from .languages import LANGUAGES, Language
from .tasks import Task


def wrong_with(task: Task, language: Language) -> str | None:
    """Why the task isn't sound in `language`, or None when it is."""
    try:
        solution = task.solution(language.key)
    except FileNotFoundError as e:
        return f"no solution: {e.filename}"
    public = [case for case in task.cases if case.public]
    with Box() as box:
        seen = language.check(box, task, solution, public)
        if not seen.done:
            return f"the solution fails the public tests:\n{seen.text}"
    with Box() as box:
        judged = language.check(box, task, solution, task.cases, hidden=True)
        if not judged.done:
            return f"the solution fails the hidden tests:\n{judged.text}"
    start = language.start(task)
    with Box() as box:
        given = language.check(box, task, start, task.cases, hidden=True)
        if given.done:
            return "the code that the task starts from passes the hidden tests"
        # An agent that extends or repairs code gets code that compiles.
        if start and not given.compiled:
            return f"the code that the task starts from doesn't compile:\n{given.text}"
    return None


def verify(tasks: Sequence[Task], keys: Sequence[str], jobs: int = 4) -> list[str]:
    """What is wrong with the tasks, one text for each task and language that isn't sound."""
    pairs = [(task, LANGUAGES[key]) for task in tasks for key in keys]
    with ThreadPoolExecutor(jobs) as pool:
        found = pool.map(lambda pair: wrong_with(*pair), pairs)
        return [f"{task.name} ({language.key}): {why}"
                for (task, language), why in zip(pairs, found, strict=True) if why]
