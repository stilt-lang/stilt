"""One piece of work for an agent: a task in a language, under a condition, in a study."""

from collections.abc import Callable
from dataclasses import dataclass

from .conditions import FULL
from .languages import LANGUAGES
from .tasks import Task

# Says why a solution whose tests pass still isn't accepted, or None when it is.
Accept = Callable[[str], str | None]


@dataclass(frozen=True)
class Item:
    study: str
    name: str
    task: Task
    language: str
    condition: str = FULL
    start: str = ""
    instructions: str = ""
    pages: tuple[str, ...] = ()
    accept: Accept | None = None

    @property
    def key(self) -> str:
        return f"{self.study}/{self.name}/{self.language}/{self.condition}"


def of_task(task: Task, language: str, condition: str = FULL) -> Item:
    """The item of the agent study for a task."""
    return Item("agent", task.name, task, language, condition, start=LANGUAGES[language].start(task))
