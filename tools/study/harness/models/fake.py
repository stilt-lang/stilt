"""Models that cost nothing: they play a script, for tests and for a dry run of a study."""

from collections.abc import Callable, Iterator, Sequence

from .base import END, TOOLS, Call, Model, Reply, Result, Session, Tool, Usage

# What a script yields, one for each reply: the tool called and its input, or a text without a call.
Step = tuple[str, dict] | str
# A script gets the prompt, and each `yield` gives it the results of its call.
Script = Callable[[str], Iterator[Step]]


class Fake(Model):
    paid = False

    def __init__(self, script: Script, name: str = "fake", constrains: bool = False):
        self.name = name
        self.script = script
        self.constrains = constrains
        self.sessions: list[FakeSession] = []

    def start(self, system: str, prompt: str, tools: Sequence[Tool]) -> Session:
        self.sessions.append(FakeSession(self.script(prompt), system, prompt, tools))
        return self.sessions[-1]


class FakeSession(Session):
    """Each reply costs a token for every four characters that the script writes."""

    def __init__(self, steps: Iterator[Step], system: str, prompt: str, tools: Sequence[Tool]):
        self.steps = steps
        self.system, self.prompt, self.tools = system, prompt, tools
        self.seen: list[Result] = []
        self.notes: list[str] = []
        self.count = 0

    def send(self, results: Sequence[Result] = (), note: str = "") -> Reply:
        self.seen += results
        self.notes += [note] if note else []
        try:
            step = self.steps.send([r.text for r in results] if self.count else None)
        except StopIteration:
            return Reply(usage=Usage(output=1), stop=END)
        self.count += 1
        if isinstance(step, str):
            return Reply(step, usage=Usage(output=len(step) // 4 + 1), stop=END)
        name, given = step
        cost = Usage(output=sum(len(str(v)) for v in given.values()) // 4 + 1)
        return Reply(calls=(Call(f"call-{self.count}", name, given),), usage=cost, stop=TOOLS)
