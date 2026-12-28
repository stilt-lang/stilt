"""What the harness needs of a model: a session that takes results and gives replies."""

from abc import ABC, abstractmethod
from collections.abc import Sequence
from dataclasses import dataclass, field

# Why a reply ended.
TOOLS, END, LENGTH, REFUSED = "tools", "end", "length", "refused"


@dataclass(frozen=True)
class Tool:
    """A tool the model may call. `fields` gives each input its description; all are texts.

    `text` names the input of a tool that takes nothing but one long text, such as a whole file. A
    model that constrains its decoding keeps that text to `grammar`, written in Lark.
    """

    name: str
    description: str
    fields: dict[str, str]
    text: str | None = None
    grammar: str | None = None


@dataclass(frozen=True)
class Call:
    id: str
    name: str
    input: dict


@dataclass(frozen=True)
class Result:
    call: Call
    text: str
    error: bool = False


@dataclass(frozen=True)
class Usage:
    """Tokens as the provider counts them. `output` includes reasoning, `input` leaves out what the
    cache gave or took."""

    output: int = 0
    input: int = 0
    cache_read: int = 0
    cache_write: int = 0

    def __add__(self, other: "Usage") -> "Usage":
        return Usage(
            self.output + other.output, self.input + other.input,
            self.cache_read + other.cache_read, self.cache_write + other.cache_write,
        )


@dataclass(frozen=True)
class Reply:
    text: str = ""
    calls: tuple[Call, ...] = ()
    usage: Usage = field(default_factory=Usage)
    stop: str = END


class Session(ABC):
    """One conversation, which only grows."""

    @abstractmethod
    def send(self, results: Sequence[Result] = (), note: str = "") -> Reply:
        """Sends the results of the calls of the last reply, and `note` if there is one."""


class Model(ABC):
    name: str
    # Whether the model can keep a tool's text to a grammar.
    constrains: bool = False
    # Whether its runs cost money.
    paid: bool = True

    @abstractmethod
    def start(self, system: str, prompt: str, tools: Sequence[Tool]) -> Session: ...


def schema(tool: Tool) -> dict:
    """The JSON Schema of a tool's input."""
    return {
        "type": "object",
        "properties": {name: {"type": "string", "description": said} for name, said in tool.fields.items()},
        "required": list(tool.fields),
        "additionalProperties": False,
    }
