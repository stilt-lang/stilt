import re
from dataclasses import dataclass


@dataclass(frozen=True)
class Number:
    value: int


@dataclass(frozen=True)
class Name:
    name: str


@dataclass(frozen=True)
class Symbol:
    symbol: str


@dataclass(frozen=True)
class Text:
    text: str


type Token = Number | Name | Symbol | Text

TOKEN = re.compile(
    r"""(?P<skip>\s+|\#[^\n]*)
      | (?P<number>[0-9]+)
      | (?P<name>[A-Za-z][A-Za-z0-9]*)
      | "(?P<text>(?:\\["\\]|\\(?!["\\])|[^"\\])*)"
      | (?P<open>")
      | (?P<symbol>[<>=!]=|.)""",
    re.VERBOSE | re.DOTALL,
)


def tokenize(source: str) -> list[Token]:
    """Raises ValueError, with the message as its text."""
    tokens: list[Token] = []
    for found in TOKEN.finditer(source):
        match found.lastgroup:
            case "number":
                tokens.append(Number(int(found[0])))
            case "name":
                tokens.append(Name(found[0]))
            case "text":
                tokens.append(Text(re.sub(r'\\(["\\])', r"\1", found["text"])))
            case "open":
                raise ValueError("unterminated text")
            case "symbol":
                tokens.append(Symbol(found[0]))
    return tokens
