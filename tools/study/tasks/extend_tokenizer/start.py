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


def tokenize(source: str) -> list[Token]:
    """Raises ValueError, with the message as its text."""
    tokens: list[Token] = []
    i = 0
    while i < len(source):
        if source[i].isspace():
            i += 1
        elif found := re.compile(r"[0-9]+").match(source, i):
            tokens.append(Number(int(found[0])))
            i = found.end()
        elif found := re.compile(r"[A-Za-z][A-Za-z0-9]*").match(source, i):
            tokens.append(Name(found[0]))
            i = found.end()
        else:
            tokens.append(Symbol(source[i]))
            i += 1
    return tokens
