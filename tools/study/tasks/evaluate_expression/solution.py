from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Number:
    value: int


@dataclass(frozen=True)
class Variable:
    name: str


@dataclass(frozen=True)
class Negate:
    inner: Expression


@dataclass(frozen=True)
class Add:
    left: Expression
    right: Expression


@dataclass(frozen=True)
class Multiply:
    left: Expression
    right: Expression


type Expression = Number | Variable | Negate | Add | Multiply


def evaluate(expression: Expression, values: dict[str, int]) -> int:
    """Raises ValueError, with the message as its text."""
    match expression:
        case Number(value):
            return value
        case Variable(name):
            if name not in values:
                raise ValueError(f"unknown variable: {name}")
            return values[name]
        case Negate(inner):
            return -evaluate(inner, values)
        case Add(left, right):
            return evaluate(left, values) + evaluate(right, values)
        case Multiply(left, right):
            return evaluate(left, values) * evaluate(right, values)
