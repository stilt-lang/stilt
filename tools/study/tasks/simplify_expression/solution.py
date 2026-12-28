from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Constant:
    value: bool


@dataclass(frozen=True)
class Atom:
    name: str


@dataclass(frozen=True)
class Not:
    inner: Formula


@dataclass(frozen=True)
class And:
    left: Formula
    right: Formula


@dataclass(frozen=True)
class Or:
    left: Formula
    right: Formula


type Formula = Constant | Atom | Not | And | Or


def simplify(formula: Formula) -> Formula:
    match formula:
        case Not(inner):
            match simplify(inner):
                case Constant(value):
                    return Constant(not value)
                case Not(x):
                    return x
                case x:
                    return Not(x)
        case And(left, right):
            return joined(And, simplify(left), simplify(right), absorbing=False)
        case Or(left, right):
            return joined(Or, simplify(left), simplify(right), absorbing=True)
        case _:
            return formula


def joined(join: type[And] | type[Or], x: Formula, y: Formula, absorbing: bool) -> Formula:
    """Joins two simple formulas, where the constant `absorbing` decides the result alone."""
    if Constant(absorbing) in (x, y):
        return Constant(absorbing)
    if x == Constant(not absorbing) or x == y:
        return y
    return x if y == Constant(not absorbing) else join(x, y)
