"""The types and values of a task, written once and rendered in each language.

A type is `int`, `float`, `bool`, `str`, `list<T>`, `option<T>`, `map<K, V>`, `(T, U)`, or the
name of a record or a variant type that the task declares. A value is JSON: `null` is a missing
option, a map is a list of pairs, a record is an object, and a variant is its name, or an object
whose one key is its name and whose value holds its fields.
"""

import re
from dataclasses import dataclass, field

SCALARS = ("int", "float", "bool", "str")
GENERICS = {"list": 1, "option": 1, "map": 2}
TOKEN = re.compile(r"\s*([A-Za-z_][A-Za-z0-9_]*|[<>(),])")


class SpecError(ValueError):
    """A task that isn't well formed."""


@dataclass(frozen=True)
class Type:
    name: str
    args: tuple["Type", ...] = ()

    def __str__(self) -> str:
        inner = ", ".join(map(str, self.args))
        if self.name == "tuple":
            return f"({inner})"
        return f"{self.name}<{inner}>" if self.args else self.name


@dataclass(frozen=True)
class Declared:
    """A record, with `fields`, or a variant type, with `variants`, each with its own fields."""

    name: str
    fields: dict[str, Type] = field(default_factory=dict)
    variants: dict[str, dict[str, Type]] = field(default_factory=dict)

    def mentions(self) -> set[str]:
        groups = [self.fields, *self.variants.values()]
        return {name for group in groups for t in group.values() for name in names(t)}


def names(t: Type) -> set[str]:
    """The declared types that `t` names, at any depth."""
    own = {t.name} if t.name[0].isupper() else set()
    return own.union(*(names(a) for a in t.args))


def parse(text: str) -> Type:
    tokens = TOKEN.findall(text)
    if "".join(tokens) != re.sub(r"\s", "", text):
        raise SpecError(f"`{text}` isn't a type")
    result, rest = _parse(tokens, text)
    if rest:
        raise SpecError(f"`{text}` isn't a type")
    return result


def _parse(tokens: list[str], text: str) -> tuple[Type, list[str]]:
    if not tokens:
        raise SpecError(f"`{text}` isn't a type")
    head, rest = tokens[0], tokens[1:]
    if head == "(":
        args, rest = _arguments(rest, ")", text)
        return Type("tuple", args), rest
    if head in GENERICS:
        if rest[:1] != ["<"]:
            raise SpecError(f"`{text}`: `{head}` takes type arguments")
        args, rest = _arguments(rest[1:], ">", text)
        if len(args) != GENERICS[head]:
            raise SpecError(f"`{text}`: `{head}` takes {GENERICS[head]} type arguments")
        return Type(head, args), rest
    if head in SCALARS or head[0].isupper():
        return Type(head), rest
    raise SpecError(f"`{text}`: unknown type `{head}`")


def _arguments(tokens: list[str], close: str, text: str) -> tuple[tuple[Type, ...], list[str]]:
    args = []
    while True:
        arg, tokens = _parse(tokens, text)
        args.append(arg)
        if tokens[:1] == [close]:
            return tuple(args), tokens[1:]
        if tokens[:1] != [","]:
            raise SpecError(f"`{text}` isn't a type")
        tokens = tokens[1:]


def variant(value: object) -> tuple[str, dict]:
    """The name and the fields of the JSON of a variant."""
    if isinstance(value, str):
        return value, {}
    if isinstance(value, dict) and len(value) == 1:
        ((name, fields),) = value.items()
        return name, fields
    raise SpecError(f"{value!r} isn't a variant")


def check(value: object, t: Type, declared: dict[str, Declared]) -> None:
    """Raises SpecError unless `value` is a value of `t`."""
    scalar = {"int": int, "float": (int, float), "bool": bool, "str": str}
    if t.name in scalar:
        ok = isinstance(value, scalar[t.name]) and (t.name == "bool") == isinstance(value, bool)
        if not ok or (t.name == "int" and abs(value) > 2**53):
            raise SpecError(f"{value!r} isn't a value of `{t}` in every language")
        return
    if t.name == "option":
        if value is not None:
            check(value, t.args[0], declared)
        return
    if t.name in declared:
        _check_declared(value, declared[t.name], declared)
        return
    if t.name not in ("list", "map", "tuple") or not isinstance(value, list):
        raise SpecError(f"{value!r} isn't a value of `{t}`")
    if t.name == "tuple" and len(value) != len(t.args):
        raise SpecError(f"{value!r} isn't a value of `{t}`")
    for i, item in enumerate(value):
        element = {"list": t.args[0], "map": Type("tuple", t.args)}.get(t.name) or t.args[i]
        check(item, element, declared)


def _check_declared(value: object, d: Declared, declared: dict[str, Declared]) -> None:
    fields, given = d.fields, value
    if d.variants:
        name, given = variant(value)
        if name not in d.variants:
            raise SpecError(f"`{d.name}` has no variant `{name}`")
        fields = d.variants[name]
    if not isinstance(given, dict) or set(given) != set(fields):
        raise SpecError(f"{value!r} doesn't give the fields of `{d.name}`")
    for key, t in fields.items():
        check(given[key], t, declared)
