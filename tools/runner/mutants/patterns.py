"""One fault in an arm: in its pattern, in the names that it binds, or in its guard."""

import json
from collections.abc import Iterator

from tree import Json, Path, put, tag

Faults = Iterator[tuple[str, Json]]


def takes_any(p: Json) -> bool:
    """Whether a pattern takes a value of any type: `_`, or a name."""
    return tag(p) in ("wild", "bind")


def always_matches(p: Json) -> bool:
    """Whether a pattern takes every value of its type: `_`, a name, `()`, and a tuple or a record
    whose parts all do."""
    if tag(p) == "tuple":
        return all(always_matches(q) for q in p[1])
    if tag(p) == "record":
        return all(always_matches(q[1]) for q in p[2])
    return takes_any(p) or tag(p) == "unit"


def inside(p: Json, path: Path) -> Iterator[tuple[Path, Json]]:
    """A pattern and those inside it, each with its path."""
    yield path, p
    if isinstance(p, str):
        return
    form = p[0]
    if form in ("tuple", "list"):
        parts = [([1, k], q) for k, q in enumerate(p[1])]
    elif form == "record":
        parts = [([2, k, 1], q[1]) for k, q in enumerate(p[2])]
    elif form == "variant":
        parts = [([3, k], q) for k, q in enumerate(p[3])]
    elif form == "or":
        parts = [([1], p[1]), ([2], p[2])]
    else:
        parts = []
    for step, q in parts:
        yield from inside(q, path + step)


def literal(p: Json) -> Faults:
    """A literal of another type, or out of its type's range."""
    form = tag(p)
    if form == "int":
        yield "pattern-int-to-bool", ["bool", True]
        yield "pattern-int-huge", ["int", str(2**70)]
    else:
        yield f"pattern-{form}-to-int", ["int", "1"]


def parts(p: Json) -> Faults:
    """A tuple, a record, a variant or a list pattern with a part too few, too many or of another
    type."""
    form = tag(p)
    if form == "tuple":
        yield "pattern-tuple-shorter", put(p, [1], p[1][:-1])
        yield "pattern-tuple-longer", put(p, [1], [*p[1], "wild"])
    if form == "record":
        yield "pattern-record-unknown", put(p, [1], "nowhere")
        for k, one in enumerate(p[2]):
            yield "pattern-field-unknown", put(p, [2, k, 0], "nowhere")
            yield "pattern-field-twice", put(p, [2], [*p[2], one])
    if form == "variant":
        yield "pattern-type-unknown", put(p, [1], "nowhere")
        yield "pattern-variant-unknown", put(p, [2], "Nowhere")
        yield "pattern-payload-longer", put(p, [3], [*p[3], "wild"])
        if p[3]:
            yield "pattern-payload-shorter", put(p, [3], p[3][:-1])
    if form == "list":
        wrong = ["int", "1"] if '"bool"' in json.dumps(p) else ["bool", True]
        yield "pattern-list-element", put(p, [1], [*p[1], wrong])


def faults(p: Json) -> Faults:
    """The faulty versions of a pattern."""
    form = tag(p)
    if form in ("wild", "bind"):
        # The arm takes one value alone, or none of its type.
        yield "pattern-literal-for-any", ["int", str(2**70)]
    if form in ("int", "bool", "str"):
        yield from literal(p)
    if form == "or":
        binds = '"bind"' in json.dumps(p[1])
        yield "pattern-or-binds-other", put(p, [2], "wild" if binds else ["bind", "extra"])
    if form == "const":
        yield "pattern-const-unknown", put(p, [1], "nowhere")
        yield "pattern-const-value", put(p, [2], "wild")
    yield from parts(p)


def arm_faults(arm: Json) -> Faults:
    """The faulty versions of an arm: its pattern, the names it binds, its guard if it can have
    one, and its value."""
    for path, p in inside(arm[0], [0]):
        for kind, new in faults(p):
            yield kind, put(arm, path, new)
    names = arm[1]
    yield "binder-added", put(arm, [1], [*names, "extra"])
    if names:
        yield "binder-renamed", put(arm, [1, 0], "renamed")
        yield "binder-dropped", put(arm, [1], names[:-1])
    if len(arm) == 4:
        yield "guard-of-int", put(arm, [2], ["int", "1"])
