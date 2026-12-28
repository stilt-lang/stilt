"""One fault in a form of the calculus, or in an operation on values."""

from expressions import ANY, CLOSURE, SHAPES, Faults, other
from tree import Json, Path, put, tag


def wrapped(e: Json) -> Faults:
    """An expression as the meaning of a form."""
    for form in SHAPES:
        if tag(e) != form and not (form == "element" and stores_entry(e)):
            yield f"wrap-{form}", [form, e]


def stores_entry(e: Json) -> bool:
    """Whether `e` is `m[k] = v` as the export writes it, with no form around it. It has the shape of
    a write through a map's element, of no field after it."""
    while tag(e) == "letIn":
        e = e[4]
    return tag(e) == "assign" and tag(e[2]) == "op" and e[2][1] == ["map", "insert"]


def shaped(e: Json) -> Faults:
    """The meaning of a form changed inside, so that it hasn't the form's shape."""
    path: Path = [1]
    inner = e[1]
    while tag(inner) == "letIn":
        inner = inner[4]
        path = [*path, 4]
    form = tag(e)
    if form in ("compound", "element") and tag(inner) == "assign" and tag(inner[2]) == "op":
        operands = inner[2][2]
        yield f"{form}-reads-other", put(e, [*path, 2, 2, 0], ["var", "nowhere"])
        yield f"{form}-stores-other", put(e, [*path, 2, 2], [*operands[:-1], ["int", "1"]])
        yield f"{form}-operation", put(e, [*path, 2, 1], ["list", "push"])
    if form == "optionField" and tag(inner) == "match":
        yield "option-field-without-none", put(e, [*path, 3, 1], inner[3][0])
    if form == "update" and tag(inner) == "record":
        fields = inner[-1]
        last = [*path, len(inner) - 1]
        for k in range(len(fields)):
            yield "update-field-dropped", put(e, last, fields[:k] + fields[k + 1 :])
            yield "update-field-written", put(e, [*last, k, 1], ["int", "1"])
    if form == "intFloat" and tag(inner) == "op":
        yield "int-float-inexact", put(e, [1, 1, 2], str(2**60 + 1))


# The index of the type that each form of the library writes.
TYPES = {
    "spawn": 4,
    "await": 2,
    "lazyNew": 1,
    "orElse": 2,
    "parMap": 5,
    "parBoth": 3,
    "parFold": 4,
    "scopeSpawn": 7,
}


def part_type(e: Json) -> Faults:
    """A form of the library at another type than its parts give it."""
    i = TYPES[tag(e)]
    yield f"{tag(e)}-type", put(e, [i], other(e[i]))
    if tag(e) == "spawn":
        yield "task-raises", put(e, [2], [True, "str", [], [], None])
    if tag(e) == "orElse":
        yield "or-else-fallback", put(e, [5], CLOSURE)


def operands(e: Json) -> Faults:
    """An operand too few or too many. A `concat` has any number of them."""
    if e[1] != "concat":
        yield "operand-added", put(e, [2], [*e[2], "unit"])
        if e[2]:
            yield "operand-dropped", put(e, [2], e[2][:-1])


def operation(e: Json) -> Faults:
    """An operation at a type that it isn't defined on, or on operands of another."""
    yield from operands(e)
    o = e[1]
    name = tag(o)
    literals = all(tag(x) == "int" for x in e[2])
    if name in ("arith", "compare", "wrapping", "bitwise") and len(o) > 2 and not literals:
        yield "operator-type", put(e, [1, 2], "u8" if o[2] == "i32" else "i32")
    if name == "showValue":
        yield "show-function", put(e, [2], [CLOSURE])
    if name == "structural":
        yield "compare-functions", put(e, [2], [CLOSURE, CLOSURE])
        yield "compare-two-types", put(e, [2], [["op", ["float", "f64", "1", "0"], []], "unit"])
    if name == "map" and e[2]:
        yield "map-of-list", put(e, [2, 0], ["list", "unit", []])
        if o[1] in ("contains", "index", "getOr", "insert", "remove"):
            # A float has no hash (std.map-key-bounds).
            yield "map-key-float", put(e, [2], [ANY, ["op", ["float", "f64", "1", "0"], []], *e[2][2:]])
    if name == "set" and e[2]:
        yield "set-of-int", put(e, [2, 0], ["int", "1"])
    if name == "tuple":
        yield "tuple-empty", put(e, [2], [])
    if name == "float":
        yield "float-infinite", put(put(e, [1, 2], "1"), [1, 3], "999")
    if name == "neg":
        yield "neg-unsigned", put(e, [1, 1], "u8")
    if name == "panic" and e[2] and o != ["panic", "bounds"]:
        yield "panic-of-function", put(e, [2, 0], CLOSURE)
