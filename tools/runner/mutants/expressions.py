"""One fault in an expression: what each form can have wrong.

Each function gives the faulty versions of an expression, with the kind of each fault. A change
that can't make a program wrong is no fault, and none of them gives it: a jump inside a loop has
the type `Never`, which fits everywhere, and two arguments of one type can change places.
"""

from collections.abc import Iterator
from dataclasses import dataclass

from patterns import always_matches, arm_faults, takes_any
from tree import Json, Path, Site, put, tag, within

Faults = Iterator[tuple[str, Json]]

# A value of the type `fn() -> ()`, which almost no place takes, and that type.
CLOSURE: Json = ["closure", [], "unit", [False, None, []], "unit"]
FN: Json = ["fn", [], "unit", [False, None, []]]
# An expression that has every type.
ANY: Json = ["op", ["panic", "unreachable"], []]
# The forms whose meaning must have a shape, or stand in a projection.
SHAPES = ["compound", "intFloat", "optionField", "update", "element", "project", "writes"]


@dataclass(frozen=True)
class Scope:
    """What an expression's faults need to know of its program and of its function."""

    functions: dict[str, Json]
    # The type of each name that the function binds: it binds a name once.
    types: dict[str, Json]
    # The operations that raise, each as its effect and its name.
    raising: frozenset[tuple[str, str]] = frozenset()

    def raises(self, e: Json) -> bool:
        """Whether `e` performs an operation that raises, which is marked as a call is
        (handlers.performing-operation)."""
        return tag(e) == "perform" and (e[1], e[2]) in self.raising


def other(t: Json) -> Json:
    """A type that isn't `t`."""
    return "str" if t == "bool" else "bool"


def literal(e: Json, site: Site) -> Faults:
    """A literal of another type, or out of its type's range."""
    if tag(e) == "bool":
        yield "bool-to-int", ["int", "1"]
        return
    # These two take a value of any type.
    if site.operation not in ("showValue", ["panic", "bounds"]):
        yield "int-to-bool", ["bool", True]
    yield "int-huge", ["int", str(2**70)]


def unit(e: Json, site: Site) -> Faults:
    """A jump where no loop is around it."""
    if not site.loop:
        yield "break-outside", "break"
        yield "continue-outside", "continue"


def variable(e: Json) -> Faults:
    yield "var-unbound", ["var", "nowhere"]


def field(e: Json) -> Faults:
    yield "field-unknown", put(e, [2], "nowhere")


def record(e: Json) -> Faults:
    fields = e[-1]
    for k, one in enumerate(fields):
        yield "record-field-dropped", [*e[:-1], fields[:k] + fields[k + 1 :]]
        yield "record-field-twice", [*e[:-1], [*fields, one]]


def variant(e: Json) -> Faults:
    if len(e) > 3:
        yield "payload-added", [*e[:-1], [*e[-1], "unit"]]
        if e[-1]:
            yield "payload-dropped", [*e[:-1], e[-1][:-1]]


def parameters(callee: Json, scope: Scope) -> list[Json]:
    """The mode and the type of each parameter of a callee, where the program writes them."""
    if tag(callee) == "fnRef" and callee[1] in scope.functions:
        return [[p[0], p[2]] for p in scope.functions[callee[1]][3]]
    if tag(callee) == "var" and tag(scope.types.get(callee[1], "")) == "fn":
        return [p[:2] for p in scope.types[callee[1]][1]]
    return []


def arguments(e: Json, i: int, params: list[Json]) -> Faults:
    """An argument too few or too many, two exchanged, or one passed in the other way."""
    args = e[i]
    yield "arg-added", put(e, [i], [*args, ["value", "unit"]])
    for k, arg in enumerate(args):
        yield "arg-dropped", put(e, [i], args[:k] + args[k + 1 :])
        if arg[0] == "inout":
            yield "inout-to-value", put(e, [i, k], ["value", ["var", arg[1][0]]])
        elif tag(arg[1]) == "var":
            yield "value-to-inout", put(e, [i, k], ["inout", [arg[1][1], []]])
    if len(params) == len(args) > 1 and params[0] != params[1] and args[0] != args[1]:
        yield "args-swapped", put(e, [i], [args[1], args[0], *args[2:]])


def call(e: Json, scope: Scope) -> Faults:
    yield from arguments(e, 2, parameters(e[1], scope))
    yield "call-result", put(e, [3], other(e[3]))


def library_iter(e: Json) -> Faults:
    yield from arguments(e, 4, [])
    yield "call-result", put(e, [5], other(e[5]))
    count = "std.view.Iter.count"
    yield "iter-other", put(e, [1], "std.view.Iter.map" if e[1] == count else count)


def library_fold(e: Json) -> Faults:
    yield from arguments(e, 2, [])
    yield "call-result", put(e, [3], other(e[3]))
    yield "fold-function", put(e, [1], "nowhere")


def modified(e: Json, name: str) -> bool:
    """Whether `e` assigns to `name` or passes it `inout`."""
    if not isinstance(e, list):
        return False
    if len(e) > 1 and e[0] in ("assign", "inout") and isinstance(e[1], list) and e[1][:1] == [name]:
        return True
    return any(modified(x, name) for x in e)


def binding(e: Json) -> Faults:
    """A binding of another type, or of one that has no meaning in scope."""
    yield "let-type", put(e, [2], other(e[2]))
    if tag(e) == "varIn" and modified(e[4], e[1]):
        yield "var-to-let", put(e, [0], "letIn")
    absent: dict[str, Json] = {
        "type-out-of-scope": ["param", "T"],
        "view-of-an-integer": ["view", ["int", "i64"]],
        "row-variable-out-of-scope": ["fn", [], "unit", [False, None, ["e"]]],
    }
    for kind, t in absent.items():
        yield kind, [e[0], e[1], t, ANY, e[4]]


def assign(e: Json) -> Faults:
    yield "assign-unbound", put(e, [1], ["nowhere", []])
    yield "assign-value", put(e, [2], CLOSURE)


def sequence(e: Json) -> Faults:
    yield "statement-of-int", put(e, [1], ["int", "1"])


def branch(e: Json) -> Faults:
    yield "if-condition", put(e, [1], ["int", "1"])
    yield "if-branch", put(e, [3], CLOSURE)
    yield "if-type", put(e, [2], other(e[2]))


def match(e: Json) -> Faults:
    arms = e[3]
    if not all(takes_any(arm[0]) for arm in arms):
        yield "scrutinee", put(e, [1], CLOSURE)
    yield "match-type", put(e, [2], other(e[2]))
    for k, arm in enumerate(arms):
        left = arms[:k] + arms[k + 1 :]
        if not any(always_matches(a[0]) and (len(a) == 3 or a[2] is None) for a in left):
            yield "arm-dropped", put(e, [3], left)
        for kind, new in arm_faults(arm):
            yield kind, put(e, [3, k], new)


def let_else(e: Json) -> Faults:
    yield "let-else-goes-on", put(e, [4], "unit")
    for kind, new in arm_faults(e[3]):
        yield kind, put(e, [3], new)


def loop_over(e: Json) -> Faults:
    yield "for-type", put(e, [2], other(e[2]))
    yield "for-over-int", put(e, [3], ["int", "1"])


def condition(e: Json) -> Faults:
    yield "while-condition", put(e, [1], ["int", "1"])


def raised(e: Json) -> Faults:
    yield "raise-other", put(e, [1], CLOSURE)


def marked(e: Json, site: Site, scope: Scope) -> Faults:
    """A call, or an operation that raises, without the `try` that marks it. A `try` around this one
    would mark it too, and one that holds neither marks nothing (effects.marking)."""
    calls = ("call", "iter", "iterFold", "scopeSpawn", "await")
    if not site.tried and any(tag(x) in calls or scope.raises(x) for x in within(e[1])):
        yield "try-removed", e[1]


def caught(e: Json) -> Faults:
    if e[2] != "never":
        yield "catch-type", put(e, [2], other(e[2]))
    yield "catch-result", put(e, [5], other(e[5]))


def returned(e: Json) -> Faults:
    yield "return-other", put(e, [1], CLOSURE)


def performed(e: Json) -> Faults:
    yield "operation-unknown", put(e, [2], "nowhere")
    yield "operation-argument", put(e, [3], CLOSURE)


def handled(e: Json) -> Faults:
    yield "effect-unknown", put(e, [1], "nowhere")
    yield "control-flipped", put(e, [2], not e[2])
    yield "handler-of-int", put(e, [3], ["int", "1"])
    yield "handler-unknown", put(e, [3], ["record", "nowhere", []])


def indexed(e: Json) -> Faults:
    yield "index-of-int", put(e, [1], ["int", "1"])
    yield "index-bool", put(e, [2], ["bool", True])


def listed(e: Json) -> Faults:
    if e[2]:
        yield "list-type", put(e, [1], other(e[1]))


def writes_world(e: Json) -> bool:
    """Whether an expression is an operation that needs `io`."""
    world = ("write", "readLine", "readAll", "native")
    return tag(e) == "op" and tag(e[1]) == "world" and tag(e[1][1]) in world


def row_faults(row: Json, body: Json) -> Iterator[tuple[str, Json]]:
    """The row without `io`, where the body writes or reads, or without the `raise` of a body that
    raises. A closure in the body has a row of its own, and a `catch` takes what its operand raises."""
    if row[0] and any(writes_world(x) for x in within(body, ("closure",))):
        yield "io-missing", [False, *row[1:]]
    if row[1] is not None and any(tag(x) == "raise" for x in within(body, ("closure", "tryCatch"))):
        yield "raise-missing", [row[0], None, *row[2:]]


def closure(e: Json) -> Faults:
    yield "closure-result", put(e, [2], other(e[2]))
    for kind, row in row_faults(e[3], e[4]):
        yield f"closure-{kind}", put(e, [3], row)
    for k, param in enumerate(e[1]):
        yield "closure-param-type", put(e, [1, k, 2], other(param[2]))
        yield "closure-param-mode", put(e, [1, k, 0], "let" if param[0] == "inout" else "inout")
        yield "closure-param-implicit", put(e, [1, k, 3], "i")
        yield "closure-param-twice", put(e, [1], [*e[1], param])


def function(e: Json) -> Faults:
    yield "function-unknown", put(e, [1], "nowhere")
    if e[3]:
        yield "row-argument-dropped", put(e, [3], e[3][:-1])
    if e[2]:
        yield "type-argument-dropped", put(e, [2], e[2][:-1])
    for k, t in enumerate(e[2]):
        yield "type-argument-other", put(e, [2, k], other(t))


def method(e: Json) -> Faults:
    yield "trait-unknown", put(e, [1], "nowhere")
    yield "method-unknown", put(e, [2], "nowhere")
    yield "method-type", put(e, [3], FN)


def constant(e: Json) -> Faults:
    yield "const-unknown", put(e, [1], "nowhere")
    yield "const-value", put(e, [2], CLOSURE)


def held(e: Json) -> Faults:
    for k, one in enumerate(e[1]):
        yield "held-type", put(e, [1, k, 1], other(one[1]))
        yield "held-twice", [e[0], [*e[1], one], [*e[2], e[2][k]], *e[3:]]


def viewed(e: Json) -> Faults:
    yield "view-of-int", put(e, [1, 0], ["int", "1"])
