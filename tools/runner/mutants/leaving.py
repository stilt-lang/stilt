"""One fault in how code leaves its place: a raise that nothing takes, a `resume` that isn't the only
one, and a value where the type `Never` says that there is none."""

from expressions import ANY, FN, Faults, Scope
from tree import Json, Site, put, tag, within

RESUME: Json = ["perform", "resume", "resume"]
# The operations that have a value.
VALUES = ("str", "arith", "compare", "wrapping", "float", "tuple", "showValue")
# The index of the type that each form writes for its value.
TYPED = {"letIn": 2, "varIn": 2, "if": 2, "match": 2, "list": 1, "closure": 2}


def raises(e: Json, scope: Scope) -> bool:
    """Whether `e` holds a `raise`, an operation that raises, or a call of a function that the program
    writes as raising, which no `catch` in `e` takes. A closure raises where it is called."""
    for x in within(e, ("closure", "tryCatch")):
        callee = x[1] if tag(x) == "call" else None
        named = callee and tag(callee) == "fnRef"
        if tag(x) == "raise" or scope.raises(x) or (named and raising(callee[1], scope)):
            return True
    return False


def raising(name: str, scope: Scope) -> bool:
    return name in scope.functions and scope.functions[name][5][1] is not None


def untaken(site: Site, scope: Scope) -> Faults:
    """A raise where neither a `catch` nor the row takes it (effects.missing-effects)."""
    e = site.expr
    if tag(e) in ("seq", "letIn", "varIn") and site.takes is None:
        yield "raise-untaken", ["seq", ["raise", ["int", "1"]], e]
    if tag(e) == "tryCatch" and site.takes != e[2] and raises(e[1], scope):
        yield "catch-removed", ["try", e[1]]


def resumed(site: Site) -> Faults:
    """A `resume` that may run twice (handlers.resume-at-most-once), or where no operation is that
    takes control (handlers.resume-outside-operation)."""
    e = site.expr
    if e == "unit" and site.resumes is None:
        yield "resume-outside", ["seq", [*RESUME, "unit"], "unit"]
    if tag(e) == "perform" and e[:3] == RESUME and site.resumes is not None:
        result = site.resumes[1]
        once = ["letIn", "first-resume", result, e]
        yield "resume-twice", [*once, e]
        yield "resume-in-loop", ["seq", ["while", ["bool", True], [*once, "unit"]], ANY]
        later = ["closure", [], result, FN[3], e]
        yield "resume-in-closure", ["letIn", "later-resume", put(FN, [2], result), later, ANY]


def valued(e: Json, scope: Scope) -> bool:
    """Whether `e` is known to have a type other than `Never`: it ends with a value."""
    form = tag(e)
    if form in ("letIn", "varIn"):
        return valued(e[4], scope)
    if form == "seq":
        return valued(e[2], scope)
    if form == "if":
        return valued(e[3], scope) or valued(e[4], scope)
    if form == "match":
        return any(valued(arm[-1], scope) for arm in e[3])
    if form == "var":
        return scope.types.get(e[1], "never") != "never"
    if form == "op":
        return tag(e[1]) in VALUES
    return form in ("int", "bool", "unit", "record", "variant", "list", "closure")


def never(site: Site, scope: Scope) -> Faults:
    """`Never` written as the type of what has a value: nothing but `Never` fits it
    (declarations.never)."""
    e = site.expr
    form = tag(e)
    held = {"letIn": 3, "varIn": 3, "closure": 4}.get(form)
    inside = e[2] if form == "list" else [e if held is None else e[held]]
    if form in TYPED and any(valued(x, scope) for x in inside):
        yield f"{form}-never", put(e, [TYPED[form]], "never")
    if form == "call" and tag(e[1]) == "fnRef" and e[1][1] in scope.functions:
        if scope.functions[e[1][1]][4] != "never":
            yield "call-never", put(e, [3], "never")
    if form == "tryCatch" and e[2] != "never" and raises(e[1], scope):
        yield "catch-never", put(e, [2], "never")


def result(f: Json, scope: Scope) -> Faults:
    """A function that says it never ends, whose body ends with a value."""
    if valued(f[6], scope):
        yield "fn-result-never", put(f, [4], "never")


def faults(site: Site, scope: Scope) -> Faults:
    yield from untaken(site, scope)
    yield from resumed(site)
    yield from never(site, scope)
