"""The expressions of an exported program: where each stands, and what is known there."""

from collections.abc import Iterator
from dataclasses import dataclass, replace

# An expression, a pattern and a type are JSON: a word, or a list that starts with its form's name.
Json = str | int | bool | None | list | dict
Path = list[int]

# The parts of each form that are expressions: their index, and how they stand there: one expression
# (`one`), a list of them (`many`), arguments, a place, an arm or a list of arms.
PARTS: dict[str, list[tuple[int, str]]] = {
    "op": [(2, "many")],
    "view": [(1, "many")],
    "field": [(1, "one")],
    "index": [(1, "one"), (2, "one")],
    "call": [(1, "one"), (2, "args")],
    "letIn": [(3, "one"), (4, "one")],
    "varIn": [(3, "one"), (4, "one")],
    "assign": [(2, "one")],
    "seq": [(1, "one"), (2, "one")],
    "if": [(1, "one"), (3, "one"), (4, "one")],
    "match": [(1, "one"), (3, "arms")],
    "for": [(3, "one"), (4, "one")],
    "while": [(1, "one"), (2, "one")],
    "loop": [(1, "one")],
    "raise": [(1, "one")],
    "try": [(1, "one")],
    "tryCatch": [(1, "one"), (4, "one")],
    "return": [(1, "one")],
    "perform": [(3, "one")],
    "with": [(3, "one"), (4, "one")],
    "held": [(2, "many"), (3, "one")],
    "list": [(2, "many")],
    "letElse": [(1, "one"), (3, "arm"), (4, "one")],
    "orElse": [(1, "one"), (5, "one")],
    "compound": [(1, "one")],
    "intFloat": [(1, "one")],
    "optionField": [(1, "one")],
    "update": [(1, "one")],
    "element": [(1, "one")],
    "viewIndex": [(1, "one"), (2, "one")],
    "projection": [(3, "one")],
    "yield": [(2, "one")],
    "project": [(1, "one")],
    "writes": [(1, "one")],
    "through": [(4, "one")],
    "spawn": [(3, "one")],
    "await": [(3, "one")],
    "scope": [(2, "one")],
    "scopeSpawn": [(3, "one"), (6, "one")],
    "asyncWith": [(1, "one"), (2, "one")],
    "lazyNew": [(2, "one")],
    "lazyGet": [(3, "one")],
    "iter": [(4, "args")],
    "iterFold": [(2, "args")],
    "parMap": [(7, "one"), (8, "one")],
    "parEach": [(5, "one")],
    "parBoth": [(5, "one"), (6, "one")],
    "parFold": [(6, "one"), (7, "one"), (8, "one")],
}


@dataclass(frozen=True)
class Site:
    """An expression, its place in its function, and what is around it."""

    path: Path
    expr: Json
    # Whether a `break` would leave a loop, and whether a `try` around it marks its calls: a `catch`
    # marks those of its operand, not of its arms (effects.marking).
    loop: bool = False
    tried: bool = False
    # The type of the error that a raise here may have, from the nearest `catch` around it or from the
    # row, and what a `resume` here takes and gives, in the body of an operation that takes control.
    takes: Json = None
    resumes: Json = None
    # The operation that it is an operand of.
    operation: Json = None


def tag(x: Json) -> str:
    """The name of a form, a pattern or a type."""
    return x if isinstance(x, str) else x[0]


def body(path: Path, e: Json, row: Json) -> Site:
    """The body of a function or a closure, by its row."""
    return Site(path, e, takes=row[1], resumes=row[4] if len(row) > 4 else None)


def parts(site: Site) -> Iterator[Site]:
    """The expressions directly inside one."""
    e = site.expr
    if isinstance(e, str):
        return
    form = tag(e)
    kinds = PARTS.get(form, [])
    if form == "record":
        kinds = [(len(e) - 1, "fields")]
    elif form == "variant" and len(e) > 3:
        kinds = [(len(e) - 1, "many")]
    if form == "closure":
        yield replace(body([*site.path, 4], e[4], e[3]), tried=site.tried)
        return
    for i, how in kinds:
        turns = form in ("for", "while", "loop") and i == kinds[-1][0]
        caught = form == "tryCatch" and i == 1
        inner = replace(
            site,
            loop=turns or site.loop,
            tried=site.tried or form == "try" or caught,
            takes=e[2] if caught else site.takes,
            operation=e[1] if form == "op" else None,
        )
        for path, x in standing(e[i], how):
            yield replace(inner, path=[*site.path, i, *path], expr=x)


def standing(x: Json, how: str) -> Iterator[tuple[Path, Json]]:
    """The expressions of a part, by how they stand in it."""
    if how == "one":
        yield [], x
    elif how == "many":
        yield from (([k], y) for k, y in enumerate(x))
    elif how == "fields":
        yield from (([k, 1], y[1]) for k, y in enumerate(x))
    elif how == "args":
        yield from (([k, 1], y[1]) for k, y in enumerate(x) if y[0] == "value")
    elif how == "arm":
        yield [len(x) - 1], x[-1]
    elif how == "arms":
        yield from (([k, len(y) - 1], y[-1]) for k, y in enumerate(x))


def sites(root: Site) -> Iterator[Site]:
    """An expression and those inside it, at any depth."""
    left = [root]
    while left:
        site = left.pop()
        yield site
        left += parts(site)


def within(e: Json, stop: tuple[str, ...] = ()) -> Iterator[Json]:
    """The expressions that run as part of `e`, but for those of the forms `stop`."""
    if tag(e) not in stop:
        yield e
        for site in parts(Site([], e)):
            yield from within(site.expr, stop)


def put(x: Json, path: Path, new: Json) -> Json:
    """`x` with `new` at a path, which shares the rest with `x`."""
    if not path:
        return new
    i, *rest = path
    return [*x[:i], put(x[i], rest, new), *x[i + 1 :]]
