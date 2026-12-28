"""One fault in what a program declares."""

from collections.abc import Callable, Iterator

from expressions import other, row_faults
from tree import Json, put

Faults = Iterator[tuple[str, Json]]

UNBOUND: Json = ["param", "Unbound"]


def signature(f: Json) -> Faults:
    """The faulty versions of a function's signature."""
    params, result, row, body = f[3], f[4], f[5], f[6]
    yield "fn-result", put(f, [4], other(result))
    yield "fn-row-variable-unbound", put(f, [5], [row[0], row[1], [*row[2], "unbound"], *row[3:]])
    for kind, new in row_faults(row, body):
        yield f"fn-{kind}", put(f, [5], new)
    for k, param in enumerate(params):
        yield "fn-param-type", put(f, [3, k, 2], other(param[2]))
        yield "fn-param-mode", put(f, [3, k, 0], "let" if param[0] == "inout" else "inout")
        yield "fn-param-twice", put(f, [3], [*params, param])


def edit_record(r: Json) -> Faults:
    for k, one in enumerate(r[1]):
        yield "record-field-of-unbound", put(r, [1, k, 1], UNBOUND)
        yield "record-type-field-twice", put(r, [1], [*r[1], one])


def edit_variant(v: Json) -> Faults:
    for k, one in enumerate(v[1]):
        yield "variant-case-twice", put(v, [1], [*v[1], one])
        yield "variant-payload-unbound", put(v, [1, k, 1], [*one[1], UNBOUND])


def edit_effect(e: Json) -> Faults:
    for k, one in enumerate(e[1]):
        if one[1]:
            yield "operation-of-unbound", put(e, [1, k, 1], [UNBOUND, *one[1][1:]])
        error = one[1][2][1]
        if error is not None:
            yield "operation-raises-other", put(e, [1, k, 1, 2, 1], other(error))


def edit_const(c: Json) -> Faults:
    yield "const-type", put(c, [1], other(c[1]))


EDITS: dict[str, Callable[[Json], Faults]] = {
    "records": edit_record,
    "variants": edit_variant,
    "effects": edit_effect,
    "consts": edit_const,
}


def declared(decls: dict[str, Json]) -> Iterator[tuple[str, str, Json]]:
    """The faulty versions of a program's declarations, each with its kind and its place."""
    for part, items in decls.items():
        for k, item in enumerate(items):
            where = f"{part} {k}"
            yield f"{part}-twice", where, {**decls, part: [*items, item]}
            for kind, new in EDITS.get(part, lambda _: iter(()))(item):
                yield kind, where, {**decls, part: put(items, [k], new)}
