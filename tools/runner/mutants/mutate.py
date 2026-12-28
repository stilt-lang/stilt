"""The mutants of a program: it, with one fault of each kind that it has a place for."""

from collections.abc import Callable, Iterator

import expressions as on
import forms
import leaving
from declarations import declared, signature
from tree import Json, Site, body, put, sites, tag, within

# The faults of each form that ask nothing of what is around it.
FAULTS: dict[str, Callable[[Json], on.Faults]] = {
    "var": on.variable,
    "field": on.field,
    "record": on.record,
    "variant": on.variant,
    "iter": on.library_iter,
    "iterFold": on.library_fold,
    "letIn": on.binding,
    "varIn": on.binding,
    "assign": on.assign,
    "seq": on.sequence,
    "if": on.branch,
    "match": on.match,
    "letElse": on.let_else,
    "for": on.loop_over,
    "while": on.condition,
    "raise": on.raised,
    "tryCatch": on.caught,
    "return": on.returned,
    "perform": on.performed,
    "with": on.handled,
    "index": on.indexed,
    "list": on.listed,
    "closure": on.closure,
    "fnRef": on.function,
    "method": on.method,
    "traitConst": on.constant,
    "held": on.held,
    "view": on.viewed,
    "op": forms.operation,
    **dict.fromkeys(("compound", "element", "optionField", "update", "intFloat"), forms.shaped),
    **dict.fromkeys(forms.TYPES, forms.part_type),
}


def faults(site: Site, scope: on.Scope) -> on.Faults:
    """The faulty versions of the expression at a place."""
    e = site.expr
    form = tag(e)
    if form in ("int", "bool"):
        yield from on.literal(e, site)
    elif form == "unit":
        yield from on.unit(e, site)
    elif form == "call":
        yield from on.call(e, scope)
    elif form == "try":
        yield from on.marked(e, site, scope)
    elif form in FAULTS:
        yield from FAULTS[form](e)
    yield from leaving.faults(site, scope)
    yield from forms.wrapped(e)


def bound(f: Json) -> dict[str, Json]:
    """The type of each name that a function's parameters and bindings give one."""
    types = {p[1]: p[2] for p in f[3]}
    for e in within(f[6]):
        if tag(e) in ("letIn", "varIn", "for"):
            types[e[1]] = e[2]
        if tag(e) == "closure":
            types |= {p[1]: p[2] for p in e[1]}
    return types


def places(decls: dict[str, Json]) -> Iterator[tuple[str, str, Callable[[], dict[str, Json]]]]:
    """Every fault of a program's declarations: its kind, its place, and what makes them with it."""
    functions = decls["functions"]
    # The export gives a function of the library that the model writes itself as its name alone, or, for
    # a fold, as the types it is at.
    library = ("foldTree", "iterFold")
    written = [(k, f) for k, f in enumerate(functions) if not isinstance(f, str) and f[0] not in library]
    named = {f[0]: f for _, f in written}
    raising = frozenset((e[0], o[0]) for e in decls["effects"] for o in e[1] if o[1][2][1] is not None)

    def edited(k: int, f: Json) -> Callable[[], dict[str, Json]]:
        return lambda: {**decls, "functions": put(functions, [k], f)}

    for kind, where, new in declared(decls):
        yield kind, where, lambda new=new: new
    for k, f in written:
        for kind, new in signature(f):
            yield kind, f[0], edited(k, new)
        scope = on.Scope(named, bound(f), raising)
        for kind, new in leaving.result(f, scope):
            yield kind, f[0], edited(k, new)
        for site in sites(body([6], f[6], f[5])):
            where = f"{f[0]} {'.'.join(map(str, site.path))}"
            for kind, new in faults(site, scope):
                yield kind, where, edited(k, put(f, site.path, new))


def mutants(program: dict[str, Json], rank: Callable[[str, str], str]) -> Iterator[tuple[str, str, Json]]:
    """One mutant of each kind, at the place that `rank` puts first: its kind, its place, and the
    program with the fault."""
    first: dict[str, tuple[str, str, Callable[[], dict[str, Json]]]] = {}
    met: dict[tuple[str, str], int] = {}
    for kind, where, make in places(program["decls"]):
        nth = met[kind, where] = met.get((kind, where), 0) + 1
        place = where if nth == 1 else f"{where} #{nth}"
        order = rank(kind, place)
        if kind not in first or order < first[kind][0]:
            first[kind] = (order, place, make)
    for kind, (_, place, make) in sorted(first.items()):
        yield kind, place, {**program, "decls": make()}
