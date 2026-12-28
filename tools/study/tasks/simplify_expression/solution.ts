export type Formula =
  | { kind: "Constant"; value: boolean }
  | { kind: "Atom"; name: string }
  | { kind: "Not"; inner: Formula }
  | { kind: "And"; left: Formula; right: Formula }
  | { kind: "Or"; left: Formula; right: Formula };

export function simplify(formula: Formula): Formula {
  switch (formula.kind) {
    case "Constant":
    case "Atom":
      return formula;
    case "Not": {
      const inner = simplify(formula.inner);
      if (inner.kind === "Constant") return { kind: "Constant", value: !inner.value };
      return inner.kind === "Not" ? inner.inner : { kind: "Not", inner };
    }
    case "And":
    case "Or": {
      const left = simplify(formula.left);
      const right = simplify(formula.right);
      // The constant that decides the result alone: false for `And`, and true for `Or`.
      const absorbing = formula.kind === "Or";
      for (const [side, other] of [[left, right], [right, left]]) {
        if (side.kind === "Constant") return side.value === absorbing ? side : other;
      }
      return same(left, right) ? left : { kind: formula.kind, left, right };
    }
  }
}

function same(a: Formula, b: Formula): boolean {
  if (a.kind === "Constant") return b.kind === "Constant" && a.value === b.value;
  if (a.kind === "Atom") return b.kind === "Atom" && a.name === b.name;
  if (a.kind === "Not") return b.kind === "Not" && same(a.inner, b.inner);
  return a.kind === b.kind && "left" in b && same(a.left, b.left) && same(a.right, b.right);
}
