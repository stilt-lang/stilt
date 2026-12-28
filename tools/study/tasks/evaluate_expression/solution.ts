export type Expression =
  | { kind: "Number"; value: number }
  | { kind: "Variable"; name: string }
  | { kind: "Negate"; inner: Expression }
  | { kind: "Add"; left: Expression; right: Expression }
  | { kind: "Multiply"; left: Expression; right: Expression };

/** Throws an Error with the message as its text. */
export function evaluate(expression: Expression, values: Map<string, number>): number {
  switch (expression.kind) {
    case "Number":
      return expression.value;
    case "Variable": {
      const value = values.get(expression.name);
      if (value === undefined) throw new Error(`unknown variable: ${expression.name}`);
      return value;
    }
    case "Negate":
      return -evaluate(expression.inner, values);
    case "Add":
      return evaluate(expression.left, values) + evaluate(expression.right, values);
    case "Multiply":
      return evaluate(expression.left, values) * evaluate(expression.right, values);
  }
}
