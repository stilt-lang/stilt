import { readFileSync } from "node:fs";

function apply(operator: string, a: number, b: number): number {
  switch (operator) {
    case "+":
      return a + b;
    case "-":
      return a - b;
    case "*":
      return a * b;
    default:
      if (b === 0) throw new Error("division by zero");
      return Math.trunc(a / b);
  }
}

function evaluate(line: string): number {
  const stack: number[] = [];
  for (const token of line.split(/\s+/).filter((t) => t !== "")) {
    if (/^-?\d+$/.test(token)) {
      stack.push(Number(token));
    } else if (/^[-+*/]$/.test(token)) {
      const b = stack.pop();
      const a = stack.pop();
      if (a === undefined || b === undefined) throw new Error("missing operand");
      stack.push(apply(token, a, b));
    } else {
      throw new Error(`bad token ${token}`);
    }
  }
  if (stack.length !== 1) throw new Error(`${stack.length} values left`);
  return stack[0];
}

const lines = readFileSync(0, "utf8").split("\n");
if (lines.at(-1) === "") lines.pop();
for (const line of lines) {
  try {
    console.log(String(evaluate(line)));
  } catch (error) {
    console.log(`error: ${(error as Error).message}`);
  }
}
