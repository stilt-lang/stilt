/** Throws an Error with the message as its text. */
export function buildOrder(targets: [string, string[]][]): string[] {
  const left = new Map(targets);
  for (const [, needs] of targets) {
    for (const need of needs) {
      if (!left.has(need)) throw new Error(`unknown target: ${need}`);
    }
  }
  const order: string[] = [];
  while (left.size > 0) {
    const ready = [...left].filter(([, needs]) => !needs.some((n) => left.has(n))).map(([name]) => name);
    if (ready.length === 0) throw new Error("cycle");
    ready.sort();
    order.push(ready[0]);
    left.delete(ready[0]);
  }
  return order;
}
