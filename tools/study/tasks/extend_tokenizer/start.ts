export type Token =
  | { kind: "Number"; value: number }
  | { kind: "Name"; name: string }
  | { kind: "Symbol"; symbol: string }
  | { kind: "Text"; text: string };

/** Throws an Error with the message as its text. */
export function tokenize(source: string): Token[] {
  const tokens: Token[] = [];
  const pattern = /\s+|([0-9]+)|([A-Za-z][A-Za-z0-9]*)|(.)/gsu;
  for (const [, number, name, symbol] of source.matchAll(pattern)) {
    if (number !== undefined) {
      tokens.push({ kind: "Number", value: Number(number) });
    } else if (name !== undefined) {
      tokens.push({ kind: "Name", name });
    } else if (symbol !== undefined) {
      tokens.push({ kind: "Symbol", symbol });
    }
  }
  return tokens;
}
