export type Token =
  | { kind: "Number"; value: number }
  | { kind: "Name"; name: string }
  | { kind: "Symbol"; symbol: string }
  | { kind: "Text"; text: string };

const PATTERN =
  /\s+|#[^\n]*|([0-9]+)|([A-Za-z][A-Za-z0-9]*)|"((?:\\["\\]|\\(?!["\\])|[^"\\])*)"|([<>=!]=|.)/gsu;

/** Throws an Error with the message as its text. */
export function tokenize(source: string): Token[] {
  const tokens: Token[] = [];
  for (const [, number, name, text, symbol] of source.matchAll(PATTERN)) {
    if (number !== undefined) {
      tokens.push({ kind: "Number", value: Number(number) });
    } else if (name !== undefined) {
      tokens.push({ kind: "Name", name });
    } else if (text !== undefined) {
      tokens.push({ kind: "Text", text: text.replace(/\\(["\\])/g, "$1") });
    } else if (symbol === '"') {
      throw new Error("unterminated text");
    } else if (symbol !== undefined) {
      tokens.push({ kind: "Symbol", symbol });
    }
  }
  return tokens;
}
