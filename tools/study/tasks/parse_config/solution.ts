/** Throws an Error with the message as its text. */
export function parseConfig(text: string): Map<string, string> {
  const config = new Map<string, string>();
  let prefix = "";
  for (const [i, raw] of text.split("\n").entries()) {
    const line = raw.trim();
    const fail = (why: string) => new Error(`line ${i + 1}: ${why}`);
    if (line === "" || line.startsWith("#")) continue;
    if (line.startsWith("[") && line.endsWith("]")) {
      const name = line.slice(1, -1).trim();
      if (name === "") throw fail("empty name");
      prefix = `${name}.`;
      continue;
    }
    const equals = line.indexOf("=");
    if (equals < 0) throw fail("expected KEY = VALUE");
    const name = line.slice(0, equals).trim();
    if (name === "") throw fail("empty name");
    const key = prefix + name;
    if (config.has(key)) throw fail(`duplicate key ${key}`);
    config.set(key, line.slice(equals + 1).trim());
  }
  return config;
}
