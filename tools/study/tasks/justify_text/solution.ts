function spread(line: string[], width: number): string {
  const gaps = line.length - 1;
  if (gaps === 0) return line[0];
  const spaces = width - line.join("").length;
  const each = Math.floor(spaces / gaps);
  return line
    .map((word, i) => (i === gaps ? word : word + " ".repeat(each + (i < spaces % gaps ? 1 : 0))))
    .join("");
}

export function justify(text: string, width: number): string[] {
  const lines: string[] = [];
  let line: string[] = [];
  for (const word of text.split(/\s+/).filter((w) => w !== "")) {
    if ([...line, word].join(" ").length > width) {
      lines.push(spread(line, width));
      line = [];
    }
    line.push(word);
  }
  if (line.length > 0) lines.push(line.join(" "));
  return lines;
}
