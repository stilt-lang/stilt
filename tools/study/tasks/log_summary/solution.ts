import { readFileSync } from "node:fs";

const counts: Record<string, number> = { ERROR: 0, WARN: 0, INFO: 0, skipped: 0 };
let last: RegExpExecArray | null = null;
const lines = readFileSync(0, "utf8").split("\n");
if (lines.at(-1) === "") lines.pop();
for (const line of lines) {
  const entry = /^(\d\d:\d\d:\d\d) (ERROR|WARN|INFO) (.*)$/.exec(line);
  counts[entry ? entry[2] : "skipped"]++;
  if (entry?.[2] === "ERROR") last = entry;
}
for (const [name, count] of Object.entries(counts)) console.log(`${name}: ${count}`);
if (last) console.log(`last error: ${last[3]} (${last[1]})`);
