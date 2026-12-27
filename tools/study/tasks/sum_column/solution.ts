import { readFileSync } from "node:fs";

const name = process.argv[2];
const [header, ...rows] = readFileSync(0, "utf8").trimEnd().split("\n").map((line) => line.split(","));
const at = header.indexOf(name);
if (at < 0) {
  console.error(`no column: ${name}`);
  process.exit(1);
}
console.log(rows.reduce((sum, row) => sum + Number(row[at]), 0));
