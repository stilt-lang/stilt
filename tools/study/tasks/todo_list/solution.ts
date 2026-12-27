import { existsSync, readFileSync, writeFileSync } from "node:fs";

const PATH = "todo.txt";

function fail(why: string): never {
  console.error(why);
  process.exit(2);
}

function save(tasks: string[]): void {
  writeFileSync(PATH, tasks.map((task) => `${task}\n`).join(""));
}

const tasks = existsSync(PATH) ? readFileSync(PATH, "utf8").split("\n").filter((t) => t !== "") : [];
const [command, ...rest] = process.argv.slice(2);
if (command === "add" && rest.length === 1) {
  save([...tasks, `[ ] ${rest[0]}`]);
} else if (command === "done" && rest.length === 1) {
  const at = /^\d+$/.test(rest[0]) ? Number(rest[0]) - 1 : -1;
  if (at < 0 || at >= tasks.length) fail(`no task ${rest[0]}`);
  tasks[at] = `[x]${tasks[at].slice(3)}`;
  save(tasks);
} else if (command === "list" && rest.length === 0) {
  tasks.forEach((task, i) => console.log(`${i + 1}. ${task}`));
  console.log(`${tasks.filter((task) => task.startsWith("[ ]")).length} open`);
} else {
  fail("usage: todo add TEXT | done N | list");
}
