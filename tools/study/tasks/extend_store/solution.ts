export function runCommands(commands: string[]): string[] {
  let store = new Map<string, string>();
  let saved: Map<string, string>[] = [];
  const answers: string[] = [];
  for (const command of commands) {
    const [verb, name, value] = command.split(" ");
    switch (verb) {
      case "SET":
        store.set(name, value);
        break;
      case "UNSET":
        store.delete(name);
        break;
      case "GET":
        answers.push(store.get(name) ?? "NULL");
        break;
      case "COUNT":
        answers.push(String([...store.values()].filter((v) => v === name).length));
        break;
      case "BEGIN":
        saved.push(new Map(store));
        break;
      case "ROLLBACK":
      case "COMMIT": {
        const before = saved.pop();
        if (!before) answers.push("NO TRANSACTION");
        else if (verb === "ROLLBACK") store = before;
        else saved = [];
        break;
      }
      default:
        throw new Error(`unknown command: ${command}`);
    }
  }
  return answers;
}
