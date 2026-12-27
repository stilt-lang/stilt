def run_commands(commands: list[str]) -> list[str]:
    store: dict[str, str] = {}
    saved: list[dict[str, str]] = []
    answers: list[str] = []
    for command in commands:
        match command.split(" "):
            case ["SET", name, value]:
                store[name] = value
            case ["UNSET", name]:
                store.pop(name, None)
            case ["GET", name]:
                answers.append(store.get(name, "NULL"))
            case ["COUNT", value]:
                answers.append(str(list(store.values()).count(value)))
            case ["BEGIN"]:
                saved.append(dict(store))
            case ["ROLLBACK" | "COMMIT"] if not saved:
                answers.append("NO TRANSACTION")
            case ["ROLLBACK"]:
                store = saved.pop()
            case ["COMMIT"]:
                saved.clear()
            case _:
                raise ValueError(f"unknown command: {command}")
    return answers
