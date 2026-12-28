def run_commands(commands: list[str]) -> list[str]:
    store: dict[str, str] = {}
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
            case _:
                raise ValueError(f"unknown command: {command}")
    return answers
