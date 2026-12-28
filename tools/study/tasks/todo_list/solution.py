import sys
from pathlib import Path

PATH = Path("todo.txt")


def fail(why: str) -> None:
    print(why, file=sys.stderr)
    sys.exit(2)


def main() -> None:
    tasks = PATH.read_text().splitlines() if PATH.exists() else []
    match sys.argv[1:]:
        case ["add", text]:
            tasks.append(f"[ ] {text}")
        case ["done", number]:
            if not (number.isdecimal() and 1 <= int(number) <= len(tasks)):
                fail(f"no task {number}")
            at = int(number) - 1
            tasks[at] = "[x]" + tasks[at][3:]
        case ["list"]:
            for number, task in enumerate(tasks, 1):
                print(f"{number}. {task}")
            print(f"{sum(task.startswith('[ ]') for task in tasks)} open")
            return
        case _:
            fail("usage: todo add TEXT | done N | list")
    PATH.write_text("".join(f"{task}\n" for task in tasks))


main()
