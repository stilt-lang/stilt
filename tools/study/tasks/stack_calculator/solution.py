import re
import sys


def divide(a: int, b: int) -> int:
    if b == 0:
        raise ValueError("division by zero")
    size = abs(a) // abs(b)
    return size if (a < 0) == (b < 0) else -size


OPERATORS = {"+": int.__add__, "-": int.__sub__, "*": int.__mul__, "/": divide}


def evaluate(line: str) -> int:
    stack: list[int] = []
    for token in line.split():
        if token in OPERATORS:
            if len(stack) < 2:
                raise ValueError("missing operand")
            b, a = stack.pop(), stack.pop()
            stack.append(OPERATORS[token](a, b))
        elif re.fullmatch(r"-?[0-9]+", token):
            stack.append(int(token))
        else:
            raise ValueError(f"bad token {token}")
    if len(stack) != 1:
        raise ValueError(f"{len(stack)} values left")
    return stack[0]


for line in sys.stdin.read().splitlines():
    try:
        print(evaluate(line))
    except ValueError as error:
        print(f"error: {error}")
