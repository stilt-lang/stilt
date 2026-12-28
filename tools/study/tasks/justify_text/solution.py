def spread(line: list[str], width: int) -> str:
    gaps = len(line) - 1
    if gaps == 0:
        return line[0]
    each, extra = divmod(width - sum(map(len, line)), gaps)
    words = [word + " " * (each + (i < extra)) for i, word in enumerate(line[:-1])]
    return "".join(words) + line[-1]


def justify(text: str, width: int) -> list[str]:
    lines: list[str] = []
    line: list[str] = []
    for word in text.split():
        if len(" ".join([*line, word])) > width:
            lines.append(spread(line, width))
            line = []
        line.append(word)
    return [*lines, " ".join(line)] if line else lines
