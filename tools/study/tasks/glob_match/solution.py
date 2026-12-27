def matches(pattern: str, name: str) -> bool:
    ends = [True] + [False] * len(name)
    for p in pattern:
        reached = [p == "*" and ends[0]]
        for i, c in enumerate(name):
            if p == "*":
                reached.append(reached[i] or ends[i + 1])
            else:
                reached.append(ends[i] and p in ("?", c))
        ends = reached
    return ends[-1]
