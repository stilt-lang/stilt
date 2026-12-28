def build_order(targets: list[tuple[str, list[str]]]) -> list[str]:
    """Raises ValueError, with the message as its text."""
    left = dict(targets)
    for needs in left.values():
        for need in needs:
            if need not in left:
                raise ValueError(f"unknown target: {need}")
    order: list[str] = []
    while left:
        ready = [name for name, needs in left.items() if not any(n in left for n in needs)]
        if not ready:
            raise ValueError("cycle")
        order.append(min(ready))
        del left[order[-1]]
    return order
