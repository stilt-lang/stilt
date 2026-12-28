def shortest_path(grid: list[str]) -> int | None:
    cells = {(r, c): cell for r, row in enumerate(grid) for c, cell in enumerate(row)}
    start = next(place for place, cell in cells.items() if cell == "S")
    seen, frontier, steps = {start}, [start], 0
    while frontier:
        if any(cells[place] == "E" for place in frontier):
            return steps
        reached = []
        for r, c in frontier:
            for place in ((r - 1, c), (r + 1, c), (r, c - 1), (r, c + 1)):
                if cells.get(place, "#") != "#" and place not in seen:
                    seen.add(place)
                    reached.append(place)
        frontier, steps = reached, steps + 1
    return None
