def first_at_least(sorted: list[int], least: int) -> int | None:
    low, high = 0, len(sorted) - 1
    while low < high:
        middle = (low + high) // 2
        if sorted[middle] == least:
            return middle
        if sorted[middle] < least:
            low = middle + 1
        else:
            high = middle - 1
    return low if low < len(sorted) else None
