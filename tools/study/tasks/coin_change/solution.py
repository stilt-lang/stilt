def fewest_coins(coins: list[int], amount: int) -> int | None:
    fewest: list[int | None] = [0]
    for total in range(1, amount + 1):
        before = [fewest[total - c] for c in coins if c <= total]
        fewest.append(min((n + 1 for n in before if n is not None), default=None))
    return fewest[amount]
