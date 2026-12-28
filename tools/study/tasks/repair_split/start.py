def split_bill(total: int, weights: list[int]) -> list[int]:
    whole = sum(weights)
    shares = [total * w // whole for w in weights]
    if sum(shares) < total:
        shares[0] += 1
    return shares
