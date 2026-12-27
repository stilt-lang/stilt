def split_bill(total: int, weights: list[int]) -> list[int]:
    whole = sum(weights)
    shares = [total * w // whole for w in weights]
    left = total - sum(shares)
    for i in [i for i, w in enumerate(weights) if w > 0][:left]:
        shares[i] += 1
    return shares
