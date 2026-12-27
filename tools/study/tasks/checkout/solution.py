from collections import Counter
from dataclasses import dataclass


@dataclass(frozen=True)
class Line:
    name: str
    count: int


@dataclass(frozen=True)
class Product:
    price: int
    left: int


def checkout(basket: list[Line], shelf: dict[str, Product], coupon: str | None) -> int:
    """Raises ValueError, with the message as its text."""
    if not basket:
        raise ValueError("empty basket")
    asked: Counter[str] = Counter()
    for line in basket:
        if line.name not in shelf:
            raise ValueError(f"unknown product: {line.name}")
        if line.count < 1:
            raise ValueError(f"bad count: {line.name}")
        asked[line.name] += line.count
        if asked[line.name] > shelf[line.name].left:
            raise ValueError(f"out of stock: {line.name}")
    total = sum(shelf[name].price * count for name, count in asked.items())
    match coupon:
        case None:
            return total
        case "HALF":
            return total // 2
        case "TEN":
            return max(total - 1000, 0)
        case code:
            raise ValueError(f"unknown coupon: {code}")
