from collections import defaultdict
from dataclasses import dataclass


@dataclass(frozen=True)
class Sale:
    region: str
    units: int
    price: int


def region_totals(sales: list[Sale], least: int) -> dict[str, int]:
    totals: defaultdict[str, int] = defaultdict(int)
    for sale in sales:
        totals[sale.region] += sale.units * sale.price
    return {region: total for region, total in totals.items() if total >= least}
