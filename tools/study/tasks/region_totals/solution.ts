export type Sale = { region: string; units: number; price: number };

export function regionTotals(sales: Sale[], least: number): Map<string, number> {
  const totals = new Map<string, number>();
  for (const { region, units, price } of sales) {
    totals.set(region, (totals.get(region) ?? 0) + units * price);
  }
  return new Map([...totals].filter(([, total]) => total >= least));
}
