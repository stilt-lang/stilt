export type Line = { name: string; count: number };

export type Product = { price: number; left: number };

/** Throws an Error with the message as its text. */
export function checkout(basket: Line[], shelf: Map<string, Product>, coupon: string | null): number {
  if (basket.length === 0) throw new Error("empty basket");
  const asked = new Map<string, number>();
  let total = 0;
  for (const { name, count } of basket) {
    const product = shelf.get(name);
    if (!product) throw new Error(`unknown product: ${name}`);
    if (count < 1) throw new Error(`bad count: ${name}`);
    const taken = (asked.get(name) ?? 0) + count;
    if (taken > product.left) throw new Error(`out of stock: ${name}`);
    asked.set(name, taken);
    total += count * product.price;
  }
  switch (coupon) {
    case null:
      return total;
    case "HALF":
      return Math.floor(total / 2);
    case "TEN":
      return Math.max(total - 1000, 0);
    default:
      throw new Error(`unknown coupon: ${coupon}`);
  }
}
