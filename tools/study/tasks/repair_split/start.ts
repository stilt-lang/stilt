export function splitBill(total: number, weights: number[]): number[] {
  const sum = (xs: number[]) => xs.reduce((a, b) => a + b, 0);
  const whole = sum(weights);
  const shares = weights.map((w) => Math.floor((total * w) / whole));
  if (sum(shares) < total) shares[0] += 1;
  return shares;
}
