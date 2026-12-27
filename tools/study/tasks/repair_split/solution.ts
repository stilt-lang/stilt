export function splitBill(total: number, weights: number[]): number[] {
  const sum = (xs: number[]) => xs.reduce((a, b) => a + b, 0);
  const whole = sum(weights);
  const shares = weights.map((w) => Math.floor((total * w) / whole));
  let left = total - sum(shares);
  weights.forEach((w, i) => {
    if (left > 0 && w > 0) {
      shares[i] += 1;
      left -= 1;
    }
  });
  return shares;
}
