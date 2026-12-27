export function fewestCoins(coins: number[], amount: number): number | null {
  const fewest: (number | null)[] = [0];
  for (let total = 1; total <= amount; total++) {
    let best: number | null = null;
    for (const coin of coins) {
      const before = coin <= total ? fewest[total - coin] : null;
      if (before !== null && (best === null || before + 1 < best)) best = before + 1;
    }
    fewest.push(best);
  }
  return fewest[amount];
}
