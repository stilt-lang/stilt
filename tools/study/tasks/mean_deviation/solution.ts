function mean(samples: number[]): number {
  return samples.length === 0 ? 0 : samples.reduce((sum, x) => sum + x, 0) / samples.length;
}

export function meanDeviation(samples: number[]): number {
  const middle = mean(samples);
  return mean(samples.map((x) => Math.abs(x - middle)));
}
