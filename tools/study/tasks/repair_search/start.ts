export function firstAtLeast(sorted: number[], least: number): number | null {
  let low = 0;
  let high = sorted.length - 1;
  while (low < high) {
    const middle = Math.floor((low + high) / 2);
    if (sorted[middle] === least) return middle;
    if (sorted[middle] < least) {
      low = middle + 1;
    } else {
      high = middle - 1;
    }
  }
  return low < sorted.length ? low : null;
}
