export function shortestPath(grid: string[]): number | null {
  const row = grid.findIndex((line) => line.includes("S"));
  const start: [number, number] = [row, grid[row].indexOf("S")];
  const seen = new Set([start.join()]);
  let frontier = [start];
  for (let steps = 0; frontier.length > 0; steps++) {
    if (frontier.some(([r, c]) => grid[r][c] === "E")) return steps;
    const next: [number, number][] = [];
    for (const [r, c] of frontier) {
      const around: [number, number][] = [[r - 1, c], [r + 1, c], [r, c - 1], [r, c + 1]];
      for (const place of around) {
        const cell = grid[place[0]]?.[place[1]] ?? "#";
        if (cell !== "#" && !seen.has(place.join())) {
          seen.add(place.join());
          next.push(place);
        }
      }
    }
    frontier = next;
  }
  return null;
}
