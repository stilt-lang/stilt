export type Player = { name: string; score: number; seconds: number };

export function leaderboard(players: Player[]): [number, string][] {
  const order = (a: Player, b: Player) => b.score - a.score || a.seconds - b.seconds;
  const ranked = [...players].sort((a, b) => order(a, b) || (a.name < b.name ? -1 : 1));
  return ranked.map((p) => [ranked.findIndex((q) => order(p, q) === 0) + 1, p.name]);
}
