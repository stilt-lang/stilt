export function matches(pattern: string, name: string): boolean {
  let ends = [true, ...Array<boolean>(name.length).fill(false)];
  for (const p of pattern) {
    const next = [p === "*" && ends[0]];
    for (let i = 0; i < name.length; i++) {
      next.push(p === "*" ? next[i] || ends[i + 1] : ends[i] && (p === "?" || p === name[i]));
    }
    ends = next;
  }
  return ends[name.length];
}
