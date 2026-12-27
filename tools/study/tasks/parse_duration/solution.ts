/** Throws an Error with the message as its text. */
export function parseDuration(text: string): number {
  if (text === "") throw new Error("empty duration");
  const found = /^(?:(\d+)d)?(?:(\d+)h)?(?:(\d+)m)?(?:(\d+)s)?$/.exec(text);
  if (!found) throw new Error(`bad duration: ${text}`);
  const [d, h, m, s] = found.slice(1).map((count) => Number(count ?? 0));
  return d * 86400 + h * 3600 + m * 60 + s;
}
