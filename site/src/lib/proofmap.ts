// The proof map: what `just proof-map` writes of the Lean model (tools/proof-map), read as the
// pages show it. The model is never described by hand here: every name, statement, citation and
// count comes from the compiled model, so the page can't drift from it.

import fs from "node:fs";
import path from "node:path";
import { place } from "./map";
import { ROOT } from "./repo";

/** Where `just proof-map` writes the map. */
export const MAP = path.join(ROOT, "target/proof-map/map.json");

/** A written declaration of the model. */
export interface Decl {
  /** Its name, without the namespace `Stilt`. */
  n: string;
  /** Its kind: theorem, def, structure, inductive, instance, opaque. */
  k: string;
  /** Its module, and its file in the repository and line there. */
  m: string;
  f: string;
  l: number;
  /** The declarations its statement uses and its proof or body uses, as indexes. */
  s: number[];
  b: number[];
  /** The paragraphs of the Reference its doc cites. */
  c: string[];
  /** Whether the proof of `soundness` rests on it. */
  r: boolean;
  /** Whether only a check that the proof doesn't use rests on it. */
  w?: boolean;
  d?: string;
  /** Its statement as Lean prints it, for the theorems `soundness` reaches. */
  t?: string;
  a?: string[];
}

/** A field of `Program.Accepted` or `Program.Promises`. */
export interface Field {
  n: string;
  t: string;
  c: string[];
  /** Whether the proof of `soundness` uses it: a check that it doesn't use promises nothing. */
  u: boolean;
  from: number[];
  d?: string;
}

/** How much the model says of a paragraph, the most first (tools/proof-map/README.md). */
export const statuses = ["stated", "used", "checked", "apart", "described", "none", "outside"] as const;
export type Status = (typeof statuses)[number];

/** The name of each status, as the page writes it. */
export const labels: Record<Status, string> = {
  stated: "Stated by a theorem",
  used: "Used by the theorem",
  checked: "Checked, no promise",
  apart: "Modeled apart",
  described: "Described",
  none: "Not modeled",
  outside: "Not for a proof",
};

export interface Paragraph {
  id: string;
  text: string;
  by: number[];
  status: Status;
  /** What the declarations that cite it leave out, in words, where that is known. */
  missing?: string[];
  /** Why no theorem about programs could state it (tools/proof-map/outside.txt). */
  why?: string;
}

export interface Chapter {
  file: string;
  title: string;
  paragraphs: Paragraph[];
}

export interface Module {
  n: string;
  f: string;
  decls: number;
  /** How many of them the proof of `soundness` rests on, and how many only an unused check. */
  r: number;
  w: number;
  d?: string;
}

export interface ProofMap {
  decls: Decl[];
  soundness: number;
  accepted: Field[];
  promises: Field[];
  chapters: Chapter[];
  modules: Module[];
  problems: string[];
}

let loaded: ProofMap | null | undefined;

/** The map, or null when `just proof-map` hasn't written it. */
export function proofMap(): ProofMap | null {
  if (loaded === undefined) loaded = fs.existsSync(MAP) ? JSON.parse(fs.readFileSync(MAP, "utf8")) : null;
  return loaded ?? null;
}

/** The page of a paragraph of the Reference. */
export function paragraphHref(map: ProofMap, id: string): string {
  const chapter = map.chapters.find((c) => c.paragraphs.some((p) => p.id === id));
  return chapter ? `${place(`reference/${chapter.file}`) ?? "/reference/"}#${id}` : "/reference/";
}

/** The source page of a declaration, at its line. */
export function sourceHref(d: { f: string; l?: number }): string {
  return `${place(d.f) ?? `/source/${d.f}`}${d.l ? `#L${d.l}` : ""}`;
}

/** The chapters whose subject is what programs mean, which the model sets out to cover, and
 * the others: the text of programs, the tools and the builds. */
export function meaningChapters(map: ProofMap): { meaning: Chapter[]; outside: Chapter[] } {
  const number = (c: Chapter) => Number.parseInt(c.file, 10);
  const meaning = map.chapters.filter((c) => number(c) >= 4 && number(c) <= 17);
  return { meaning, outside: map.chapters.filter((c) => !meaning.includes(c)) };
}

/** The counts of a chapter's paragraphs by status. */
export function counts(paragraphs: Paragraph[]): Record<Status, number> {
  const out = Object.fromEntries(statuses.map((s) => [s, 0])) as Record<Status, number>;
  for (const p of paragraphs) out[p.status]++;
  return out;
}

/** The paragraphs that a declaration of the model cites, in whole or in part. */
export const modeled = (paragraphs: Paragraph[]): Paragraph[] =>
  paragraphs.filter((p) => p.by.length > 0);

/** The paragraphs that a theorem about programs could state. */
export const statable = (paragraphs: Paragraph[]): Paragraph[] =>
  paragraphs.filter((p) => p.status !== "outside");

/** The modules that the proof of `soundness` doesn't rest on, by what they hold: checks that it
 * doesn't use; counterexamples, which show that a check is needed; examples, which run programs;
 * and the calculi and results modeled apart. */
export function beside(map: ProofMap): { title: string; about: string; modules: Module[] }[] {
  const outside = map.modules.filter((m) => m.r === 0);
  const unused = outside.filter((m) => m.w > 0);
  const apart = outside.filter((m) => m.w === 0);
  const under = (prefix: string) => apart.filter((m) => m.n === prefix || m.n.startsWith(`${prefix}.`));
  const counter = under("Counterexamples");
  const examples = [...under("Examples"), ...apart.filter((m) => m.n.endsWith(".Examples"))];
  const rest = apart.filter((m) => !counter.includes(m) && !examples.includes(m));
  return [
    { title: "Checks with no promise", about: "What `Program.Accepted` asks and the proof never uses. Without these checks, the theorem and its proof would be the same.", modules: unused },
    { title: "Modeled apart", about: "Calculi and theorems of their own, each about a part of the language or of its tools. `soundness` rests on none of them.", modules: rest },
    { title: "Counterexamples", about: "Programs that a check rejects, run without the check, showing that each check is needed.", modules: counter },
    { title: "Examples", about: "Programs the model runs and checks by evaluation.", modules: examples },
  ];
}

/** The files of the model's modules, which get source pages. */
export function modelFiles(): string[] {
  return proofMap()?.modules.map((m) => m.f) ?? [];
}

/** A part of the model: the modules under one name below `Stilt`, as `Moves` or `Syntax`. */
export interface Part {
  name: string;
  decls: number;
  reached: number;
  modules: string[];
}

/** The part a module belongs to. */
export const partOf = (module: string): string => module.split(".")[0];

/** The parts of the model and the uses between them: how many declarations of one use one of
 * the other, by statement or proof. */
export function territory(map: ProofMap): { parts: Part[]; uses: [number, number, number][] } {
  const index = new Map<string, number>();
  const parts: Part[] = [];
  for (const m of map.modules) {
    const name = partOf(m.n);
    if (!index.has(name)) { index.set(name, parts.length); parts.push({ name, decls: 0, reached: 0, modules: [] }); }
    const p = parts[index.get(name)!];
    p.decls += m.decls;
    p.reached += m.r;
    p.modules.push(m.n);
  }
  const weight = new Map<string, number>();
  for (const d of map.decls) {
    const from = index.get(partOf(d.m))!;
    for (const j of new Set([...d.s, ...d.b])) {
      const to = index.get(partOf(map.decls[j].m))!;
      if (to !== from) weight.set(`${from},${to}`, (weight.get(`${from},${to}`) ?? 0) + 1);
    }
  }
  const uses = [...weight].map(([k, w]) => { const [a, b] = k.split(",").map(Number); return [a, b, w] as [number, number, number]; });
  return { parts, uses };
}
