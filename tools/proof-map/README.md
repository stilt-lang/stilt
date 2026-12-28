# Proof map

Reads the compiled Lean model of [`formal/`](../../formal/) and writes what the site's proof map, `/design/proof-map/`, shows of it, so that the names, statements and counts of that page are the compiled model's. The citations, and the gaps that they leave, are what the model's authors write in doc comments: the tool checks that each names a paragraph, and can't check what it means. `just proof-map` builds and runs it, and `just formal` runs it after the model's build.

It is a Lake package of its own that requires the model by path, so it reads the model's build without changing it. Its executable imports the module `Stilt` and writes `target/proof-map/map.json`:

| Part | What it holds |
| --- | --- |
| `decls` | Every declaration written in a file of the model, with its kind, module and line, the declarations its statement and its proof use (read through the ones the elaborator makes, a constructor standing for its type and a projection for its structure), the paragraphs of the [Reference](../../reference/) its doc cites, whether the proof of `soundness` rests on it or only a check that the proof doesn't use does, and for the theorems it reaches, the statement as Lean prints it |
| `accepted`, `promises` | The fields of `Program.Accepted` and `Program.Promises`, each with its statement, for each check whether the proof of `soundness` uses it, and for each promise the lemmas that the proof gives it from |
| `chapters` | Each paragraph of the Reference with its status, its known gaps and, for one outside a proof, the reason, all below |
| `modules` | Each module with its doc and how many of its declarations the proof of `soundness` rests on |
| `problems` | A citation of no paragraph, a gap in a paragraph that nothing cites or that is given twice, a wrong entry of [`outside.txt`](outside.txt), or a declaration resting on `sorry` or on an axiom beyond `propext`, `Classical.choice` and `Quot.sound`; any of them fails the run |

## Statuses

A paragraph has the first of these that holds. The graph decides them all but the last:

| Status | The page's name | When |
| --- | --- | --- |
| `stated` | Stated by a theorem | A theorem that the proof of `soundness` rests on cites it, or a promise does |
| `used` | Used by the theorem | A definition that the proof rests on cites it, or a check that the proof uses |
| `checked` | Checked, no promise | Only a check that the proof never uses cites it, or what such a check alone is made of. Without that check, the theorem and its proof would be the same |
| `apart` | Modeled apart | Only declarations that `soundness` doesn't reach cite it |
| `described` | Described | Only a module's doc cites it |
| `none` | Not modeled | Nothing cites it |
| `outside` | Not for a proof | Nothing cites it, and [`outside.txt`](outside.txt) lists it: no theorem about programs could state it |

What the proof uses is found for the fields of `Program.Accepted` alone. A field of another structure, or a case of a definition, that the proof never uses still counts as used.

## Gaps

A citation covers its paragraph in part when its doc comment ends with a block that names the paragraph and says what is missing:

```lean
/-- A prelude name means the prelude's item in every checked module (program.contents).

Missing from program.contents: the list of the prelude's items, which is a parameter here. -/
```

The same doc comment must cite the paragraph, and the words after the colon are what the page shows. [`gaps.txt`](gaps.txt) holds the blocks that no doc comment has yet. A paragraph with no gap isn't known to be covered in full: nobody may have looked.

## Outside a proof

[`outside.txt`](outside.txt) lists the paragraphs that no theorem about programs could state, under the reason: what a command prints, what another program does, a limit, a rule for releases or documents, how an implementation is made. It is a judgment, so its rule is strict: a paragraph is in the list only when nothing it says is a rule on programs, on their text or on what the library gives. One that needs a part that the model lacks isn't, and counts as not modeled. An entry that a declaration cites fails the run, since one of the two is wrong.

## Files

| File | Holds |
| --- | --- |
| [`Main.lean`](Main.lean) | The executable: imports the model, gathers the map and writes it |
| [`ProofMap/Graph.lean`](ProofMap/Graph.lean), [`ProofMap/Collect.lean`](ProofMap/Collect.lean), [`ProofMap/Build.lean`](ProofMap/Build.lean) | The written declarations and what each uses, and the axioms each rests on |
| [`ProofMap/Theorem.lean`](ProofMap/Theorem.lean), [`ProofMap/Checks.lean`](ProofMap/Checks.lean) | The fields of `Accepted` and `Promises`, the lemmas behind each promise, and the checks that the proof uses |
| [`ProofMap/Reference.lean`](ProofMap/Reference.lean) | The paragraphs of the Reference, and the citations and gaps of them in docs |
| [`ProofMap/Status.lean`](ProofMap/Status.lean) | The status of each paragraph, and its gaps |
| [`gaps.txt`](gaps.txt) | The gaps that no doc comment names yet |
| [`ProofMap/Outside.lean`](ProofMap/Outside.lean), [`outside.txt`](outside.txt) | The paragraphs that no theorem could state, by reason |
| [`ProofMap/Output.lean`](ProofMap/Output.lean), [`ProofMap/Map.lean`](ProofMap/Map.lean) | The JSON and the problems |
| [`tables.py`](tables.py) | The Modules and Theorems tables of [`formal/README.md`](../../formal/README.md), written from `map.json` by `just proof-map`, and checked current by `just formal` |
| [`reached.py`](reached.py) | The check that a root of the model imports every file of it, without which Lean compiles nothing of the file; `just formal` runs it first |
