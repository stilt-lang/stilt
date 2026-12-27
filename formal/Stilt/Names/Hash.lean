import Stilt.Names.Sorted

/-!
# Content hashes

A package's content hash covers its manifest and the files of its modules: a line for each,
in the order of its path, with the digest of its bytes (packages.content-hash). A manifest
pins a package to one hash, and content with another is E0602 (packages.checked-content).

The digest, BLAKE3, is a function that this file takes as given, with one assumption stated
where it is used: that no two of the texts at hand share a digest, and that every digest is
written with the same number of digits, none of which is a line's end. Under it, two
packages with one content hash have the same files with the same bytes (`hash_injective`),
if no path holds a `\n`. The paragraph doesn't say that no path does, and the last example
gives two packages with one hash, one of which has a path with a `\n` in it.
-/

namespace Stilt.Names

/-- A file of a package: its path from the package's root, written with `/`, and its
bytes, as a text. -/
structure File where
  path : List Char
  bytes : List Char
  deriving DecidableEq, Repr

/-- The order of paths, by their characters. The order of UTF-8 bytes is that of the
characters they encode. -/
def File.before (a b : File) : Bool := decide (a.path ≤ b.path)

/-- The line of a file: its digest, two spaces, its path and a line's end. -/
def File.line (digest : List Char → List Char) (f : File) : List Char :=
  digest f.bytes ++ ' ' :: ' ' :: (f.path ++ ['\n'])

/-- The text whose digest is the content hash: the lines, in the order of the paths. -/
def hashed (digest : List Char → List Char) (files : List File) : List Char :=
  (files.mergeSort File.before).flatMap (File.line digest)

/-- The content hash of a package (packages.content-hash). -/
def contentHash (digest : List Char → List Char) (files : List File) : List Char :=
  'b' :: '3' :: ':' :: digest (hashed digest files)

/-- What this file assumes of the digest: the length of its texts, that they hold no line's
end, and that it is injective, which is what a cryptographic hash gives in practice and no
function of this kind has. -/
structure DigestOk (digest : List Char → List Char) (length : Nat) : Prop where
  size : ∀ t, (digest t).length = length
  injective : ∀ s t, digest s = digest t → s = t

/-- The hash doesn't depend on the order in which the files are listed: a package has one
file at a path. -/
theorem contentHash_order (digest : List Char → List Char) {a b : List File}
    (ha : (a.map (·.path)).Nodup) (h : a.Perm b) :
    contentHash digest a = contentHash digest b := by
  have : a.mergeSort File.before = b.mergeSort File.before :=
    sort_order (key := File.path) (le := fun x y => decide (x ≤ y))
      (fun x y => by simpa using List.le_total x y)
      (fun x y z => by simpa using List.le_trans)
      (fun x y h h' => List.le_antisymm (by simpa using h) (by simpa using h')) ha h
  simp [contentHash, hashed, this]

theorem split_newline {s t r r' : List Char} (hs : '\n' ∉ s) (ht : '\n' ∉ t)
    (h : s ++ '\n' :: r = t ++ '\n' :: r') : s = t ∧ r = r' := by
  induction s generalizing t with
  | nil => cases t with
    | nil => simpa using h
    | cons c t =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) ht
  | cons c s ih => cases t with
    | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
        exact absurd (h.1 ▸ List.mem_cons_self) hs
    | cons d t =>
        simp only [List.cons_append, List.cons.injEq] at h
        have := ih (fun m => hs (by simp [m])) (fun m => ht (by simp [m])) h.2
        exact ⟨by rw [h.1, this.1], this.2⟩

/-- The lines give back the files, when no path holds a line's end. -/
theorem lines_injective {digest : List Char → List Char} {n : Nat} (hd : DigestOk digest n) :
    ∀ {a b : List File}, (∀ f ∈ a, '\n' ∉ f.path) → (∀ f ∈ b, '\n' ∉ f.path) →
      a.flatMap (File.line digest) = b.flatMap (File.line digest) → a = b
  | [], [], _, _, _ => rfl
  | [], g :: b, _, _, h | g :: b, [], _, _, h => by
      simp [File.line] at h
  | f :: a, g :: b, ha, hb, h => by
      simp only [List.flatMap_cons, File.line, List.append_assoc, List.cons_append,
        List.nil_append] at h
      obtain ⟨hx, h⟩ := List.append_inj h (by rw [hd.size, hd.size])
      simp only [List.cons.injEq, true_and] at h
      obtain ⟨hp, h⟩ := split_newline (ha f (by simp)) (hb g (by simp)) h
      have := lines_injective hd (fun x hx => ha x (by simp [hx]))
        (fun x hx => hb x (by simp [hx])) h
      have hfg : f = g := by
        cases f; cases g
        simp only [File.mk.injEq]
        exact ⟨hp, hd.injective _ _ hx⟩
      rw [hfg, this]

/-- Two packages with one content hash have the same files with the same bytes, if no path
holds a line's end: a manifest's hash names one content (packages.content-hash). -/
theorem hash_injective {digest : List Char → List Char} {n : Nat} (hd : DigestOk digest n)
    {a b : List File} (ha : ∀ f ∈ a, '\n' ∉ f.path) (hb : ∀ f ∈ b, '\n' ∉ f.path)
    (h : contentHash digest a = contentHash digest b) : a.Perm b := by
  simp only [contentHash, List.cons.injEq, true_and] at h
  have := lines_injective hd
    (fun f hf => ha f ((List.mergeSort_perm a _).mem_iff.mp hf))
    (fun f hf => hb f ((List.mergeSort_perm b _).mem_iff.mp hf)) (hd.injective _ _ h)
  exact (List.mergeSort_perm a _).symm.trans (this ▸ List.mergeSort_perm b _)

/-- What a command does with a package that it reads: it builds it only with the hash that
every manifest gives it, and anything else is E0602 (packages.checked-content). -/
def accepts (digest : List Char → List Char) (pins : List (List Char)) (files : List File) :
    Bool :=
  pins.all fun p => p = contentHash digest files

/-- Two manifests that give one version two hashes accept no content for it
(packages.checked-content). -/
theorem two_hashes {digest : List Char → List Char} {pins : List (List Char)}
    {p q : List Char} (hp : p ∈ pins) (hq : q ∈ pins) (h : p ≠ q) (files : List File) :
    accepts digest pins files = false := by
  refine Bool.eq_false_iff.mpr fun e => h ?_
  simp only [accepts, List.all_eq_true, decide_eq_true_eq] at e
  rw [e p hp, e q hq]

/-- Content that a command builds from is the content that the hash was written for: a cache
or a network that gives other files is found out, however it was changed
(packages.checked-content). -/
theorem accepted_same {digest : List Char → List Char} {n : Nat} (hd : DigestOk digest n)
    {pins : List (List Char)} {a b : List File} (hp : contentHash digest a ∈ pins)
    (ha : ∀ f ∈ a, '\n' ∉ f.path) (hb : ∀ f ∈ b, '\n' ∉ f.path)
    (h : accepts digest pins b = true) : a.Perm b := by
  simp only [accepts, List.all_eq_true, decide_eq_true_eq] at h
  exact hash_injective hd ha hb (h _ hp)

/-! ## A path with a line's end -/

/-- A package of two files, and one of a single file whose path holds the first path, a
line's end, the second file's digest, two spaces and the second path. -/
def twoFiles (x y : List Char) : List File := [⟨"a.lt".toList, x⟩, ⟨"b.lt".toList, y⟩]

def oneFile (digest : List Char → List Char) (x y : List Char) : List File :=
  [⟨"a.lt\n".toList ++ digest y ++ "  b.lt".toList, x⟩]

/-- Whatever the digest, the two have one content hash. So `hash_injective` needs its
condition, which packages.content-hash doesn't state. -/
theorem hash_ambiguous (digest : List Char → List Char) (x y : List Char) :
    contentHash digest (twoFiles x y) = contentHash digest (oneFile digest x y) := by
  have h : (twoFiles x y).mergeSort File.before = twoFiles x y :=
    List.mergeSort_of_pairwise (by
      simp only [twoFiles, List.pairwise_cons, List.mem_singleton, forall_eq,
        List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true,
        File.before]
      exact decide_eq_true (by decide))
  simp only [contentHash, hashed, h]
  simp [twoFiles, oneFile, File.line]

end Stilt.Names
