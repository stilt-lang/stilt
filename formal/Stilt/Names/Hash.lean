import Stilt.Names.Sorted

/-!
# Content hashes

A package's content hash covers its manifest and the files of its modules: a line for each,
in the order of its path, with the digest of its bytes (packages.content-hash). A manifest
pins a package to one hash, and content with another is E0602 (packages.checked-content).

The digest, BLAKE3, is a function that this file takes as given. No digest of a fixed length
is injective on all texts, so the theorems assume what a cryptographic hash is trusted for,
and only of the texts at hand: the bytes of the files of the two packages and the two lists
of lines (`Faithful`). Under it, two packages with one content hash have the same files with
the same bytes (`hash_injective`), if no path holds a `\n`. The paragraph doesn't say that no
path does, and `hash_ambiguous` gives two packages with one hash, one of which has a path
with a `\n` in it.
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

/-- The digest tells some texts apart, and writes each at one length: no two of them
collide. -/
structure Faithful (digest : List Char → List Char) (texts : List (List Char)) : Prop where
  size : ∀ s ∈ texts, ∀ t ∈ texts, (digest s).length = (digest t).length
  injective : ∀ s ∈ texts, ∀ t ∈ texts, digest s = digest t → s = t

/-- The texts whose digests the content hashes of two packages take: the bytes of each file,
and the lines of each package. -/
def hashedTexts (digest : List Char → List Char) (a b : List File) : List (List Char) :=
  a.map (·.bytes) ++ b.map (·.bytes) ++ [hashed digest a, hashed digest b]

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
theorem lines_injective {digest : List Char → List Char} {texts : List (List Char)}
    (hd : Faithful digest texts) :
    ∀ {a b : List File}, (∀ f ∈ a, '\n' ∉ f.path) → (∀ f ∈ b, '\n' ∉ f.path) →
      (∀ f ∈ a, f.bytes ∈ texts) → (∀ f ∈ b, f.bytes ∈ texts) →
      a.flatMap (File.line digest) = b.flatMap (File.line digest) → a = b
  | [], [], _, _, _, _, _ => rfl
  | [], g :: b, _, _, _, _, h | g :: b, [], _, _, _, _, h => by
      simp [File.line] at h
  | f :: a, g :: b, ha, hb, ta, tb, h => by
      simp only [List.flatMap_cons, File.line, List.append_assoc, List.cons_append,
        List.nil_append] at h
      obtain ⟨hx, h⟩ := List.append_inj h (hd.size _ (ta f (by simp)) _ (tb g (by simp)))
      simp only [List.cons.injEq, true_and] at h
      obtain ⟨hp, h⟩ := split_newline (ha f (by simp)) (hb g (by simp)) h
      have := lines_injective hd (fun x hx => ha x (by simp [hx]))
        (fun x hx => hb x (by simp [hx])) (fun x hx => ta x (by simp [hx]))
        (fun x hx => tb x (by simp [hx])) h
      have hy := hd.injective _ (ta f (by simp)) _ (tb g (by simp)) hx
      have hfg : f = g := by
        cases f; cases g
        simp only [File.mk.injEq]
        exact ⟨hp, hy⟩
      rw [hfg, this]

/-- Two packages with one content hash have the same files with the same bytes, if no two of
the texts that the hashes digest collide and no path holds a line's end: a manifest's hash
names one content (packages.content-hash).

Missing from packages.content-hash: which files a package's modules are, and the digest's 64
hexadecimal digits. -/
theorem hash_injective {digest : List Char → List Char} {a b : List File}
    (hd : Faithful digest (hashedTexts digest a b))
    (ha : ∀ f ∈ a, '\n' ∉ f.path) (hb : ∀ f ∈ b, '\n' ∉ f.path)
    (h : contentHash digest a = contentHash digest b) : a.Perm b := by
  simp only [contentHash, List.cons.injEq, true_and] at h
  have bytes : ∀ f, f ∈ a ∨ f ∈ b → f.bytes ∈ hashedTexts digest a b := by
    intro f hf
    simp only [hashedTexts, List.mem_append, List.mem_map]
    exact .inl (hf.imp (fun h => ⟨f, h, rfl⟩) (fun h => ⟨f, h, rfl⟩))
  have ma : ∀ f, f ∈ a.mergeSort File.before → f ∈ a :=
    fun f => (List.mergeSort_perm a _).mem_iff.mp
  have mb : ∀ f, f ∈ b.mergeSort File.before → f ∈ b :=
    fun f => (List.mergeSort_perm b _).mem_iff.mp
  have := lines_injective hd (fun f hf => ha f (ma f hf)) (fun f hf => hb f (mb f hf))
    (fun f hf => bytes f (.inl (ma f hf))) (fun f hf => bytes f (.inr (mb f hf)))
    (hd.injective (hashed digest a) (by simp [hashedTexts]) (hashed digest b)
      (by simp [hashedTexts]) h)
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
or a network that gives other files is found out, however it was changed, unless it found a
collision (packages.checked-content).

Missing from packages.checked-content: where E0602 is reported. -/
theorem accepted_same {digest : List Char → List Char} {pins : List (List Char)}
    {a b : List File} (hd : Faithful digest (hashedTexts digest a b))
    (hp : contentHash digest a ∈ pins)
    (ha : ∀ f ∈ a, '\n' ∉ f.path) (hb : ∀ f ∈ b, '\n' ∉ f.path)
    (h : accepts digest pins b = true) : a.Perm b := by
  simp only [accepts, List.all_eq_true, decide_eq_true_eq] at h
  exact hash_injective hd ha hb (h _ hp)

/-! ## The assumption can be met -/

/-- A digest of one character, from the sum of a text's characters. -/
def bySum (t : List Char) : List Char := [Char.ofNat (97 + (t.map Char.toNat).sum % 5000)]

/-- A package of one file, and the package after a change to the file. -/
def written : List File := [⟨"a.lt".toList, "x".toList⟩]
def changed : List File := [⟨"a.lt".toList, "xy".toList⟩]

theorem hashed_one (digest : List Char → List Char) (f : File) :
    hashed digest [f] = f.line digest := by
  simp [hashed]

/-- No two texts of these two packages collide, under a digest with collisions. -/
theorem bySum_faithful : Faithful bySum (hashedTexts bySum written changed) := by
  rw [hashedTexts, written, changed, hashed_one, hashed_one]
  constructor <;> decide

/-- So the change shows in the hash, and a command that has the first package's hash refuses
the second. -/
example : contentHash bySum written ≠ contentHash bySum changed := fun h =>
  absurd ((hash_injective bySum_faithful (by decide) (by decide) h).mem_iff.mp
    (List.mem_singleton.mpr rfl)) (by decide)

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
