import Stilt.Recovery.Resolve

/-!
# Edits: all or none, in any order

An edit is an address, a hash and a new text, which is a part when it parses as one
(edits.new-text). `applyAll` is a command's edits: each is checked against the file as it is, and
either all apply or none does (edits.all-or-nothing).

- `applied_as_promised`: each part that a command edits is its edit's new part, the author's hash
  was the part's, and every part apart from them is as it was.
- `any_order`: the order of the edits on the command line changes nothing.
- `commands_commute`: two commands that edit parts that are apart give one file in either
  order, when neither edit gives a part the path of the other's. `renamed_onto` shows why the
  condition is there.
- `second_edit`: of two edits of one part from one hash, the second is refused with E0703 exactly
  when the first keeps the part's path and changes its hash. edits.concurrent-edits says that it
  always is. `renamed_first` and `same_text_first` are the two other cases.
-/

namespace Stilt.Recovery.Edits

/-- An edit. Its text is a part, or doesn't parse as one. -/
structure Edit where
  address : Addr
  hash : BitVec 16
  new : Option Node

/-- What an edit changes: a place, and what goes there. -/
def Edit.target (H : Hashing) (n : Node) (e : Edit) : Except Refusal (Place × Node) :=
  match resolve H n e.address e.hash, e.new with
  | .ok p, some m => .ok (p, m)
  | .ok _, none => .error .notItsPart
  | .error r, _ => .error r

/-- What the edits that aren't refused on their own change. -/
def targets (H : Hashing) (n : Node) (es : List Edit) : List (Place × Node) :=
  es.filterMap fun e => (e.target H n).toOption

instance (p q : Place) : Decidable (Apart p q) := inferInstanceAs (Decidable (_ ∧ _))

/-- No edit is refused: each has its part, and no two overlap (E0705), which is that neither
changes text of the other's part. -/
def Accepted (H : Hashing) (n : Node) (es : List Edit) : Prop :=
  (∀ e ∈ es, ∃ t, e.target H n = .ok t) ∧
    (targets H n es).Pairwise fun s t => Apart s.1 t.1

def putAll (n : Node) (ts : List (Place × Node)) : Node := ts.foldl (fun n t => n.put t.1 t.2) n

open Classical in
/-- **A command's edits** (edits.all-or-nothing): every one is checked against the file as it is,
and the file changes only when none is refused. -/
noncomputable def applyAll (H : Hashing) (n : Node) (es : List Edit) : Option Node :=
  if Accepted H n es then some (putAll n (targets H n es)) else none

/-! ## Several changes -/

theorem putAll_at_apart {q : Place} : ∀ {ts : List (Place × Node)} {n : Node},
    (∀ t ∈ ts, Apart t.1 q) → (putAll n ts).at q = n.at q
  | [], _, _ => rfl
  | t :: ts, n, h => by
    rw [show putAll n (t :: ts) = putAll (n.put t.1 t.2) ts from rfl,
      putAll_at_apart fun s hs => h s (List.mem_cons_of_mem _ hs)]
    exact at_put_apart _ (h t List.mem_cons_self)

theorem putAll_at {p : Place} {m : Node} : ∀ {ts : List (Place × Node)} {n : Node},
    ts.Pairwise (fun s t => Apart s.1 t.1) → (∀ t ∈ ts, ∃ old, n.at t.1 = some old) →
      (p, m) ∈ ts → (putAll n ts).at p = some m
  | t :: ts, n, h, hat, hm => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rw [show putAll n (t :: ts) = putAll (n.put t.1 t.2) ts from rfl]
    rcases List.mem_cons.1 hm with rfl | hm
    · rw [putAll_at_apart fun s hs => (h1 s hs).symm]
      obtain ⟨old, ho⟩ := hat _ List.mem_cons_self
      exact at_put_self ho m
    · refine putAll_at h2 (fun s hs => ?_) hm
      obtain ⟨old, ho⟩ := hat s (List.mem_cons_of_mem _ hs)
      exact ⟨old, by rw [at_put_apart _ (h1 s hs), ho]⟩

theorem putAll_perm {ts us : List (Place × Node)} (h : ts.Perm us) :
    ts.Pairwise (fun s t => Apart s.1 t.1) → ∀ n, putAll n ts = putAll n us := by
  induction h with
  | nil => intro _ _; rfl
  | cons t _ ih => intro hp n; exact ih (List.pairwise_cons.1 hp).2 _
  | swap s t l =>
    intro hp n
    have := (List.pairwise_cons.1 hp).1 s List.mem_cons_self
    simp only [putAll, List.foldl_cons]
    rw [put_comm _ _ this]
  | trans h1 _ ih1 ih2 =>
    intro hp n
    rw [ih1 hp n]
    exact ih2 ((h1.pairwise_iff fun h => h.symm).1 hp) n

/-! ## One command -/

/-- **If one edit is refused, none applies**, whatever the others are. -/
theorem none_applies {H : Hashing} {n : Node} {es : List Edit} {e : Edit} (he : e ∈ es) {r : Refusal}
    (h : e.target H n = .error r) : applyAll H n es = none := by
  refine ite_eq_right fun ha => ?_
  obtain ⟨t, ht⟩ := ha.1 e he
  rw [h] at ht
  cases ht

/-- Two edits of one part, or of a declaration and its body, or of a trait and its method, are
refused (E0705), so none of the command applies. -/
theorem overlap_refused {H : Hashing} {n : Node} {es : List Edit} {s t : Place × Node}
    (hs : [s, t].Sublist (targets H n es)) (h : ¬Apart s.1 t.1) : applyAll H n es = none := by
  refine ite_eq_right fun ha => h ?_
  simpa using ha.2.sublist hs

/-- **An edit gives the result that it promised**: in the edited file, its part is its new text,
the part that was there had the edit's path and hash, and a part apart from every edit is as it
was. -/
theorem applied_as_promised {H : Hashing} {n n' : Node} {es : List Edit}
    (h : applyAll H n es = some n') :
    (∀ e ∈ es, ∃ p m ns, e.new = some m ∧ n.at p = some (.group (some e.address) ns) ∧
      H.of (.group (some e.address) ns) = e.hash ∧ n'.at p = some m) ∧
    ∀ q, (∀ t ∈ targets H n es, Apart t.1 q) → n'.at q = n.at q := by
  unfold applyAll at h
  split at h
  · rename_i ha
    cases h
    have key : ∀ e ∈ es, ∃ p m ns, e.new = some m ∧ n.at p = some (.group (some e.address) ns) ∧
        H.of (.group (some e.address) ns) = e.hash ∧ (p, m) ∈ targets H n es := by
      intro e he
      obtain ⟨⟨p, m⟩, ht⟩ := ha.1 e he
      have hmem : (p, m) ∈ targets H n es := List.mem_filterMap.2 ⟨e, he, by rw [ht]; rfl⟩
      unfold Edit.target at ht
      split at ht <;> cases ht
      rename_i h1 h2
      obtain ⟨_, ns, h3, h4⟩ := at_of_resolve h1
      exact ⟨p, m, ns, h2, h3, h4, hmem⟩
    refine ⟨fun e he => ?_, fun q hq => putAll_at_apart hq⟩
    obtain ⟨p, m, ns, h1, h2, h3, h4⟩ := key e he
    refine ⟨p, m, ns, h1, h2, h3, putAll_at ha.2 (fun t ht => ?_) h4⟩
    obtain ⟨e', he', ht⟩ := List.mem_filterMap.1 ht
    obtain ⟨⟨p', m'⟩, hok⟩ := ha.1 e' he'
    rw [hok] at ht
    cases ht
    unfold Edit.target at hok
    split at hok <;> cases hok
    rename_i h5 _
    obtain ⟨_, ns', h6, _⟩ := at_of_resolve h5
    exact ⟨_, h6⟩
  · cases h

/-- **The order of a command's edits changes nothing.** -/
theorem any_order {H : Hashing} {n : Node} {es es' : List Edit} (h : es.Perm es') :
    applyAll H n es = applyAll H n es' := by
  have ht : (targets H n es).Perm (targets H n es') := h.filterMap _
  have ha : Accepted H n es ↔ Accepted H n es' := by
    refine and_congr ⟨fun h' e he => h' e (h.mem_iff.2 he), fun h' e he => h' e (h.mem_iff.1 he)⟩ ?_
    exact ht.pairwise_iff fun h => h.symm
  unfold applyAll
  by_cases hac : Accepted H n es
  · rw [ite_eq_left hac, ite_eq_left (ha.1 hac), putAll_perm ht hac.2]
  · rw [ite_eq_right hac, ite_eq_right fun h => hac (ha.2 h)]

/-! ## Two commands -/

/-- An edit of a part leaves what an address that is apart from it names, when the new part has no
part of that address. -/
theorem resolve_put {H : Hashing} {n : Node} {p q : Place} {old m : Node} {b : Addr} {k : BitVec 16}
    (hp : n.at p = some old) (hq : n.hits b = [q]) (hpq : Apart p q) (hm : m.hits b = []) :
    resolve H (n.put p m) b k = resolve H n b k := by
  obtain ⟨before, after, h1, h2⟩ := hits_put hp b
  have hold : old.hits b = [] := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
    have : p ++ r ∈ n.hits b := by
      rw [h1]
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨r, hr, rfl⟩))
    rw [hq, List.mem_singleton] at this
    exact hpq.1 ⟨r, this⟩
  have hhits : (n.put p m).hits b = [q] := by rw [h2, hm, ← hq, h1, hold]
  unfold resolve
  rw [hhits, hq]
  simp only [List.filter_cons, List.filter_nil, at_put_apart m hpq]

/-- **Two commands that edit different parts give one file in either order**, when each path
names one part, the parts are apart and neither edit's new text has a part of the other's path. -/
theorem commands_commute {H : Hashing} {n : Node} {p q : Place} {d e : Edit} {m k : Node}
    (hd : d.target H n = .ok (p, m)) (he : e.target H n = .ok (q, k)) (hpq : Apart p q)
    (h1 : n.hits d.address = [p]) (h2 : n.hits e.address = [q]) (hm : m.hits e.address = [])
    (hk : k.hits d.address = []) :
    e.target H (n.put p m) = .ok (q, k) ∧ d.target H (n.put q k) = .ok (p, m) ∧
      (n.put p m).put q k = (n.put q k).put p m := by
  have at_ : ∀ {e : Edit} {t}, e.target H n = .ok t → ∃ old, n.at t.1 = some old := by
    intro e t h
    unfold Edit.target at h
    split at h <;> cases h
    rename_i h _
    obtain ⟨_, ns, h, _⟩ := at_of_resolve h
    exact ⟨_, h⟩
  obtain ⟨o, ho⟩ := at_ hd
  obtain ⟨o', ho'⟩ := at_ he
  refine ⟨?_, ?_, put_comm _ _ hpq⟩
  · unfold Edit.target
    rw [resolve_put ho h2 hpq hm]
    exact he
  · unfold Edit.target
    rw [resolve_put ho' h1 hpq.symm hk]
    exact hd

/-- **The second of two edits of one part from one hash** (edits.concurrent-edits). The first
gives the part another text, which has one part of the address or none. The second is refused with
E0703 when the part keeps its path and changes its hash, with E0701 when it has another path, and
applies when it keeps both.

Missing from edits.concurrent-edits: the lock of the file. The model takes one command after the
other, as the paragraph says they are. -/
theorem second_edit {H : Hashing} {n : Node} {p : Place} {old m : Node} {a : Addr} {h : BitVec 16}
    (hp : n.at p = some old) (hits : n.hits a = [p]) (ho : old.hits a = [[]])
    (hm : m.hits a = [[]] ∨ m.hits a = []) :
    resolve H (n.put p m) a h =
      if m.hits a = [] then .error .noPart
      else if H.of m = h then .ok p else .error .stale := by
  obtain ⟨before, after, h1, h2⟩ := hits_put hp a
  rw [hits, ho] at h1
  have hlen := congrArg List.length h1
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hlen
  have hb : before = [] := List.length_eq_zero_iff.1 (by omega)
  have ha : after = [] := List.length_eq_zero_iff.1 (by omega)
  subst hb; subst ha
  rcases hm with hm | hm
  · have : (n.put p m).hits a = [p] := by rw [h2, hm]; simp
    unfold resolve
    rw [this, hm]
    simp only [List.filter_cons, List.filter_nil, at_put_self hp, Option.any_some]
    by_cases hh : H.of m = h <;> simp [hh]
  · have : (n.put p m).hits a = [] := by rw [h2, hm]; rfl
    unfold resolve
    rw [this, hm]
    simp

end Stilt.Recovery.Edits
