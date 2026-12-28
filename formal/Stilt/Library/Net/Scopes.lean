/-!
# Scoped network handles

`net.with_connection`, `net.with_listener`, `net.with_socket` and `Stream.closing` give a handle to
a callback and close it however the callback ends (std.net-scopes). A handle is a number, which is
never given to another handle (std.net), so this file follows the numbers alone: those that are
open, and those that were closed, once for each time that the system closed one.

A callback is any function from the number that it is given and the state that it starts in. It
ends in one of three ways, and leaves in its `inout` parameter whatever number it likes.
-/

namespace Stilt.Library.Net

/-- The handles of a program: the number of the next one, those that are open, and those that were
closed, the last first. -/
structure Handles where
  next : Nat
  opened : List Nat
  closed : List Nat
deriving DecidableEq, Repr

namespace Handles

/-- Opens a handle, and gives its number. -/
def opens (s : Handles) : Nat × Handles :=
  (s.next, { s with next := s.next + 1, opened := s.next :: s.opened })

/-- Closes the handle `n`. It does nothing to one that isn't open. -/
def close (s : Handles) (n : Nat) : Handles :=
  if n ∈ s.opened then { s with opened := s.opened.erase n, closed := n :: s.closed } else s

/-- No number is held twice, whether open or closed, and each was given. -/
structure Valid (s : Handles) : Prop where
  nodup : (s.opened ++ s.closed).Nodup
  given : ∀ n ∈ s.opened ++ s.closed, n < s.next

/-- A program starts with no handle. -/
def start : Handles := ⟨0, [], []⟩

theorem start_valid : start.Valid := ⟨by simp [start], by simp [start]⟩

/-- What code can do to the handles: open some, and close some by their numbers. -/
inductive Reaches (s : Handles) : Handles → Prop
  | refl : Reaches s s
  | opens {t : Handles} : Reaches s t → Reaches s t.opens.2
  | close {t : Handles} (n : Nat) : Reaches s t → Reaches s (t.close n)

theorem Reaches.trans {s t u : Handles} (h : Reaches s t) (h' : Reaches t u) : Reaches s u := by
  induction h' with
  | refl => exact h
  | opens _ ih => exact ih.opens
  | close n _ ih => exact ih.close n

theorem Valid.opens {s : Handles} (h : s.Valid) : s.opens.2.Valid := by
  constructor
  · have fresh : s.next ∉ s.opened ++ s.closed := fun hm => Nat.lt_irrefl _ (h.given _ hm)
    exact List.nodup_cons.2 ⟨fresh, h.nodup⟩
  · intro n hn
    rcases List.mem_cons.1 (show n ∈ s.next :: (s.opened ++ s.closed) from hn) with rfl | hn
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.given n hn)

/-- Closing moves a number from the open ones to the closed ones. -/
theorem close_perm {s : Handles} {n : Nat} (hn : n ∈ s.opened) :
    ((s.close n).opened ++ (s.close n).closed).Perm (s.opened ++ s.closed) := by
  simp only [close, ite_eq_left hn]
  exact List.perm_middle.trans ((List.perm_cons_erase hn).symm.append_right s.closed)

theorem close_next (s : Handles) (n : Nat) : (s.close n).next = s.next := by
  unfold close; split <;> rfl

theorem Valid.close {s : Handles} (h : s.Valid) (n : Nat) : (s.close n).Valid := by
  by_cases hn : n ∈ s.opened
  · have p := close_perm hn
    refine ⟨p.nodup_iff.2 h.nodup, fun m hm => ?_⟩
    rw [close_next]
    exact h.given m (p.mem_iff.1 hm)
  · simpa only [Handles.close, ite_eq_right hn] using h

theorem Reaches.valid {s t : Handles} (h : Reaches s t) (hs : s.Valid) : t.Valid := by
  induction h with
  | refl => exact hs
  | opens _ ih => exact ih.opens
  | close n _ ih => exact ih.close n

/-- A closed handle stays closed. -/
theorem Reaches.closed {s t : Handles} (h : Reaches s t) {n : Nat} (hn : n ∈ s.closed) :
    n ∈ t.closed := by
  induction h with
  | refl => exact hn
  | opens _ ih => exact ih
  | close m _ ih =>
    unfold Handles.close
    split
    · exact List.mem_cons_of_mem _ ih
    · exact ih

/-- A handle that was given stays given, open or closed. -/
theorem Reaches.held {s t : Handles} (h : Reaches s t) {n : Nat}
    (hn : n ∈ s.opened ++ s.closed) : n ∈ t.opened ++ t.closed := by
  induction h with
  | refl => exact hn
  | opens _ ih => exact List.mem_cons_of_mem _ ih
  | close m _ ih =>
    rename_i t _
    by_cases hm : m ∈ t.opened
    · exact (close_perm hm).mem_iff.2 ih
    · simpa only [Handles.close, ite_eq_right hm] using ih

/-- The handle `n` is closed for good: it isn't open, it was closed once, and the next handle has
another number. -/
def Gone (s : Handles) (n : Nat) : Prop :=
  n ∉ s.opened ∧ s.closed.count n = 1 ∧ s.opens.1 ≠ n

theorem Valid.gone {s : Handles} (h : s.Valid) {n : Nat} (hn : n ∈ s.closed) : s.Gone n := by
  have parts := List.nodup_append.1 h.nodup
  refine ⟨fun ho => parts.2.2 n ho n hn rfl, ?_, ?_⟩
  · have := List.nodup_iff_count.1 parts.2.1 n
    have := List.count_pos_iff.2 hn
    omega
  · exact Nat.ne_of_gt (h.given n (List.mem_append_right _ hn))

/-- After a close, a handle that was given is closed. -/
theorem close_closes {s : Handles} {n : Nat} (hn : n ∈ s.opened ++ s.closed) :
    n ∈ (s.close n).closed := by
  by_cases ho : n ∈ s.opened
  · simp [close, ho]
  · simpa [close, ho] using hn

/-- A close leaves the other handles as they are. -/
theorem close_others {s : Handles} {n m : Nat} (hm : m ≠ n) :
    m ∈ (s.close n).opened ↔ m ∈ s.opened := by
  unfold close
  split
  · exact List.mem_erase_of_ne hm
  · exact Iff.rfl

end Handles

/-- How a call ends: it returns, a raise passes through it, or a handler ends it without resuming
(handlers.call-that-handler-ends), with the handler's answer. -/
inductive Ending (T E A : Type) where
  | returned (value : T)
  | raised (error : E)
  | ended (answer : A)
deriving DecidableEq, Repr

variable {T E A : Type}

/-- A callback that takes a handle `inout`: from the handle's number, how it ends, the number that
its parameter then holds, and the handles that it leaves. -/
abbrev Callback (T E A : Type) := Nat → Handles → Ending T E A × Nat × Handles

/-- A callback changes the handles only by opening and closing some. -/
def Callback.Runs (f : Callback T E A) : Prop := ∀ n s, Handles.Reaches s (f n s).2.2

/-- `s.closing(f)` on the stream `n`. The stream that the caller holds keeps its number. -/
def closing (f : Callback T E A) (n : Nat) (s : Handles) : Ending T E A × Handles :=
  ((f n s).1, (f n s).2.2.close n)

/-- `net.with_connection` and its two siblings: `failure` is what opening raises, when it does,
and then `f` isn't called. -/
def opening (failure : Option E) (f : Callback T E A) (s : Handles) : Ending T E A × Handles :=
  match failure with
  | some e => (.raised e, s)
  | none => closing f s.opens.1 s.opens.2

/-- However `f` ends, `closing` ends as it does, and the stream is closed for good. It is closed
once, also when `f` closed it itself, and whatever `f` put in its parameter. Every other handle,
the one that `f` put there among them, is open exactly when `f` left it open (std.net-scopes).

Missing from std.net-scopes: the types and the effects of the functions, and which failures of the
system opening raises. -/
theorem closing_closes {f : Callback T E A} (hf : f.Runs) {n : Nat} {s : Handles} (hs : s.Valid)
    (hn : n ∈ s.opened ++ s.closed) :
    (closing f n s).1 = (f n s).1 ∧
    (∀ t, (closing f n s).2.Reaches t → t.Gone n) ∧
    ∀ m, m ≠ n → (m ∈ (closing f n s).2.opened ↔ m ∈ (f n s).2.2.opened) := by
  have reached : s.Reaches (closing f n s).2 := (hf n s).close n
  refine ⟨rfl, fun t ht => ?_, fun m hm => Handles.close_others hm⟩
  have hc : n ∈ (closing f n s).2.closed := Handles.close_closes ((hf n s).held hn)
  exact (ht.valid (reached.valid hs)).gone (ht.closed hc)

/-- When opening succeeds, the handle that the call opened is closed for good, however `f` ends,
and `f` was given a number that no handle had (std.net-scopes). -/
theorem opening_closes {f : Callback T E A} (hf : f.Runs) {s : Handles} (hs : s.Valid) :
    s.opens.1 ∉ s.opened ++ s.closed ∧
    (opening none f s).1 = (f s.opens.1 s.opens.2).1 ∧
    ∀ t, (opening none f s).2.Reaches t → t.Gone s.opens.1 := by
  have h := closing_closes hf hs.opens (n := s.opens.1)
    (List.mem_append_left _ List.mem_cons_self)
  exact ⟨fun hm => Nat.lt_irrefl _ (hs.given _ hm), h.1, h.2.1⟩

/-- A scope changes the handles only by opening and closing some, so one can stand in the callback
of another, and both close their handles. -/
theorem opening_runs (failure : Option E) {f : Callback T E A} (hf : f.Runs) (s : Handles) :
    s.Reaches (opening failure f s).2 := by
  cases failure with
  | some e => exact .refl
  | none => exact (Handles.Reaches.refl.opens.trans (hf _ _)).close _

/-- A callback that leaves open no handle of its own. -/
def Callback.Tidy (f : Callback T E A) : Prop :=
  ∀ n s, ∀ m ∈ (f n s).2.2.opened, m ∈ s.opened

/-- A server: for each connection, in turn, it accepts one and answers it in `closing`, and goes on
however the answer ended. -/
def serves : List (Callback T E A) → Handles → Handles
  | [], s => s
  | f :: fs, s => serves fs (closing f s.opens.1 s.opens.2).2

/-- After any number of connections whose answers raise, return or are ended, a server holds no
handle that it didn't hold before (std.http-server). -/
theorem serves_leaves_none {fs : List (Callback T E A)}
    (hf : ∀ f ∈ fs, f.Runs ∧ f.Tidy) {s : Handles} (hs : s.Valid) :
    ∀ m ∈ (serves fs s).opened, m ∈ s.opened := by
  induction fs generalizing s with
  | nil => exact fun m hm => hm
  | cons f fs ih =>
    intro m hm
    have ⟨runs, tidy⟩ := hf f List.mem_cons_self
    have hv : (closing f s.opens.1 s.opens.2).2.Valid :=
      ((runs _ _).close _).valid hs.opens
    have hm := ih (fun g hg => hf g (List.mem_cons_of_mem _ hg)) hv m hm
    have h := closing_closes runs hs.opens (n := s.opens.1)
      (List.mem_append_left _ List.mem_cons_self)
    have hne : m ≠ s.opens.1 := fun h' => (h.2.1 _ .refl).1 (h' ▸ hm)
    have := tidy _ _ m ((h.2.2 m hne).1 hm)
    exact (List.mem_cons.1 this).resolve_left hne

section Examples

/-- A callback that raises. -/
def raising : Callback Nat String Nat := fun n s => (.raised "inside", n, s)

/-- One that closes the stream itself. -/
def shutting : Callback Nat String Nat := fun n s => (.returned 7, n, s.close n)

/-- One that opens another handle, puts it in its parameter, and is then ended by a handler. -/
def replacing : Callback Nat String Nat := fun _ s => (.ended 1, s.opens.1, s.opens.2)

/-- What a server did before: it closed the connection only when the answer returned. -/
def leaking (f : Callback T E A) (n : Nat) (s : Handles) : Handles :=
  match f n s with
  | (.returned _, _, t) => t.close n
  | (_, _, t) => t

example : opening none raising .start = (.raised "inside", ⟨1, [], [0]⟩) := by decide
example : opening none shutting .start = (.returned 7, ⟨1, [], [0]⟩) := by decide
example : opening none replacing .start = (.ended 1, ⟨2, [1], [0]⟩) := by decide
example : opening (some "refused") raising .start = (.raised "refused", .start) := by decide
example : (leaking raising 0 Handles.start.opens.2).opened = [0] := by decide
example : (serves [raising, shutting, raising] .start).opened = [] := by decide

end Examples

end Stilt.Library.Net
