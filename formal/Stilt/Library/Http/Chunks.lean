import Stilt.Library.Http.Messages

/-!
# Bodies in chunks

`read_body` of a message whose `Transfer-Encoding` is `chunked` gives the bytes of its chunks,
one after another (std.http-messages).
-/

namespace Stilt.Library.Http

variable {N : Natives}

theorem hexDigit_small {b d : Nat} (h : hexDigit b = some d) : d < 16 := by
  unfold hexDigit at h
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  split at h
  · cases h; omega
  · cases h

/-- The number that digits write, after the number `a`. -/
def fromDigits (a : Nat) (digits : List Nat) : Nat := digits.foldl (fun n d => n * 16 + d) a

theorem fromDigits_ge (digits : List Nat) (a : Nat) : a ≤ fromDigits a digits := by
  induction digits generalizing a with
  | nil => exact Nat.le_refl _
  | cons d digits ih => exact Nat.le_trans (by omega) (ih (a * 16 + d))

/-- A size is one or more hexadecimal digits, in either case and with any zeros before them, and
is the number that they write (std.http-messages). A number from 2^63 isn't read: no connection
has that many bytes, so the chunk isn't one either way. -/
theorem hexNumber_iff {t : Text} {n : Nat} : hexNumber t = some n ↔
    t ≠ [] ∧ n < 2 ^ 63 ∧ ∃ digits, t.map hexDigit = digits.map some ∧ n = fromDigits 0 digits := by
  have key : ∀ (t : Text) (a : Nat), a < 2 ^ 63 →
      (t.foldlM (fun n b => (hexDigit b).bind fun d =>
        if n ≥ 2 ^ 59 then none else some (n * 16 + d)) a = some n ↔
      n < 2 ^ 63 ∧ ∃ digits, t.map hexDigit = digits.map some ∧ n = fromDigits a digits) := by
    intro t
    induction t with
    | nil =>
      intro a ha
      constructor
      · intro h; cases h; exact ⟨ha, [], rfl, rfl⟩
      · rintro ⟨_, digits, h, rfl⟩
        cases digits with
        | nil => rfl
        | cons => cases h
    | cons b t ih =>
      intro a ha
      rw [List.foldlM_cons]
      cases hb : hexDigit b with
      | none =>
        refine ⟨fun h => (by cases h), ?_⟩
        rintro ⟨_, digits, h, _⟩
        rw [List.map_cons, hb] at h
        cases digits <;> cases h
      | some d =>
        have hd := hexDigit_small hb
        by_cases hs : a ≥ 2 ^ 59
        · rw [Option.bind_some, ite_eq_left hs]
          refine ⟨fun h => (by cases h), ?_⟩
          rintro ⟨hn, digits, h, rfl⟩
          rw [List.map_cons, hb] at h
          cases digits with
          | nil => cases h
          | cons e digits =>
            have : a * 16 + e ≤ fromDigits a (e :: digits) := fromDigits_ge digits _
            omega
        · rw [Option.bind_some, ite_eq_right hs]
          refine (ih (a * 16 + d) (by omega)).trans ?_
          constructor
          · rintro ⟨hn, digits, h, rfl⟩
            exact ⟨hn, d :: digits, by rw [List.map_cons, hb, h]; rfl, rfl⟩
          · rintro ⟨hn, digits, h, rfl⟩
            rw [List.map_cons, hb] at h
            cases digits with
            | nil => cases h
            | cons e digits =>
              obtain ⟨he, ht⟩ := List.cons.inj h
              cases he
              exact ⟨hn, digits, ht, rfl⟩
  unfold hexNumber
  by_cases ht : t = []
  · rw [ite_eq_left ht]; exact ⟨fun h => (by cases h), fun h => absurd ht h.1⟩
  · rw [ite_eq_right ht, key t 0 (by decide)]
    exact ⟨fun h => ⟨ht, h⟩, fun h => h.2⟩

theorem hexNumber_digits {t : Text} {n : Nat} (h : hexNumber t = some n) :
    t ≠ [] ∧ ∀ b ∈ t, hexDigit b ≠ none := by
  obtain ⟨ht, _, digits, hd, _⟩ := hexNumber_iff.1 h
  refine ⟨ht, fun b hb hn => ?_⟩
  have : none ∈ digits.map some := hd ▸ List.mem_map.2 ⟨b, hb, hn⟩
  simp at this

example : hexNumber (ascii "0000000000000005") = some 5 := by decide
example : hexNumber (ascii "00aF") = some 175 := by decide
example : hexNumber (ascii "7fffffffffffffff") = some (2 ^ 63 - 1) := by decide
example : hexNumber (ascii "8000000000000000") = none := by decide
example : hexNumber (ascii "+5") = none := by decide

/-- A chunk of a body: the digits of its size, what follows them on their line, which is
nothing or begins with a `;`, and its bytes. -/
structure Chunk where
  size : Text
  extension : Text
  bytes : List Nat

/-- A chunk as RFC 9112 writes it. -/
structure Chunk.Valid (N : Natives) (c : Chunk) : Prop where
  size : hexNumber c.size = some c.bytes.length
  extension : c.extension = [] ∨ ∃ e, c.extension = 59 :: e
  line : 10 ∉ c.extension
  valid : N.valid (c.size ++ c.extension)

def Chunk.text (c : Chunk) : List Nat := line (c.size ++ c.extension) ++ (c.bytes ++ line [])

theorem hexDigit_byte {b : Nat} (h : hexDigit b ≠ none) :
    b ≠ 10 ∧ b ≠ 59 ∧ whitespace b = false := by
  unfold hexDigit at h
  split at h
  · refine ⟨by omega, by omega, ?_⟩; simp [whitespace]; omega
  split at h
  · refine ⟨by omega, by omega, ?_⟩; simp [whitespace]; omega
  split at h
  · refine ⟨by omega, by omega, ?_⟩; simp [whitespace]; omega
  · exact absurd rfl h

theorem chunk_readLine {c : Chunk} (h : c.Valid N) (r : List Nat) :
    ∃ l, readLine N (line (c.size ++ c.extension) ++ r) = some (l, r) ∧
      trim (((splitOnce 59 l).map Prod.fst).getD l) = c.size := by
  have hd := (hexNumber_digits h.size).2
  refine ⟨c.size ++ c.extension, ?_, ?_⟩
  · rw [readLine_line, N.repair_valid _ h.valid]
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact (hexDigit_byte (hd _ hm)).1 rfl
    · exact h.line hm
  · have hs : 59 ∉ c.size := fun hm => (hexDigit_byte (hd _ hm)).2.1 rfl
    have ht : trim c.size = c.size := trim_of fun x hx => (hexDigit_byte (hd x hx)).2.2
    rcases h.extension with he | ⟨e, he⟩
    · rw [he, List.append_nil, splitOnce_none.2 hs]; exact ht
    · rw [he, splitOnce_some.2 ⟨rfl, hs⟩]; exact ht

theorem readChunks_chunks {cs : List Chunk} {last : Chunk} {trailers : Headers}
    (h : ∀ c ∈ cs, c.Valid N ∧ c.bytes ≠ []) (hl : last.Valid N) (h0 : last.bytes = [])
    (ht : ∀ x ∈ trailers, Writable N x) (rest : List Nat) {turns : Nat} (hn : cs.length < turns)
    (bytes : List Nat) :
    readChunks N turns bytes (cs.flatMap Chunk.text ++ (line (last.size ++ last.extension) ++
        ((trailers.flatMap fun h => line (headerText h)) ++ (line [] ++ rest)))) =
      .ok (N.repair (bytes ++ cs.flatMap Chunk.bytes), rest) := by
  induction cs generalizing turns bytes with
  | nil =>
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by simp at hn; omega⟩
    obtain ⟨l, h1, h2⟩ := chunk_readLine hl ((trailers.flatMap fun h => line (headerText h)) ++ (line [] ++ rest))
    have h3 := hl.size
    rw [h0] at h3
    rw [List.flatMap_nil, List.nil_append]
    unfold readChunks
    rw [h1]
    dsimp only
    rw [h2, h3]
    show (readHeaders N _ [] _).map _ = _
    rw [readHeaders_written ht _ (length_headers _ _)]
    simp [Except.map]
  | cons c cs ih =>
    obtain ⟨n, rfl⟩ : ∃ n, turns = n + 1 := ⟨turns - 1, by simp at hn; omega⟩
    obtain ⟨hc, hne⟩ := h c (by simp)
    have h3 := hc.size
    obtain ⟨k, hk⟩ : ∃ k, c.bytes.length = k + 1 :=
      ⟨c.bytes.length - 1, by have := List.length_pos_iff.2 hne; omega⟩
    have ih := ih (fun d hd => h d (by simp [hd])) (turns := n) (by simp at hn; omega)
      (bytes ++ c.bytes)
    generalize line (last.size ++ last.extension) ++
      ((trailers.flatMap fun h => line (headerText h)) ++ (line [] ++ rest)) = tail at ih ⊢
    have he : (c :: cs).flatMap Chunk.text ++ tail = line (c.size ++ c.extension) ++
        (c.bytes ++ (line [] ++ (cs.flatMap Chunk.text ++ tail))) := by
      simp [Chunk.text]
    obtain ⟨l, h1, h2⟩ := chunk_readLine hc (c.bytes ++ (line [] ++ (cs.flatMap Chunk.text ++ tail)))
    rw [he]
    unfold readChunks
    rw [h1]
    dsimp only
    rw [h2, h3]
    split
    · rename_i h; cases h
    · rename_i h; exact absurd (Option.some.inj h) (by omega)
    rename_i size _ h
    obtain rfl := Option.some.inj h
    rw [List.take_left, List.drop_left, ite_eq_right (by simp), readLine_line (by simp),
      N.repair_valid _ (N.valid_ascii _ fun _ h => by cases h)]
    dsimp only
    rw [ih]; simp

/-- A body in chunks is the bytes of its chunks, up to a chunk of size 0, after which the
trailing headers are read and dropped (std.http-messages). -/
theorem readBody_chunks {hs : Headers} {response : Bool}
    (hc : sameText ((headerOf hs (ascii "Transfer-Encoding")).getD []) (ascii "chunked") = true)
    {cs : List Chunk} {last : Chunk} {trailers : Headers} (h : ∀ c ∈ cs, c.Valid N ∧ c.bytes ≠ [])
    (hl : last.Valid N) (h0 : last.bytes = []) (ht : ∀ x ∈ trailers, Writable N x) (rest : List Nat) :
    readBody N (cs.flatMap Chunk.text ++ (line (last.size ++ last.extension) ++
        ((trailers.flatMap fun h => line (headerText h)) ++ (line [] ++ rest)))) hs response =
      .ok (N.repair (cs.flatMap Chunk.bytes), rest) := by
  unfold readBody
  rw [ite_eq_left hc, readChunks_chunks h hl h0 ht rest]
  · simp
  · have : cs.length ≤ (cs.flatMap Chunk.text).length := by
      clear h
      induction cs with
      | nil => simp
      | cons c cs ih => rw [List.flatMap_cons, List.length_append]; simp [Chunk.text, line] at ih ⊢; omega
    rw [List.length_append]; omega

/-! ## Answers -/

/-- `serve_one` on a connection that it accepted: the bytes that it writes, or the part for which it
raises `Message` before it writes any, when `write_response` refuses the response that `handle`
gives. A request that isn't HTTP/1.1 is answered with 400 and no body, without a call of
`handle` (std.http-server). -/
def serveOne {m : Type → Type} [Monad m] (N : Natives) (conn : List Nat)
    (handle : Request → m Response) : m (Except Part (List Nat)) :=
  let answer (r : Response) := writeResponse { r with headers := r.headers ++ [(ascii "Connection", ascii "close")] }
  match readRequest N conn with
  | .error _ => pure (answer ⟨400, [], []⟩)
  | .ok (request, _) => answer <$> handle request

/-- `handle` is called once for a request that reads, on it, and never for one that doesn't
(std.http-server). -/
theorem serveOne_calls {m : Type → Type} [Monad m] [LawfulMonad m] {conn : List Nat}
    {handle : Request → m Response} :
    (∀ r rest, readRequest N conn = .ok (r, rest) → serveOne N conn handle = (do
      let response ← handle r
      return writeResponse
        { response with headers := response.headers ++ [(ascii "Connection", ascii "close")] })) ∧
    (∀ part, readRequest N conn = .error part → serveOne N conn handle = pure (.ok (ascii
      "HTTP/1.1 400 Bad Request\r\nConnection: close\r\nContent-Length: 0\r\n\r\n"))) := by
  constructor
  · intro r rest h
    unfold serveOne; rw [h]
    dsimp only
    rw [map_eq_pure_bind]
  · intro part h
    unfold serveOne; rw [h]
    congr 1

end Stilt.Library.Http
