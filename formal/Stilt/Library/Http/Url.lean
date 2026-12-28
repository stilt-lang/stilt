import Stilt.Library.Http.Source

/-!
# The URLs that the client fetches

`parse_url` of `std.http` accepts the URLs that std.http-client describes, and no other
(`parseUrl_iff`). The text of a port is read by `str.to_u16`, a native, which is here the
function `toU16`.
-/

namespace Stilt.Library.Http

/-- `text.split_once(sep)`. -/
def splitText (sep : Text) : Text → Option (Text × Text)
  | [] => none
  | b :: r => if sep.isPrefixOf (b :: r) then some ([], (b :: r).drop sep.length)
    else (splitText sep r).map fun p => (b :: p.1, p.2)

/-- The authority and the target of a URL after its `://` and without its fragment. -/
def splitTarget (whole : Text) : Text × Text := match splitOnce 47 whole, splitOnce 63 whole with
  | some (a, p), some (b, q) => if a.length ≤ b.length then (a, 47 :: p) else (b, 47 :: 63 :: q)
  | none, some (b, q) => (b, 47 :: 63 :: q)
  | some (a, p), none => (a, 47 :: p)
  | none, none => (whole, [47])

section
variable (toU16 : Text → Option Nat)

/-- The host of an authority and the text of its port. -/
def splitHost (authority : Text) : Option (Text × Text) :=
  match authority with
  | 91 :: inner => match splitOnce 93 inner with
    | none => none
    | some (h, []) => some (h, [])
    | some (h, 58 :: port) => some (h, port)
    | some _ => none
  | _ => if authority.count 58 > 1 then none else some ((splitOnce 58 authority).getD (authority, []))

/-- `parse_url(url)`: the host, the port, the authority and the target, or `None` where the
source raises `Url(url)`. -/
def parseUrl (url : Text) : Option (Text × Nat × Text × Text) :=
  match splitText (ascii "://") url with
  | none => none
  | some (scheme, rest) =>
    if !sameText scheme (ascii "http") then none
    else
      let whole := ((splitOnce 35 rest).getD (rest, [])).1
      let (authority, target) := splitTarget whole
      if 64 ∈ authority then none
      else match splitHost authority with
        | none => none
        | some (host, portText) =>
          if host = [] then none
          else if portText = [] then some (host, 80, authority, target)
          else (toU16 portText).map fun port => (host, port, authority, target)

/-- An authority: a host, or an IPv6 address in brackets, and an optional `:` and port, 80 when
there is none. It holds no user before an `@`. -/
def Authority (authority host : Text) (port : Nat) : Prop :=
  64 ∉ authority ∧ host ≠ [] ∧ ∃ rest portText, (rest = [] ∧ portText = [] ∨ rest = 58 :: portText) ∧
    (authority = host ++ rest ∧ 58 ∉ host ∧ host.head? ≠ some 91 ∧ 58 ∉ portText ∨
      authority = 91 :: (host ++ 93 :: rest) ∧ 93 ∉ host) ∧
    (portText = [] ∧ port = 80 ∨ portText ≠ [] ∧ toU16 portText = some port)

/-- What follows the authority, and the target that it makes: `/` when it is empty, and a `/`
before it when it starts with a `?`. -/
def Target (tail target : Text) : Prop :=
  tail = [] ∧ target = [47] ∨ (∃ p, tail = 47 :: p) ∧ target = tail ∨
    (∃ q, tail = 63 :: q) ∧ target = 47 :: tail

/-- `http://`, its scheme in any case, then an authority, a target and a fragment. -/
def IsUrl (url host : Text) (port : Nat) (authority target : Text) : Prop :=
  ∃ scheme tail fragment, url = scheme ++ (ascii "://" ++ (authority ++ (tail ++ fragment))) ∧
    scheme.map lower = ascii "http" ∧ 47 ∉ authority ∧ 63 ∉ authority ∧ 35 ∉ authority ++ tail ∧
    (fragment = [] ∨ ∃ f, fragment = 35 :: f) ∧ Target tail target ∧
    Authority toU16 authority host port

end

theorem splitText_some {sep t a b : Text} (h : splitText sep t = some (a, b)) :
    t = a ++ (sep ++ b) := by
  induction t generalizing a with
  | nil => cases h
  | cons c r ih =>
    unfold splitText at h
    split at h
    · rename_i hp
      cases h
      obtain ⟨d, hd⟩ := List.isPrefixOf_iff_prefix.1 hp
      rw [← hd, List.drop_left]; rfl
    · obtain ⟨⟨x, y⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
      cases h2
      rw [ih h1]; rfl

theorem splitText_of {c : Nat} {sep a b : Text} (h : c ∉ a) :
    splitText (c :: sep) (a ++ (c :: sep ++ b)) = some (a, b) := by
  induction a with
  | nil =>
    show splitText (c :: sep) (c :: (sep ++ b)) = _
    unfold splitText
    rw [ite_eq_left (by simp)]
    simp
  | cons x a ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append]
    unfold splitText
    rw [ite_eq_right (by simp [h.1]), ih h.2]; rfl

theorem splitTarget_iff {whole authority target : Text} :
    splitTarget whole = (authority, target) ↔ ∃ tail, whole = authority ++ tail ∧
      47 ∉ authority ∧ 63 ∉ authority ∧ Target tail target := by
  constructor
  · intro h
    unfold splitTarget at h
    split at h
    · rename_i a p b q ha hb
      obtain ⟨h1, h2⟩ := splitOnce_some.1 ha
      obtain ⟨h3, h4⟩ := splitOnce_some.1 hb
      have key : ∀ {a b x y : Text} {s t : Nat}, a ++ s :: x = b ++ t :: y → a.length ≤ b.length →
          t ∉ b → s ≠ t → t ∉ a := by
        intro a b x y s t he hl hb _ ha
        have : a <+: b := List.prefix_of_prefix_length_le ⟨s :: x, rfl⟩ ⟨t :: y, he.symm⟩ hl
        exact hb (this.subset ha)
      split at h
      · rename_i hl
        cases h
        exact ⟨47 :: p, h1, h2, key (h1.symm.trans h3) hl h4 (by decide), .inr (.inl ⟨⟨p, rfl⟩, rfl⟩)⟩
      · rename_i hl
        cases h
        exact ⟨63 :: q, h3, key (h3.symm.trans h1) (by omega) h2 (by decide), h4,
          .inr (.inr ⟨⟨q, rfl⟩, rfl⟩)⟩
    · rename_i b q ha hb
      obtain ⟨h3, h4⟩ := splitOnce_some.1 hb
      have h1 := splitOnce_none.1 ha
      cases h
      exact ⟨63 :: q, h3, fun h => h1 (by rw [h3]; simp [h]), h4, .inr (.inr ⟨⟨q, rfl⟩, rfl⟩)⟩
    · rename_i a p ha hb
      obtain ⟨h1, h2⟩ := splitOnce_some.1 ha
      have h3 := splitOnce_none.1 hb
      cases h
      exact ⟨47 :: p, h1, h2, fun h => h3 (by rw [h1]; simp [h]), .inr (.inl ⟨⟨p, rfl⟩, rfl⟩)⟩
    · rename_i ha hb
      cases h
      exact ⟨[], by simp, splitOnce_none.1 ha, splitOnce_none.1 hb, .inl ⟨rfl, rfl⟩⟩
  · rintro ⟨tail, rfl, h1, h2, h | ⟨⟨p, rfl⟩, rfl⟩ | ⟨⟨q, rfl⟩, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := h
      unfold splitTarget
      rw [List.append_nil, splitOnce_none.2 h1, splitOnce_none.2 h2]
    · unfold splitTarget
      rw [splitOnce_some.2 ⟨rfl, h1⟩]
      cases hb : splitOnce 63 (authority ++ 47 :: p) with
      | none => rfl
      | some r =>
        obtain ⟨b, q⟩ := r
        obtain ⟨h3, h4⟩ := splitOnce_some.1 hb
        dsimp only
        rw [ite_eq_left]
        rcases Nat.lt_or_ge b.length authority.length with hl | hl
        · have : b ++ [63] <+: authority := List.prefix_of_prefix_length_le
            ⟨q, by rw [h3]; simp⟩ ⟨47 :: p, rfl⟩ (by simp; omega)
          exact absurd (this.subset (by simp)) h2
        · exact hl
    · unfold splitTarget
      rw [splitOnce_some.2 ⟨rfl, h2⟩]
      cases hb : splitOnce 47 (authority ++ 63 :: q) with
      | none => rfl
      | some r =>
        obtain ⟨b, p⟩ := r
        obtain ⟨h3, h4⟩ := splitOnce_some.1 hb
        dsimp only
        rw [ite_eq_right]
        intro hl
        have : b ++ [47] <+: authority ++ [63] := List.prefix_of_prefix_length_le
          (l₃ := authority ++ 63 :: q) ⟨p, by rw [h3]; simp⟩ ⟨q, by simp⟩ (by simp; omega)
        have hm := this.subset (a := 47) (by simp)
        simp [h1] at hm

theorem splitHost_iff {authority host portText : Text} :
    splitHost authority = some (host, portText) ↔
      ∃ rest, (rest = [] ∧ portText = [] ∨ rest = 58 :: portText) ∧
        (authority = host ++ rest ∧ 58 ∉ host ∧ host.head? ≠ some 91 ∧ 58 ∉ portText ∨
          authority = 91 :: (host ++ 93 :: rest) ∧ 93 ∉ host) := by
  constructor
  · intro h
    unfold splitHost at h
    split at h
    · rename_i inner
      split at h
      · cases h
      · rename_i h1
        cases h
        obtain ⟨h1, h2⟩ := splitOnce_some.1 h1
        exact ⟨[], .inl ⟨rfl, rfl⟩, .inr ⟨by rw [h1], h2⟩⟩
      · rename_i h1
        cases h
        obtain ⟨h1, h2⟩ := splitOnce_some.1 h1
        exact ⟨_, .inr rfl, .inr ⟨by rw [h1], h2⟩⟩
      · cases h
    · rename_i hn
      split at h
      · cases h
      rename_i hc
      have h := Option.some.inj h
      cases hs : splitOnce 58 authority with
      | none =>
        rw [hs] at h; cases h
        have := splitOnce_none.1 hs
        refine ⟨[], .inl ⟨rfl, rfl⟩, .inl ⟨by simp, this, fun h => ?_, by simp⟩⟩
        cases authority with
        | nil => cases h
        | cons b r => cases h; exact hn r rfl
      | some r =>
        obtain ⟨a, b⟩ := r
        rw [hs] at h; cases h
        obtain ⟨rfl, h2⟩ := splitOnce_some.1 hs
        refine ⟨_, .inr rfl, .inl ⟨rfl, h2, fun h => ?_, fun hm => ?_⟩⟩
        · cases host with
          | nil => cases h
          | cons b r => cases h; exact hn _ rfl
        · have h3 : 0 < portText.count 58 := List.count_pos_iff.2 hm
          rw [List.count_append, List.count_cons_self] at hc; omega
  · rintro ⟨rest, hr, ⟨rfl, h1, h2, h3⟩ | ⟨rfl, h1⟩⟩
    · have hc : ¬ (host ++ rest).count 58 > 1 := by
        rw [List.count_append, List.count_eq_zero.2 h1]
        rcases hr with ⟨rfl, -⟩ | rfl
        · simp
        · rw [List.count_cons_self, List.count_eq_zero.2 h3]; omega
      have hs : (splitOnce 58 (host ++ rest)).getD (host ++ rest, []) = (host, portText) := by
        rcases hr with ⟨rfl, rfl⟩ | rfl
        · rw [List.append_nil, splitOnce_none.2 h1]; rfl
        · rw [splitOnce_some.2 ⟨rfl, h1⟩]; rfl
      unfold splitHost
      split
      · rename_i inner he
        cases host with
        | nil => rcases hr with ⟨rfl, -⟩ | rfl <;> cases he
        | cons b r => cases he; exact absurd rfl h2
      · rw [ite_eq_right hc, hs]
    · unfold splitHost
      simp only [splitOnce_some.2 ⟨rfl, h1⟩]
      rcases hr with ⟨rfl, rfl⟩ | rfl <;> rfl

/-- `parse_url` accepts the URLs that std.http-client describes, with the host, the port, the
authority and the target that it gives them, and raises `Url` for any other.

Missing from std.http-client: the connection, and the request that `send` writes. -/
theorem parseUrl_iff {toU16 : Text → Option Nat} {url host authority target : Text} {port : Nat} :
    parseUrl toU16 url = some (host, port, authority, target) ↔
      IsUrl toU16 url host port authority target := by
  constructor
  · intro h
    unfold parseUrl at h
    split at h
    · cases h
    rename_i scheme rest h1
    split at h
    · cases h
    rename_i h2
    dsimp only at h
    have hs : scheme.map lower = ascii "http" := by
      have : sameText scheme (ascii "http") = true := by simpa using h2
      unfold sameText at this
      exact (beq_iff_eq.1 this).trans (by decide)
    have hr : ∃ fragment, rest = ((splitOnce 35 rest).getD (rest, [])).1 ++ fragment ∧
        35 ∉ ((splitOnce 35 rest).getD (rest, [])).1 ∧ (fragment = [] ∨ ∃ f, fragment = 35 :: f) := by
      cases hf : splitOnce 35 rest with
      | none => exact ⟨[], by simp, splitOnce_none.1 hf, .inl rfl⟩
      | some r =>
        obtain ⟨a, b⟩ := r
        obtain ⟨h7, h8⟩ := splitOnce_some.1 hf
        exact ⟨35 :: b, h7, h8, .inr ⟨b, rfl⟩⟩
    obtain ⟨fragment, hr1, hr2, hr3⟩ := hr
    generalize ((splitOnce 35 rest).getD (rest, [])).1 = whole at h hr1 hr2
    generalize hw : splitTarget whole = st at h
    obtain ⟨auth, tgt⟩ := st
    dsimp only at h
    split at h
    · cases h
    rename_i h3
    split at h
    · cases h
    rename_i host' portText h4
    split at h
    · cases h
    rename_i h5
    have h6 : host' = host ∧ auth = authority ∧ tgt = target ∧
        (portText = [] ∧ port = 80 ∨ portText ≠ [] ∧ toU16 portText = some port) := by
      split at h
      · rename_i hp; cases h; exact ⟨rfl, rfl, rfl, .inl ⟨hp, rfl⟩⟩
      · rename_i hp
        obtain ⟨n, hn, h⟩ := Option.map_eq_some_iff.1 h
        cases h; exact ⟨rfl, rfl, rfl, .inr ⟨hp, hn⟩⟩
    obtain ⟨rfl, rfl, rfl, h6⟩ := h6
    obtain ⟨tail, rfl, h7, h8, h9⟩ := splitTarget_iff.1 hw
    obtain ⟨r, h10, h11⟩ := splitHost_iff.1 h4
    refine ⟨scheme, tail, fragment, ?_, hs, h7, h8, hr2, hr3, h9, h3, h5, r, portText, h10, h11, h6⟩
    rw [splitText_some h1, hr1]; simp
  · rintro ⟨scheme, tail, fragment, rfl, hs, h7, h8, hr2, hr3, h9, h3, h5, r, portText, h10, h11, h6⟩
    have hc : 58 ∉ scheme := by
      intro hm
      have : lower 58 ∈ scheme.map lower := List.mem_map_of_mem hm
      rw [hs] at this
      exact absurd this (by decide)
    have h1 : splitText (ascii "://") (scheme ++ (ascii "://" ++ (authority ++ (tail ++ fragment)))) =
        some (scheme, authority ++ (tail ++ fragment)) := splitText_of hc
    have hf : ((splitOnce 35 (authority ++ (tail ++ fragment))).getD
        (authority ++ (tail ++ fragment), [])).1 = authority ++ tail := by
      rcases hr3 with rfl | ⟨f, rfl⟩
      · rw [List.append_nil, splitOnce_none.2 hr2]; rfl
      · rw [← List.append_assoc, splitOnce_some.2 ⟨rfl, hr2⟩]; rfl
    have hsame : sameText scheme (ascii "http") = true := by
      unfold sameText; rw [hs]; decide
    unfold parseUrl
    rw [h1]
    dsimp only
    rw [hsame, hf, splitTarget_iff.2 ⟨tail, rfl, h7, h8, h9⟩]
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right h3, splitHost_iff.2 ⟨r, h10, h11⟩]
    dsimp only
    rw [ite_eq_right h5]
    rcases h6 with ⟨rfl, rfl⟩ | ⟨hp, h6⟩
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right hp, h6]; rfl

/-! ## Examples -/

/-- The decimal digits of a port, up to 65535. -/
def readPort (t : Text) : Option Nat :=
  let n := Text.read (t.map Char.ofNat)
  if t.all (fun b => 48 ≤ b && b ≤ 57) && n ≤ 65535 then some n else none

def read (url : String) : Option (String × Nat × String × String) :=
  (parseUrl readPort (ascii url)).map fun (h, p, a, t) =>
    let text (t : Text) := String.ofList (t.map Char.ofNat)
    (text h, p, text a, text t)

#guard read "http://example.com" = some ("example.com", 80, "example.com", "/")
#guard read "HTTP://a:8080/x?y=/#z" = some ("a", 8080, "a:8080", "/x?y=/")
#guard read "http://a?b/c" = some ("a", 80, "a", "/?b/c")
#guard read "http://[::1]:81/" = some ("::1", 81, "[::1]:81", "/")
#guard read "https://a" = none ∧ read "http:///x" = none ∧ read "http://u@a" = none
#guard read "http://a:b:c" = none ∧ read "http://a:65536" = none ∧ read "http://[::1" = none

end Stilt.Library.Http
