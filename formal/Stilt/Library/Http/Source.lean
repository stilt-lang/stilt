import Stilt.Library.Text

/-!
# HTTP messages

The parts of `std.http` that compute: the bytes that it writes for a message, and what it makes
of the bytes that a connection reads (std.http-messages). A connection is here the bytes that
it has yet to read before its end, and its failures are left out. A text is its UTF-8.

`Natives` are the two natives whose whole behavior matters to no theorem here: the repair of
invalid UTF-8, which leaves a text as it is and writes no ASCII character of its own, and
`str.to_i64`, which reads the text of an integer.
-/

namespace Stilt.Library.Http

abbrev Text := List Nat
abbrev Headers := List (Text × Text)

structure Request where
  method : Text
  target : Text
  headers : Headers
  body : Text
  deriving DecidableEq, Repr

structure Response where
  status : Nat
  headers : Headers
  body : Text
  deriving DecidableEq, Repr

/-- The UTF-8 of an ASCII text. -/
def ascii (s : String) : Text := s.toList.map Char.toNat

def digitText (n : Nat) : Text := (Text.digits n).map Char.toNat

structure Natives where
  /-- Whether the bytes are UTF-8. -/
  valid : List Nat → Prop
  repair : List Nat → Text
  toI64 : Text → Option Int
  valid_ascii : ∀ b : List Nat, (∀ x ∈ b, x < 128) → valid b
  valid_append : ∀ a b, valid a → valid b → valid (a ++ b)
  repair_valid : ∀ b, valid b → repair b = b
  repair_ascii : ∀ b, ∀ x ∈ repair b, x < 128 → x ∈ b
  toI64_digits : ∀ n, n < 2 ^ 63 → toI64 (digitText n) = some (n : Int)

/-! ## The methods of `str` that it uses -/

/-- `text.split_once(sep)`, for a separator of one byte. -/
def splitOnce (sep : Nat) : Text → Option (Text × Text)
  | [] => none
  | b :: r => if b = sep then some ([], r) else (splitOnce sep r).map fun p => (b :: p.1, p.2)

/-- `text.split(sep)`, for a separator of one byte. -/
def pieces (sep : Nat) : Text → List Text
  | [] => [[]]
  | b :: r => if b = sep then [] :: pieces sep r
    else match pieces sep r with
      | [] => [[b]]
      | p :: ps => (b :: p) :: ps

def whitespace (b : Nat) : Bool := b == 9 || b == 10 || b == 12 || b == 13 || b == 32

def trim (t : Text) : Text := ((t.dropWhile whitespace).reverse.dropWhile whitespace).reverse

def lower (b : Nat) : Nat := if 65 ≤ b ∧ b ≤ 90 then b + 32 else b

/-- `a.eq_ignore_ascii_case(b)`. -/
def sameText (a b : Text) : Bool := a.map lower == b.map lower

theorem splitOnce_some {sep : Nat} {t a b : Text} :
    splitOnce sep t = some (a, b) ↔ t = a ++ sep :: b ∧ sep ∉ a := by
  induction t generalizing a with
  | nil => exact ⟨fun h => (by cases h), fun ⟨h, _⟩ => by cases a <;> cases h⟩
  | cons c r ih =>
    unfold splitOnce
    split
    · rename_i hc
      subst hc
      constructor
      · intro h; cases h; exact ⟨rfl, by simp⟩
      · rintro ⟨h, hn⟩
        cases a with
        | nil => cases h; rfl
        | cons x a => cases h; simp at hn
    · rename_i hc
      constructor
      · intro h
        obtain ⟨⟨x, y⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
        cases h2
        obtain ⟨rfl, hn⟩ := ih.1 h1
        exact ⟨rfl, by simp only [List.mem_cons, not_or]; exact ⟨fun h => hc h.symm, hn⟩⟩
      · rintro ⟨h, hn⟩
        cases a with
        | nil => cases h; exact absurd rfl hc
        | cons x a =>
          cases h
          rw [(ih (a := a)).2 ⟨rfl, fun h => hn (by simp [h])⟩]; rfl

theorem splitOnce_none {sep : Nat} {t : Text} : splitOnce sep t = none ↔ sep ∉ t := by
  constructor
  · intro h hm
    obtain ⟨a, b, rfl, hn⟩ := List.eq_append_cons_of_mem hm
    rw [splitOnce_some.2 ⟨rfl, hn⟩] at h; cases h
  · intro h
    cases h' : splitOnce sep t with
    | none => rfl
    | some p => obtain ⟨he, -⟩ := splitOnce_some.1 h'; rw [he] at h; simp at h

theorem pieces_one {sep : Nat} {t : Text} (h : sep ∉ t) : pieces sep t = [t] := by
  induction t with
  | nil => rfl
  | cons b r ih =>
    simp only [List.mem_cons, not_or] at h
    rw [pieces, ite_eq_right fun he => h.1 he.symm, ih h.2]

theorem pieces_append {sep : Nat} {t : Text} (h : sep ∉ t) (r : Text) :
    pieces sep (t ++ sep :: r) = t :: pieces sep r := by
  induction t with
  | nil => simp [pieces]
  | cons b t ih =>
    simp only [List.mem_cons, not_or] at h
    rw [List.cons_append, pieces, ite_eq_right fun he => h.1 he.symm, ih h.2]

/-! ## Headers -/

/-- `header_of(headers, name)`, which `header` of a request and a response calls. -/
def headerOf (headers : Headers) (name : Text) : Option Text :=
  match headers with
  | [] => none
  | (n, v) :: rest => if sameText n name then some v else headerOf rest name

/-- `header(name)` is the value of the first header whose name equals `name` once their ASCII
letters are lowered, or `None` (std.http-messages). -/
theorem headerOf_some {hs : Headers} {name v : Text} : headerOf hs name = some v ↔
    ∃ pre n post, hs = pre ++ (n, v) :: post ∧ n.map lower = name.map lower ∧
      ∀ h ∈ pre, h.1.map lower ≠ name.map lower := by
  induction hs with
  | nil => exact ⟨fun h => (by cases h), fun ⟨pre, _, _, h, _⟩ => by cases pre <;> cases h⟩
  | cons e hs ih =>
    obtain ⟨m, w⟩ := e
    unfold headerOf
    split
    · rename_i hc
      have hc : m.map lower = name.map lower := by simpa [sameText] using hc
      constructor
      · intro h; cases h; exact ⟨[], m, hs, rfl, hc, fun _ h => by cases h⟩
      · rintro ⟨pre, n, post, h, -, hp⟩
        cases pre with
        | nil => cases h; rfl
        | cons e pre => cases h; exact absurd hc (hp (m, w) (by simp))
    · rename_i hc
      have hc : m.map lower ≠ name.map lower := by simpa [sameText] using hc
      rw [ih]
      constructor
      · rintro ⟨pre, n, post, rfl, h1, h2⟩
        refine ⟨(m, w) :: pre, n, post, rfl, h1, fun h hh => ?_⟩
        rcases List.mem_cons.1 hh with rfl | hh
        · exact hc
        · exact h2 h hh
      · rintro ⟨pre, n, post, h, h1, h2⟩
        cases pre with
        | nil => cases h; exact absurd h1 hc
        | cons e pre => cases h; exact ⟨pre, n, post, rfl, h1, fun h hh => h2 h (by simp [hh])⟩

theorem headerOf_none {hs : Headers} {name : Text} : headerOf hs name = none ↔
    ∀ h ∈ hs, h.1.map lower ≠ name.map lower := by
  induction hs with
  | nil => simp [headerOf]
  | cons e hs ih =>
    unfold headerOf
    by_cases hc : e.1.map lower = name.map lower
    · simp [sameText, hc]
    · simp [sameText, hc, ih]

/-! ## Writing -/

/-- The parts of a message that `Message` names. -/
inductive Part where
  | requestLine | statusLine | header | chunk | contentLength | body
  deriving DecidableEq, Repr

def line (t : Text) : Text := t ++ [13, 10]

/-- `name: value`. -/
def headerText (h : Text × Text) : Text := h.1 ++ 58 :: 32 :: h.2

def lengthName : Text := ascii "Content-Length"

/-- The headers that `write_message` writes, with a `Content-Length` when `length` holds and
they hold none. -/
def written (headers : Headers) (body : Text) (length : Bool) : Headers :=
  if length ∧ headerOf headers lengthName = none then headers ++ [(lengthName, digitText body.length)]
  else headers

/-- `ends_line(text)`. -/
def endsLine (t : Text) : Bool := [13, 10, 0].any fun b => t.contains b

/-- `is_name(name)`. -/
def isName (t : Text) : Bool := !t.isEmpty && trim t == t

/-- What `write_message` checks of a header. -/
def headerFits (h : Text × Text) : Bool :=
  !(!isName h.1 || h.1.contains 58 || endsLine h.1 || endsLine h.2)

/-- `write_message(inout conn, start, headers, (body, length))`, as the bytes it writes, or the part
of the message for which it raises before it writes any. -/
def writeMessage (start : Text) (headers : Headers) (body : Text) (length : Bool) :
    Except Part Text := do
  let mut text := line start
  for h in headers do
    if !headerFits h then throw .header
    text := text ++ line (headerText h)
  if length ∧ headerOf headers lengthName = none then
    text := text ++ line (headerText (lengthName, digitText body.length))
  return text ++ line [] ++ body

theorem writeMessage_eq (start : Text) (headers : Headers) (body : Text) (length : Bool) :
    writeMessage start headers body length =
      if headers.all headerFits then
        .ok (line start ++ (((written headers body length).flatMap fun h => line (headerText h)) ++
          (line [] ++ body)))
      else .error .header := by
  have hf : ∀ (hs : Headers) (t : Text),
      (forIn hs t fun h t => (if (!headerFits h) = true then do
          throw Part.header
          pure (ForInStep.yield (t ++ line (headerText h)))
        else pure (ForInStep.yield (t ++ line (headerText h))) : Except Part (ForInStep Text))) =
        if hs.all headerFits then .ok (t ++ hs.flatMap fun h => line (headerText h))
        else .error .header := by
    intro hs
    induction hs with
    | nil => intro t; simp; rfl
    | cons h hs ih =>
      intro t
      rw [List.forIn_cons]
      cases hh : headerFits h
      · simp [hh]; rfl
      · simp only [hh, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind, List.all_cons,
          Bool.true_and]
        rw [ih]; simp
  unfold writeMessage written
  dsimp only
  rw [hf]
  split
  · split <;> simp [bind, Except.bind, pure, Except.pure]
  · rfl

/-- Whether `write_request` writes a `Content-Length`. -/
def needsLength (r : Request) : Bool :=
  !r.body.isEmpty || [ascii "POST", ascii "PUT", ascii "PATCH"].contains r.method

/-- What `write_request` checks of a method and of a target. -/
def lineFits (t : Text) : Bool := !(t.isEmpty || t.contains 32 || endsLine t)

/-- `write_request(inout conn, request)`. -/
def writeRequest (r : Request) : Except Part Text := do
  for part in [r.method, r.target] do
    if !lineFits part then throw .requestLine
  writeMessage (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")) r.headers r.body (needsLength r)

theorem writeRequest_eq (r : Request) : writeRequest r =
    if lineFits r.method && lineFits r.target then
      writeMessage (r.method ++ 32 :: (r.target ++ 32 :: ascii "HTTP/1.1")) r.headers r.body
        (needsLength r)
    else .error .requestLine := by
  unfold writeRequest
  cases h1 : lineFits r.method <;> cases h2 : lineFits r.target <;> simp [h1, h2] <;> rfl

/-- `reason(status)`. -/
def reason (status : Nat) : Text :=
  ascii <| match status with
    | 100 => "Continue" | 200 => "OK" | 201 => "Created" | 202 => "Accepted"
    | 204 => "No Content" | 301 => "Moved Permanently" | 302 => "Found" | 303 => "See Other"
    | 304 => "Not Modified" | 307 => "Temporary Redirect" | 308 => "Permanent Redirect"
    | 400 => "Bad Request" | 401 => "Unauthorized" | 403 => "Forbidden" | 404 => "Not Found"
    | 405 => "Method Not Allowed" | 409 => "Conflict" | 413 => "Content Too Large"
    | 415 => "Unsupported Media Type" | 422 => "Unprocessable Content"
    | 429 => "Too Many Requests" | 500 => "Internal Server Error" | 501 => "Not Implemented"
    | 502 => "Bad Gateway" | 503 => "Service Unavailable" | 504 => "Gateway Timeout"
    | _ => ""

/-- `write_response(inout conn, response)`. -/
def writeResponse (r : Response) : Except Part Text :=
  writeMessage (ascii "HTTP/1.1 " ++ (digitText r.status ++ 32 :: reason r.status)) r.headers r.body true

/-! ## Reading -/

scoped notation:max "Reading " A:max => Except Part (A × List Nat)

section
variable (N : Natives)

/-- `conn.read_line()`: the line without the `\n` that ends it and a `\r` before that, or `None`
at the end. -/
def readLine (conn : List Nat) : Option (Text × List Nat) :=
  if conn = [] then none
  else
    let l := conn.takeWhile (· != 10)
    some (N.repair (if l.getLast? = some 13 then l.dropLast else l), (conn.dropWhile (· != 10)).tail)

/-- The loop of `read_headers`. It takes a line in each turn, so that it has as many turns as
the connection has bytes, and one. -/
def readHeaders : Nat → Headers → List Nat → Reading Headers
  | 0, _, _ => .error .header
  | turns + 1, headers, conn => match readLine N conn with
    | none => .error .header
    | some (l, conn) =>
      if l = [] then .ok (headers, conn)
      else match splitOnce 58 l with
        | none => .error .header
        | some (name, value) =>
          if name = [] ∨ trim name ≠ name then .error .header
          else readHeaders turns (headers ++ [(name, trim value)]) conn

def hexDigit (b : Nat) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b - 48) else if 97 ≤ b ∧ b ≤ 102 then some (b - 87)
  else if 65 ≤ b ∧ b ≤ 70 then some (b - 55) else none

/-- `hex_number(text)`, which stops before a number from 2^63. -/
def hexNumber (text : Text) : Option Nat :=
  if text = [] then none
  else text.foldlM (fun n b => (hexDigit b).bind fun d =>
    if n ≥ 2 ^ 59 then none else some (n * 16 + d)) 0

/-- The loop of `read_chunks`, from the bytes so far. -/
def readChunks : Nat → List Nat → List Nat → Reading Text
  | 0, _, _ => .error .chunk
  | turns + 1, bytes, conn => match readLine N conn with
    | none => .error .chunk
    | some (l, conn) =>
      match hexNumber (trim (((splitOnce 59 l).map Prod.fst).getD l)) with
      | none => .error .chunk
      | some 0 => (readHeaders N (conn.length + 1) [] conn).map fun r => (N.repair bytes, r.2)
      | some size =>
        let piece := conn.take size
        if piece.length ≠ size then .error .chunk
        else match readLine N (conn.drop size) with
          | some ([], conn) => readChunks turns (bytes ++ piece) conn
          | _ => .error .chunk

/-- `read_body(inout conn, headers, response)`. -/
def readBody (conn : List Nat) (headers : Headers) (response : Bool) : Reading Text :=
  if sameText ((headerOf headers (ascii "Transfer-Encoding")).getD []) (ascii "chunked") then
    readChunks N (conn.length + 1) [] conn
  else match headerOf headers lengthName with
    | some text => match N.toI64 text with
      | none => .error .contentLength
      | some n =>
        if n < 0 then .error .contentLength
        else if (conn.take n.toNat).length ≠ n.toNat then .error .body
        else .ok (N.repair (conn.take n.toNat), conn.drop n.toNat)
    | none => if response then .ok (N.repair conn, []) else .ok ([], conn)

def version : Text := ascii "HTTP/1."

/-- `read_request(inout conn)`. -/
def readRequest (conn : List Nat) : Reading Request := match readLine N conn with
  | none => .error .requestLine
  | some (l, conn) => match pieces 32 l with
    | [method, target, v] =>
      if version.isPrefixOf v then do
        let (headers, conn) ← readHeaders N (conn.length + 1) [] conn
        let (body, conn) ← readBody N conn headers false
        return ((⟨method, target, headers, body⟩ : Request), conn)
      else .error .requestLine
    | _ => .error .requestLine

/-- Whether a response has no body, whatever its headers say. -/
def bodiless (method : Text) (status : Nat) : Bool :=
  method == ascii "HEAD" || status / 100 == 1 || status == 204 || status == 304

/-- `read_response(inout conn, method)`. -/
def readResponse (conn : List Nat) (method : Text) : Reading Response := match readLine N conn with
  | none => .error .statusLine
  | some (l, conn) => match splitOnce 32 l with
    | none => .error .statusLine
    | some (v, rest) =>
      let code := ((splitOnce 32 rest).map Prod.fst).getD rest
      if version.isPrefixOf v ∧ code.length = 3 ∧ code.all (fun b => 48 ≤ b && b ≤ 57) then
        match N.toI64 code with
        | none => .error .statusLine
        | some status => do
          let (headers, conn) ← readHeaders N (conn.length + 1) [] conn
          let (body, conn) ← if bodiless method status.toNat then pure ([], conn)
            else readBody N conn headers true
          return (⟨status.toNat, headers, body⟩, conn)
      else .error .statusLine

end

end Stilt.Library.Http
