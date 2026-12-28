import Stilt.Library.Http.Chunks

/-!
# A client and a server

`send` writes a request and reads the response to it, and `serve_one` reads a request and writes
the response that `handle` gives (std.http-client, std.http-server). Here the bytes that one writes
are those that the other reads, so what each makes of the other's message is a theorem: `handle`
gets the request that the client sent, and the client the response that `handle` gave.
-/

namespace Stilt.Library.Http

variable {N : Natives}

def closes : Text × Text := (ascii "Connection", ascii "close")

/-- The request that `send(request, url)` writes, for the authority and the target of `url`. -/
def sent (r : Request) (authority target : Text) : Request :=
  { r with target := target, headers := (ascii "Host", authority) :: closes :: r.headers }

/-- What `serve_one` writes for a response. -/
def answered (r : Response) : Response := { r with headers := r.headers ++ [closes] }

theorem closes_utf8 : N.valid closes.1 ∧ N.valid closes.2 :=
  ⟨N.valid_ascii _ (by decide), N.valid_ascii _ (by decide)⟩

theorem trim_subset {t : Text} {b : Nat} (h : b ∈ trim t) : b ∈ t := by
  unfold trim at h
  exact (List.dropWhile_suffix _).subset
    (List.mem_reverse.1 ((List.dropWhile_suffix _).subset (List.mem_reverse.1 h)))

/-- A header of another name changes nothing of what the headers say of a body. -/
theorem Framed.around {hs before after : Headers} {body : Text} (h : Framed N hs body)
    (hb : ∀ x ∈ before ++ after, sameText x.1 (ascii "Transfer-Encoding") = false ∧
      sameText x.1 lengthName = false) : Framed N (before ++ (hs ++ after)) body := by
  have skip : ∀ {name : Text} {xs : Headers}, (∀ x ∈ xs, sameText x.1 name = false) →
      headerOf xs name = none := by
    intro name xs h
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold headerOf
      rw [ite_eq_right (by simp [h x List.mem_cons_self])]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)
  have same : ∀ name, (∀ x ∈ before ++ after, sameText x.1 name = false) →
      headerOf (before ++ (hs ++ after)) name = headerOf hs name := by
    intro name h
    rw [headerOf_append, headerOf_append, skip fun x hx => h x (List.mem_append_left _ hx),
      skip fun x hx => h x (List.mem_append_right _ hx), Option.none_or, Option.or_none]
  exact ⟨by rw [same _ fun x hx => (hb x hx).1]; exact h.whole,
    by rw [same _ fun x hx => (hb x hx).2]; exact h.length, h.valid, h.size⟩

/-- What `handle` gets of the request that a client sent, and what the client gets of the response
that `handle` gave: each as it was written, with the headers that the writer added, and without the
ASCII whitespace at the ends of a header's value.

This holds of each request and each response that the writers don't refuse, whose own headers say
nothing false of its body, for a status of three digits. A response to `HEAD`, or with a status of
1xx, 204 or 304, has no body.

This is std.http-client and std.http-server.

Missing from std.http-client: how `send` connects, and that it closes the connection.

Missing from std.http-server: how `serve_one` accepts a connection, and `serve`. -/
theorem send_serveOne {r : Request} {authority target : Text} {handle : Request → Response}
    (hu : r.Utf8 N) (ha : N.valid authority) (ht : N.valid target)
    (hb : Framed N r.headers r.body) {asked : Text}
    (hw : writeRequest (sent r authority target) = .ok asked) {seen : Request} {given : Response}
    (hseen : seen = { sent r authority target with
      headers := (written (sent r authority target).headers r.body (needsLength r)).map trimmed })
    (hgiven : handle seen = given) (hs : 100 ≤ given.status ∧ given.status < 1000)
    (gu : ∀ h ∈ given.headers, N.valid h.1 ∧ N.valid h.2) (gb : Framed N given.headers given.body)
    (hn : bodiless r.method given.status = true → given.body = []) {answer : Text}
    (gw : Id.run (serveOne N asked handle) = .ok answer) :
    readResponse N answer r.method =
      .ok ({ answered given with
        headers := (written (answered given).headers given.body true).map trimmed }, []) := by
  have hr : readRequest N asked = .ok (seen, []) := by
    have h := readRequest_written (N := N) (r := sent r authority target) ?_ ?_ hw []
    · rw [List.append_nil] at h; rw [h, hseen]; rfl
    · refine ⟨hu.method, ht, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · have hh : ∀ x ∈ ascii "Host", x < 128 := by decide
        exact ⟨N.valid_ascii _ hh, ha⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact closes_utf8
      · exact hu.headers x hx
    · have := hb.around (before := [(ascii "Host", authority), closes]) (after := []) (by
        intro x hx
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
          exact ⟨by dsimp only [closes]; decide, by dsimp only [closes]; decide⟩)
      simpa [sent] using this
  have gw : writeResponse (answered given) = .ok answer := by
    rw [(serveOne_calls (m := Id) (handle := handle)).1 seen [] hr] at gw
    rw [← hgiven]; exact gw
  have h := readResponse_written (N := N) (r := answered given) (method := r.method)
    hs ?_ ?_ hn gw []
  · rw [List.append_nil] at h; exact h
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact gu x hx
    · rw [List.mem_singleton.1 hx]; exact closes_utf8
  · have := gb.around (before := []) (after := [closes]) (by
      intro x hx
      rw [List.mem_singleton.1 hx]; exact ⟨by decide, by decide⟩)
    simpa [answered] using this

/-- `send` raises `Message` when the method, the target of the URL, its authority or a header of the
request can't be written, with the part that it is in, and `Message` for nothing else before it
reads (std.http-client). -/
theorem send_refuses {r : Request} {authority target : Text} {p : Part} :
    writeRequest (sent r authority target) = .error p ↔
      (p = .requestLine ∧ (LineRefused r.method ∨ LineRefused target)) ∨
      (p = .header ∧ ¬ (LineRefused r.method ∨ LineRefused target) ∧
        ((13 ∈ authority ∨ 10 ∈ authority ∨ 0 ∈ authority) ∨
          ∃ h ∈ r.headers, HeaderRefused h)) := by
  have hh : HeaderRefused (ascii "Host", authority) ↔
      13 ∈ authority ∨ 10 ∈ authority ∨ 0 ∈ authority := by
    have : ascii "Host" ≠ [] ∧ 58 ∉ ascii "Host" ∧ 13 ∉ ascii "Host" ∧ 10 ∉ ascii "Host" ∧
        0 ∉ ascii "Host" ∧ trim (ascii "Host") = ascii "Host" := by decide
    simp [HeaderRefused, this]
  have hc : ¬ HeaderRefused closes := by unfold HeaderRefused; decide
  refine writeRequest_refuses.trans ?_
  simp only [sent, List.mem_cons, exists_eq_or_imp, hh, hc, false_or]

/-- `serve_one` raises `Message` for a response of `handle` that `write_response` refuses, and then
writes nothing (std.http-server). -/
theorem serveOne_refuses {conn rest : List Nat} {r : Request} {handle : Request → Response}
    (h : readRequest N conn = .ok (r, rest)) {p : Part} :
    Id.run (serveOne N conn handle) = .error p ↔
      p = .header ∧ ∃ x ∈ (handle r).headers, HeaderRefused x := by
  rw [(serveOne_calls (m := Id) (handle := handle)).1 r rest h]
  refine (writeResponse_refuses (r := answered (handle r))).trans ?_
  have hc : ¬ HeaderRefused closes := by unfold HeaderRefused; decide
  simp only [answered, List.mem_append, List.mem_singleton]
  exact and_congr_right fun _ => ⟨fun ⟨x, hx, h⟩ => ⟨x, hx.resolve_right fun hx => hc (hx ▸ h), h⟩,
    fun ⟨x, hx, h⟩ => ⟨x, .inl hx, h⟩⟩

/-- A header that `read_request` or `read_response` gave is one that the writers accept, unless it
holds a `\r` or a `\0`. So a proxy writes the names that it reads, whatever else they hold. -/
theorem readHeaders_fits : ∀ {turns : Nat} {acc hs : Headers} {conn rest : List Nat},
    readHeaders N turns acc conn = .ok (hs, rest) → ∀ x ∈ hs, x ∈ acc ∨
      (HeaderRefused x → 13 ∈ x.1 ∨ 0 ∈ x.1 ∨ 13 ∈ x.2 ∨ 0 ∈ x.2)
  | 0, _, _, _, _, h, _, _ => by cases h
  | turns + 1, acc, hs, conn, rest, h, x, hx => by
    unfold readHeaders at h
    split at h
    · cases h
    rename_i l conn' hl
    have h10 : 10 ∉ l := by
      unfold readLine at hl
      split at hl
      · cases hl
      obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hl)
      intro hm
      have hm := N.repair_ascii _ _ hm (by decide)
      have : 10 ∈ conn.takeWhile (· != 10) := by
        split at hm
        · exact List.dropLast_subset _ hm
        · exact hm
      simpa using List.all_eq_true.1 (List.all_takeWhile (p := (· != 10)) (l := conn)) _ this
    split at h
    · cases h; exact .inl hx
    split at h
    · cases h
    rename_i name value hsplit
    split at h
    · cases h
    rename_i hname
    rcases readHeaders_fits h x hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl hx
      · refine .inr ?_
        obtain rfl := List.mem_singleton.1 hx
        obtain ⟨rfl, h58⟩ := splitOnce_some.1 hsplit
        simp only [List.mem_append, List.mem_cons, not_or] at h10
        simp only [not_or, Decidable.not_not] at hname
        have hv : 10 ∉ trim value := fun hm => h10.2.2 (trim_subset hm)
        rintro (h | h | h | h | h | h | h | h | h)
        · exact absurd h hname.1
        · exact absurd h h58
        · exact .inl h
        · exact absurd h h10.1
        · exact .inr (.inl h)
        · exact absurd hname.2 h
        · exact .inr (.inr (.inl h))
        · exact absurd h hv
        · exact .inr (.inr (.inr h))
    · exact .inr hx

end Stilt.Library.Http
