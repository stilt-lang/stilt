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

theorem closes_writable : Writable N closes where
  name := by decide
  value := by decide
  line := by decide
  valid := N.valid_ascii _ (by decide)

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
that `handle` gave: each as it was written, with the headers that the writer added.

The hypotheses are those of a message that HTTP can write: no space or line feed in the method and
the target, headers that read back, and no header that says something else of the body. A response
to `HEAD`, or with a status of 1xx, 204 or 304, has no body.

This is std.http-client and std.http-server.

Missing from std.http-client: how `send` connects, and that it closes the connection.

Missing from std.http-server: how `serve_one` accepts a connection, and `serve`. -/
theorem send_serveOne {r : Request} {authority target : Text} {handle : Request → Response}
    (hm : 32 ∉ r.method ∧ 10 ∉ r.method) (ht : 32 ∉ target ∧ 10 ∉ target)
    (hv : N.valid (r.method ++ 32 :: (target ++ 32 :: ascii "HTTP/1.1")))
    (ha : Writable N (ascii "Host", authority)) (hh : ∀ x ∈ r.headers, Writable N x)
    (hb : Framed N r.headers r.body) {seen : Request} {given : Response}
    (hseen : seen = { sent r authority target with
      headers := written (sent r authority target).headers r.body (needsLength r) })
    (hgiven : handle seen = given) (hs : 100 ≤ given.status ∧ given.status < 1000)
    (gh : ∀ x ∈ given.headers, Writable N x) (gb : Framed N given.headers given.body)
    (hn : bodiless r.method given.status = true → given.body = []) :
    readResponse N (Id.run (serveOne N (writeRequest (sent r authority target)) handle)) r.method =
      .ok ({ answered given with headers := written (answered given).headers given.body true },
        []) := by
  have hr : readRequest N (writeRequest (sent r authority target)) = .ok (seen, []) := by
    have h := readRequest_written (N := N) (r := sent r authority target) hm ht hv ?_ ?_ []
    · rw [List.append_nil] at h; rw [h, hseen]; rfl
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      rcases List.mem_cons.1 hx with rfl | hx
      · exact closes_writable
      · exact hh x hx
    · have := hb.around (before := [(ascii "Host", authority), closes]) (after := []) (by
        intro x hx
        simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;>
          exact ⟨by dsimp only [closes]; decide, by dsimp only [closes]; decide⟩)
      simpa [sent] using this
  have hw : Id.run (serveOne N (writeRequest (sent r authority target)) handle) =
      writeResponse (answered given) := by
    have := (serveOne_calls (m := Id) (handle := handle)).1 seen [] hr
    rw [this, ← hgiven]; rfl
  rw [hw]
  have h := readResponse_written (N := N) (r := answered given) (method := r.method) hs ?_ ?_ hn []
  · rw [List.append_nil] at h; exact h
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact gh x hx
    · rw [List.mem_singleton.1 hx]; exact closes_writable
  · have := gb.around (before := []) (after := [closes]) (by
      intro x hx
      rw [List.mem_singleton.1 hx]; exact ⟨by decide, by decide⟩)
    simpa [answered] using this

end Stilt.Library.Http
