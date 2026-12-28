(* Unsafe code and what C holds, while a body is checked (c.unsafe-operations, c.element-types and c.lending-buffer). *)

open Check_state
module T = Types

let ptr = Foreign_layout.ptr
let str = Foreign_layout.str

(* c.unsafe-operations: the operations that only an [unsafe] block may hold. *)
let is_unsafe st (callee : Tast.callee) =
  match callee with
  | Function item -> Env.is_foreign st.env item
  | Member (owner, ("read" | "write" | "read_list")) -> owner = ptr
  | Member (owner, "to_str") -> owner = str
  | _ -> false

(* c.module-std-c, c.element-types and c.lending-buffer: the calls whose [T], their first type argument, C must hold:
   reading, writing and moving through an address, lending a list, and making a
   value of zeros. *)
let reads_c_memory (callee : Tast.callee) =
  match callee with
  | Function { home = "std.c"; name = "zero" } -> true
  | Member (owner, ("read" | "write" | "read_list" | "offset")) -> owner = ptr
  | Member
      ({ home = "std.prelude"; name = "List" }, ("with_ptr" | "with_mut_ptr"))
    ->
      true
  | _ -> false

let used st loc callee targs =
  if is_unsafe st callee && st.unsafe_depth = 0 then
    error st Code.e0436 loc
      "this is an unsafe operation, which only an `unsafe because \"…\" { … }` \
       block may hold";
  match targs with
  | t :: _ when reads_c_memory callee ->
      st.c_elements <- (t, loc) :: st.c_elements
  | _ -> ()

let within st loc check =
  st.unsafe_blocks <- loc :: st.unsafe_blocks;
  st.unsafe_depth <- st.unsafe_depth + 1;
  Fun.protect ~finally:(fun () -> st.unsafe_depth <- st.unsafe_depth - 1) check

let because env t =
  match Foreign_layout.refusal env t with
  | Field (_, name, t) ->
      Printf.sprintf ", because its field `%s` is a `%s`" name
        (Check_state.show t)
  | Whole ->
      ": use an integer, a float, `bool`, a `c.Ptr`, a `c.Str` or a record of \
       these"

let fit st =
  List.iter
    (fun (t, loc) ->
      match T.resolve t with
      | T.Error | T.Var _ -> ()
      | resolved when Option.is_none (Foreign_layout.of_type st.env resolved) ->
          error st Code.e0353 loc "C can't hold a `%s`%s" (show t)
            (because st.env resolved)
      | _ -> ())
    (List.rev st.c_elements)
