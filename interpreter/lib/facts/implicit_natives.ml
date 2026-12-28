(* What the natives of the standard library and foreign functions have of the
   implicit effects, since no body of theirs is read (facts.native-allocation;
   effects.panicking-operations; c.effects). *)

module T = Types
open Implicit_names

(* program.prelude-functions, std.str and std.lists, and std.integers: the native
   functions that can panic, other than by [overflow] (effects.panicking-operations). *)
let native_panics = function
  | Function
      {
        home = "std.prelude";
        name = "panic" | "unreachable" | "unwrap_failed" | "expect_failed";
      } ->
      true
  | Member ({ home = "std.prelude"; name = "str" }, "slice") -> true
  | Member
      ( { home = "std.prelude"; name = "List" },
        ("insert" | "remove_at" | "slice") ) ->
      true
  | Member ({ home = "std.prelude"; name }, ("div_euclid" | "rem_euclid")) ->
      Option.is_some (Ints.of_name name)
  (* views.functions-of-views *)
  | Member ({ home = "std.view"; name = "View" }, ("of" | "view")) -> true
  (* generics.array-effects *)
  | Function { home = "std.array"; name = "fill" } -> true
  (* c.lending-buffer *)
  | Member ({ home = "std.prelude"; name = "str" }, "with_c_str") -> true
  | _ -> false

(* Whether a type names [str], [List] or [Map], at any depth. *)
let rec names_heap (ty : T.ty) =
  match T.resolve ty with
  | Con (item, args) ->
      List.mem item (List.map T.prelude_item [ "str"; "List"; "Map" ])
      || List.exists names_heap args
  | Tuple ts -> List.exists names_heap ts
  | Record fields -> List.exists (fun (_, t) -> names_heap t) fields
  | Spread (_, t) -> names_heap t
  | Fn (ps, ret, _, _) ->
      List.exists (fun (_, t) -> names_heap t) ps || names_heap ret
  | Forall p -> names_heap p.body
  | Handler h -> List.exists names_heap (h.hargs @ Option.to_list h.answer)
  | App (_, ts) -> List.exists names_heap ts
  | Param _ | Var _ | Value _ | Error -> false

(* facts.native-allocation: the native methods that allocate nothing. *)
let member_allocation_free (owner : Hir.item) name =
  let prelude n = owner.home = "std.prelude" && owner.name = n in
  let number =
    owner.name = "f32" || owner.name = "f64"
    || Option.is_some (Ints.of_name owner.name)
  in
  let starts p =
    String.length name >= String.length p
    && String.sub name 0 (String.length p) = p
  in
  match owner.home with
  | "std.prelude" when number -> true
  | "std.array" | "std.meta" -> true
  | "std.prelude" when prelude "str" ->
      List.mem name
        [
          "len";
          "is_empty";
          "contains";
          "starts_with";
          "ends_with";
          "index_of";
          "last_index_of";
          "count_of";
          "char_count";
          "to_i8";
          "to_i16";
          "to_i32";
          "to_i64";
          "to_u8";
          "to_u16";
          "to_u32";
          "to_u64";
          "to_f32";
          "to_f64";
        ]
      || starts "is_ascii"
  (* c.lending-methods: a [with_ptr] that may lend a copy allocates at its call,
     which its site carries. *)
  | "std.prelude" when prelude "List" ->
      List.mem name [ "len"; "is_empty"; "get"; "with_ptr" ]
  | "std.prelude" when prelude "Map" ->
      List.mem name [ "len"; "is_empty"; "contains"; "get" ]
  | "std.view" when owner.name = "View" ->
      List.mem name [ "of"; "all"; "len"; "is_empty"; "view" ]
  | "std.c" when owner.name = "Ptr" ->
      List.mem name [ "is_null"; "offset"; "address"; "read"; "write" ]
  | "std.c" when owner.name = "Str" -> name = "is_null"
  | _ -> false

(* facts.native-allocation: the native functions, not methods, that allocate
   nothing. *)
let function_allocation_free (item : Hir.item) =
  match item.home with
  | "std.math" | "std.array" | "std.meta" -> true
  (* projections.writable-views: [into] and [split] allocate at their calls,
     where they aren't in place, which their sites carry (facts.writes-in-place). *)
  | "std.view" -> List.mem item.name [ "get"; "part"; "into"; "split" ]
  | "std.c" -> List.mem item.name [ "null"; "zero" ]
  | "std.clock" -> List.mem item.name [ "unix_ms"; "monotonic_ns"; "sleep_ms" ]
  | "std.random" -> item.name = "entropy"
  | _ -> false

(* facts.native-allocation: every native function allocates, but for those the
   Reference lists, a native whose result type is [Never] among them, which ends
   the program. A method of a built-in impl allocates when its declared result
   type names [str], [List] or [Map]. *)
let native_allocates env key =
  let ends () =
    match signature env key with
    | Some s -> (
        match T.resolve s.ret with
        | Con ({ home = "std.prelude"; name = "Never" }, _) -> true
        | _ -> false)
    | None -> false
  in
  match key with
  | Built_in _ -> (
      match signature env key with
      | Some s ->
          names_heap s.ret
          || List.exists
               (fun (mode, t) -> mode = Ast.Inout && names_heap t)
               s.params
      | None -> false)
  | Member (owner, name) -> not (member_allocation_free owner name)
  | Function item -> not (function_allocation_free item || ends ())
  | Impl_method _ | Default_method _ -> true

let built_in_allocates env = function
  | Built_in _ as key -> native_allocates env key
  | _ -> false

(* c.effects: whether [key] is a foreign function, with whether its row holds
   [io]. A call of one adds [panic], [alloc] and [div], and every capability
   when its row holds [io], but what its declaration's own [without] clause
   names: no module's limit covers C code. *)
let foreign env key =
  match key with
  | Function item when Env.is_foreign env item ->
      Some
        (match Env.function_sig env item with
        | Some s -> s.row.io
        | None -> false)
  | _ -> None

let foreign_has io : Ast.limit -> bool = function
  | Panic | Alloc | Div -> true
  | Capability _ -> io
  | Overflow | Copy | Locks | Unsafe -> false

(* What an item without a body of its own has: a native's [panic] and
   [alloc] (facts.native-allocation; effects.without-panic), and its capability (facts.capability-natives).
   Only [Lazy.get] and [std.task]'s [spawn], which call a stored function
   value, have [div] (polymorphism.lazy-implicit-effects; tasks.implicit-effects-and-capabilities), and no native has
   [copy] (facts.div and facts.copy). *)
let native_of_std env (limit : Ast.limit) key =
  match limit with
  | Panic -> native_panics key
  (* effects.overflow-effect, and std.integers: an integer type's [abs], [pow],
     [div_euclid], [rem_euclid], [gcd] and [lcm]. *)
  | Overflow -> (
      match key with
      | Member
          ( { home = "std.prelude"; name },
            ("abs" | "pow" | "div_euclid" | "rem_euclid" | "gcd" | "lcm") ) ->
          Option.is_some (Ints.of_name name)
      | _ -> false)
  | Alloc -> native_allocates env key
  | Div ->
      key = Member ({ home = "std.lazy"; name = "Lazy" }, "get")
      || key = Function { home = "std.task"; name = "spawn" }
      (* tasks.implicit-effects-and-capabilities *)
      || key = Member ({ home = "std.task"; name = "Scope" }, "spawn")
  | Copy -> false
  | Capability c -> Implicit_capabilities.native key = Some c
  (* shared.locks: only a [when] holds a shared value, and no native runs
     one. *)
  | Locks -> false
  (* c.unsafe-and-foreign: only a body's own [unsafe] block, which nothing
     inherits. *)
  | Unsafe -> false

let native env limit key =
  match foreign env key with
  | Some io -> foreign_has io limit
  | None -> native_of_std env limit key
