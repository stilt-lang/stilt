(* What C holds, and where it holds each part of it (c.records): the one rule of
   the layout of a struct, which the checks, the facts and the evaluator read. *)

module T = Types

let ptr = { Hir.home = "std.c"; name = "Ptr" }
let str = { Hir.home = "std.c"; name = "Str" }
let array = { Hir.home = "std.array"; name = "Array" }

type t = { size : int64; align : int64; form : form }

and form =
  | Scalar of T.ty
  | Elements of t * int64
  | Members of Hir.item * (string * int64 * t) list

type refusal = Field of Hir.item * string * T.ty | Whole

(* A type with an error, or a record inside itself with no array between, which is
   E0309: no diagnostic arises from one (errors.error-type), and no program with
   one runs it. *)
let unknown = { size = 0L; align = 1L; form = Members (ptr, []) }

(* [a + b] and [a * b] of sizes, unless the result is 2^63 or more, which no
   type that C holds takes. *)
let plus a b =
  if a > Int64.sub Int64.max_int b then None else Some (Int64.add a b)

let times a n =
  if a <> 0L && n > Int64.div Int64.max_int a then None
  else Some (Int64.mul a n)

(* The first multiple of [align] from [at] on. *)
let up at align =
  match Int64.rem at align with
  | 0L -> Some at
  | past -> plus at (Int64.sub align past)

let ( let* ) = Option.bind

(* The record whose fields [item] has, for a declared type with no generics. *)
let fields env item =
  match Env.type_info env item with
  | Some { params = []; def = Record fields; _ } -> Some fields
  | _ -> None

let scalar t size = { size; align = size; form = Scalar t }

let numbers = function
  | "i8" | "u8" -> 1L
  | "i16" | "u16" -> 2L
  | "i32" | "u32" | "f32" -> 4L
  | _ -> 8L

(* What the rule knows of a record that it met: its layout, or, while its fields
   are being placed, how many arrays it stands in. *)
type met = Placing of int | Placed of t

(* The rule, while it computes one type's layout: each record met so far, and what
   the addresses met so far point at, which waits until no record's fields are being
   placed, since it may hold a record that points at it. *)
type rule = {
  env : Env.t;
  known : (Hir.item, met) Hashtbl.t;
  pointed : T.ty Queue.t;
}

let rule env = { env; known = Hashtbl.create 8; pointed = Queue.create () }

(* How C holds a type that stands in [arrays] arrays. *)
let rec held r arrays t =
  let t = T.resolve t in
  match (t, T.numeric_name t) with
  | _, Some name -> Some (scalar t (numbers name))
  | T.Error, _ -> Some unknown
  | T.Con (item, [ inner ]), _ when item = ptr ->
      Queue.add inner r.pointed;
      Some (scalar t 8L)
  | T.Con (item, []), _ when item = str -> Some (scalar t 8L)
  | _ when t = T.bool -> Some (scalar t 1L)
  | T.Con (item, [ elem; size ]), _ when item = array ->
      elements r (arrays + 1) elem size
  | T.Con (item, []), _ -> record r arrays item
  | _ -> None

(* c.records: an array of [n] elements, at least one, each after the one before. *)
and elements r arrays elem size =
  let* elem = held r arrays elem in
  match T.resolve size with
  | Value text ->
      let* n = Int64.of_string_opt text in
      if n < 1L then None
      else
        let* size = times elem.size n in
        Some { size; align = elem.align; form = Elements (elem, n) }
  | Error -> Some unknown
  | _ -> None

(* The layout of a record, computed once for all its places. A record inside itself
   has no size (c.records): through an array it is [None], and otherwise it is E0309
   (declarations.recursive-types). *)
and record r arrays item =
  match (Hashtbl.find_opt r.known item, fields r.env item) with
  | Some (Placed layout), _ -> Some layout
  | Some (Placing around), _ -> if arrays = around then Some unknown else None
  | None, (None | Some []) -> None
  | None, Some fields ->
      Hashtbl.replace r.known item (Placing arrays);
      let* layout = members r arrays item fields in
      Hashtbl.replace r.known item (Placed layout);
      Some layout

(* c.records: each field at the first multiple of its alignment after the field
   before it, and the whole a multiple of the greatest. *)
and members r arrays item fields =
  let place acc (name, t) =
    let* last, align, placed = acc in
    let* field = held r arrays t in
    let* at = up last field.align in
    let* next = plus at field.size in
    Some (next, max align field.align, (name, at, field) :: placed)
  in
  let* last, align, placed = List.fold_left place (Some (0L, 1L, [])) fields in
  let* size = up last align in
  Some { size; align; form = Members (item, List.rev placed) }

(* c.types-c-takes: whether C takes all that the addresses met so far point at. *)
let rec addresses r =
  match Queue.take_opt r.pointed with
  | None -> true
  | Some t ->
      let taken =
        match T.resolve t with
        | t when t = T.unit -> true
        | T.Con (item, [ _; _ ]) when item = array -> false
        | T.Con (item, []) when fields r.env item = Some [] -> true
        | t -> Option.is_some (held r 0 t)
      in
      taken && addresses r

(* The layout of [t], when C takes all that its addresses point at. *)
let settled r t =
  let* layout = held r 0 t in
  if addresses r then Some layout else None

let is_array t =
  match T.resolve t with T.Con (item, _) -> item = array | _ -> false

(* c.element-types: an array by itself is no type that [read] takes. *)
let of_type env t = if is_array t then None else settled (rule env) t

let points env t =
  let r = rule env in
  Queue.add t r.pointed;
  addresses r

let is_record env t =
  match T.resolve t with
  | T.Con (item, []) -> Option.is_some (fields env item)
  | _ -> false

let is_c_record env t = is_record env t && Option.is_some (of_type env t)

let refusal env t =
  match T.resolve t with
  | T.Con (item, []) -> (
      match fields env item with
      | None | Some [] -> Whole
      | Some fields -> (
          match
            List.find_opt
              (fun (_, t) ->
                let r = rule env in
                Hashtbl.replace r.known item (Placing 0);
                Option.is_none (settled r t))
              fields
          with
          | Some (name, t) -> Field (item, name, t)
          | None -> Whole))
  | _ -> Whole
