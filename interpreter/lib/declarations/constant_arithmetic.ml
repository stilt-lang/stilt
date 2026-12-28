(* The integer operators in constants' values (declarations.constant-arithmetic),
   computed once every constant has its types. *)

open Tast
module T = Types

type key = Named of Check_state.constant | Default of Hir.item * string
type entry = { key : key; module_ : Hir.module_; value : expr definition }

(* An operation that panics in an operand, and what it is. *)
type fault = { loc : Ast.loc; message : string }

(* What a constant's value computes to: a number, a panic at its first use, by
   a unary [-] that is in no operand (declarations.constant-evaluation), or
   nothing, for a constant with an error, or of another type. *)
type value = Known of int64 | Panics | No_value

exception Stop of fault option
(** The value has an error: an E0355 of its own, or one that is reported where
    another constant is declared. *)

exception First_use
(** The value panics where the program first uses it. *)

type t = {
  entries : (key, expr definition) Hashtbl.t;
  values : (key * Hir.item option, value) Hashtbl.t;
  literals : (key, bool) Hashtbl.t;
}

(* Of two constants with the same name, only the first is the one names refer
   to (declarations.unique-names). *)
let table definitions =
  let entries = Hashtbl.create 64 in
  List.iter
    (fun (key, value) ->
      if not (Hashtbl.mem entries key) then Hashtbl.replace entries key value)
    definitions;
  { entries; values = Hashtbl.create 64; literals = Hashtbl.create 64 }

let kind (ty : T.ty) =
  match T.resolve ty with
  | Con ({ home = "std.prelude"; name }, []) -> Ints.of_name name
  | _ -> None

let is_integer (e : expr) = Option.is_some (kind e.ty)

(* Whether [e] is an integer operator applied to its operands, or would be but
   for an error in them, which gives it the error type. *)
let is_operation (e : expr) =
  (match T.resolve e.ty with Error -> true | _ -> is_integer e)
  &&
  match e.desc with
  | Binary (op, _, _) ->
      Option.is_some (Int_operators.same_type op)
      || Option.is_some (Int_operators.shift op)
  | Unary (Not, _) -> true
  | _ -> false

let operands (e : expr) =
  match e.desc with
  | Binary (_, a, b) -> [ a; b ]
  | Unary (_, a) -> [ a ]
  | _ -> []

let nothing () = raise (Stop None)
let fault loc message = raise (Stop (Some { loc; message }))

let guarded loc compute =
  match compute () with
  | v -> v
  | exception Fault.Panic (_, detail) ->
      fault loc (Printf.sprintf "this operation has no value: %s" detail)

(* The value of the integer expression [e], read where [Self] is [self]. No other
   type parameter gives a constant in a constant's value: the bounds of an impl
   don't reach its constants, and a trait's parameters have none.
   [operand] tells whether it is in an operand of an integer operator. *)
let rec compute t ~self ~operand (e : expr) =
  let k = match kind e.ty with Some k -> k | None -> nothing () in
  match e.desc with
  | Int text -> Ints.of_literal text
  (* numbers.negative-literals *)
  | Unary (Neg, { desc = Int text; _ }) -> Int64.neg (Ints.of_literal text)
  | Unary (Neg, x) -> (
      let v = compute t ~self ~operand x in
      if operand then guarded e.loc (fun () -> Ints.neg k v)
      else
        match Ints.neg k v with
        | n -> n
        | exception Fault.Panic _ -> raise First_use)
  | Unary (Not, x) -> Ints.lognot k (compute t ~self ~operand:true x)
  | Binary (op, a, b) -> (
      let x = compute t ~self ~operand:true a in
      let y = compute t ~self ~operand:true b in
      match (Int_operators.same_type op, Int_operators.shift op, kind b.ty) with
      | Some apply, _, _ -> guarded e.loc (fun () -> apply k x y)
      | None, Some shift, Some by -> guarded e.loc (fun () -> shift k ~by x y)
      | None, _, _ -> nothing ())
  | Constant item -> named t ~operand e (Named (Global item)) None
  | Member_constant (owner, name, _) ->
      named t ~operand e (Named (Assoc (owner, name))) None
  | Trait_constant (trait, name, ty) -> (
      match (T.resolve ty, self) with
      | Con (owner, _), _ | Param _, Some owner ->
          let own = Named (Of_impl (trait, owner, name)) in
          if Hashtbl.mem t.entries own then named t ~operand e own None
          else named t ~operand e (Default (trait, name)) (Some owner)
      | _ -> nothing ())
  | _ -> nothing ()

(* The value of a constant that an expression names. *)
and named t ~operand (e : expr) key self =
  match value t key self with
  | Known v -> v
  | No_value -> nothing ()
  | Panics when operand ->
      fault e.loc "computing this constant panics, so this operand has no value"
  | Panics -> raise First_use

(* Each constant is computed once. One that a cycle reaches has no value: the
   cycle is its error (declarations.constant-cycles). *)
and value t key self =
  match Hashtbl.find_opt t.values (key, self) with
  | Some v -> v
  | None ->
      Hashtbl.replace t.values (key, self) No_value;
      let v =
        match Hashtbl.find_opt t.entries key with
        | Some (Code e) -> (
            match compute t ~self ~operand:false e with
            | v -> Known v
            | exception First_use -> Panics
            | exception Stop _ -> No_value)
        | Some (Native | Broken) | None -> No_value
      in
      Hashtbl.replace t.values (key, self) v;
      v

(* The first operation of a constant's value, in evaluation order, that
   panics in the check (E0355). *)
let rec first_fault t (e : expr) =
  match e.desc with
  | _ when is_operation e -> (
      match compute t ~self:None ~operand:false e with
      | _ -> None
      | exception Stop found -> found)
  | Unary (_, x) -> first_fault t x
  | Tuple es | List es | Construct (_, _, es) ->
      List.find_map (first_fault t) es
  | Record (_, _, fields) ->
      List.find_map (fun (_, x) -> first_fault t x) fields
  | _ -> None

let faults entries =
  let t = table (List.map (fun e -> (e.key, e.value)) entries) in
  List.filter_map
    (fun entry ->
      match entry.value with
      | Native | Broken -> None
      | Code e ->
          Option.map
            (fun { loc; message } ->
              let d =
                {
                  Diagnostic.code = Code.e0355;
                  file = entry.module_.file;
                  line = loc.line;
                  col = loc.col;
                  message;
                }
              in
              (entry.key, entry.module_, d))
            (first_fault t e))
    entries

(* facts.known-signs: whether [e] is written as a literal constant's value is.
   [operand] tells whether it is in an operand of an integer operator, where it
   may name another literal constant. *)
let rec literal t ~operand (e : expr) =
  match e.desc with
  | Int _ | Unary (Neg, { desc = Int _; _ }) -> true
  | Unary (Neg, x) -> operand && literal t ~operand x
  | Constant item -> operand && literal_constant t (Named (Global item))
  | Member_constant (owner, name, _) ->
      operand && literal_constant t (Named (Assoc (owner, name)))
  | _ -> is_operation e && List.for_all (literal t ~operand:true) (operands e)

and literal_constant t key =
  match Hashtbl.find_opt t.literals key with
  | Some known -> known
  | None ->
      Hashtbl.replace t.literals key false;
      let known =
        match Hashtbl.find_opt t.entries key with
        | Some (Code e) -> is_integer e && literal t ~operand:false e
        | Some (Native | Broken) | None -> false
      in
      Hashtbl.replace t.literals key known;
      known

let literal_constants (program : program) =
  let of_module =
    List.map (fun (i, d) -> (Named (Global i), d)) program.constants
  and of_types =
    List.map
      (fun ((i, name), d) -> (Named (Assoc (i, name)), d))
      program.member_constants
  in
  let t = table (of_module @ of_types) in
  fun constant ->
    let key = Named constant in
    match (literal_constant t key, Hashtbl.find_opt t.entries key) with
    | true, Some (Code e) -> (
        match (value t key None, kind e.ty) with
        | Known v, Some k -> Some (Ints.to_string k v)
        | _ -> None)
    | _ -> None
