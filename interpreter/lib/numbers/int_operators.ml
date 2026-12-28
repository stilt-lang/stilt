(* The integer operators (numbers.integer-panics, numbers.wrapping,
   numbers.shifts and numbers.bitwise-operators). *)

let same_type : Ast.binary -> (Ints.kind -> int64 -> int64 -> int64) option =
  function
  | Add -> Some Ints.add
  | Sub -> Some Ints.sub
  | Mul -> Some Ints.mul
  | Div -> Some Ints.div
  | Rem -> Some Ints.rem
  | Add_wrap -> Some Ints.add_wrap
  | Sub_wrap -> Some Ints.sub_wrap
  | Mul_wrap -> Some Ints.mul_wrap
  | Bit_and -> Some (fun _ -> Ints.logand)
  | Bit_or -> Some (fun _ -> Ints.logor)
  | Bit_xor -> Some (fun _ -> Ints.logxor)
  | Shl | Shr | Eq | Ne | Lt | Le | Gt | Ge | And | Or -> None

let shift :
    Ast.binary -> (Ints.kind -> by:Ints.kind -> int64 -> int64 -> int64) option
    = function
  | Shl -> Some Ints.shift_left
  | Shr -> Some Ints.shift_right
  | _ -> None
