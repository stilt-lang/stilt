(* Where the tokens of a file are cut into parts (errors.parts), and those of the block of a
   trait or an impl that breaks into its members (errors.broken-blocks). *)

type token = Lexer.token

(* The tokens that begin a part, given the token after them: [macro] and a
   [meta] that [use] follows among them (errors.parts, macros.procedural-declarations and
   macros.meta-use). [meta] is a contextual keyword, so the lexer gives it as a name
   (lexical.contextual-keywords). *)
let item_start (token : Token.t) (next : Token.t option) =
  Syntax_foreign.starts ~block:false token next
  ||
  match (token, next) with
  | ( ( USE | IMPL | PUB | EXTERN | FN | TYPE | TRAIT | CONST | TEST | SYNTAX
      | EFFECT | MACRO | DOC _ | MISPLACED_DOC ),
      _ )
  | (META | LIDENT "meta"), Some USE ->
      true
  | _ -> false

let member_start (token : Token.t) (next : Token.t option) =
  Syntax_foreign.starts ~block:true token next
  ||
  match token with
  | FN | CONST | PUB | DOC _ | MISPLACED_DOC -> true
  | _ -> false

(* The bracket depth after [t]: a closing bracket closes the innermost open
   bracket, whatever its kind. *)
let step depth (t : token) =
  match t.token with
  | LPAREN | LBRACKET | LBRACE -> depth + 1
  | RPAREN | RBRACKET | RBRACE -> max 0 (depth - 1)
  | _ -> depth

(* The parts of the tokens from [lo] to [hi], as ranges: a part ends at each
   separator outside brackets that a token accepted by [starts] follows. *)
let cut ~starts (ts : token array) lo hi =
  let rec go i depth start acc =
    if i >= hi then List.rev ((start, hi) :: acc)
    else
      let t = ts.(i) in
      let next j = if j < hi then Some ts.(j).token else None in
      if
        t.token = SEP && depth = 0
        && i + 1 < hi
        && starts ts.(i + 1).token (next (i + 2))
      then go (i + 1) depth (i + 1) ((start, i) :: acc)
      else go (i + 1) (step depth t) start acc
  in
  if lo >= hi then [] else go lo 0 lo []

(* The index of the bracket that closes the [{] at [b], or [hi]. *)
let block_close (ts : token array) b hi =
  let rec go i depth =
    if i >= hi then hi
    else
      let d = step depth ts.(i) in
      if d = 0 then i else go (i + 1) d
  in
  go (b + 1) 1

(* Whether the token at [i] starts its line and is a word of Stilt that begins
   a member. *)
let starts_member_line (ts : token array) i =
  match ts.(i).token with
  | FN | CONST | PUB -> i = 0 || ts.(i - 1).line < ts.(i).line
  | _ -> false

(* The members of the block whose [{] is at [b], as ranges, and the index of
   the bracket that closes the block, or [hi] (errors.broken-blocks). The block
   is cut as a file is. Inside a bracket that a member leaves open, and after
   it, it is also cut before each line that starts in the members' column with a
   word that begins a member, or before the doc comments just above it. What
   follows such a cut is directly inside the block. *)
let cut_members (ts : token array) b hi =
  let rec column i =
    if i >= hi then None
    else if starts_member_line ts i then Some ts.(i).col
    else column (i + 1)
  in
  let column = column (b + 1) in
  let starts i =
    i < hi && starts_member_line ts i && Some ts.(i).col = column
  in
  let is_doc i = match ts.(i).token with DOC _ -> true | _ -> false in
  let resumes i =
    if is_doc i then starts (i + 1) else starts i && not (is_doc (i - 1))
  in
  let next j = if j < hi then Some ts.(j).token else None in
  let rec go i depth left_open start acc =
    if i >= hi then (List.rev ((start, hi) :: acc), hi)
    else
      let separated = i > b + 1 && ts.(i - 1).token = SEP in
      let listed =
        depth = 1 && separated && member_start ts.(i).token (next (i + 1))
      in
      let begins = listed || ((depth > 1 || left_open) && resumes i) in
      let part = (start, if separated then i - 1 else i) in
      let left_open = left_open || (begins && depth > 1) in
      let start, depth, acc =
        if begins then (i, 1, part :: acc) else (start, depth, acc)
      in
      let depth = step depth ts.(i) in
      if depth = 0 then (List.rev ((start, i) :: acc), i)
      else go (i + 1) depth left_open start acc
  in
  let members, close = go (b + 1) 1 false (b + 1) [] in
  ((if close = b + 1 then [] else members), close)
