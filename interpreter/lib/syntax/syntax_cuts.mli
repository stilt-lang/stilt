(** Where the tokens of a file are cut into parts (errors.parts), and those of
    the block of a trait or an impl that breaks into its members
    (errors.broken-blocks). *)

val item_start : Token.t -> Token.t option -> bool
(** Whether a token, given the token after it, begins a part: [use], [impl],
    [pub], [fn], [type], [trait], [const], [test], [syntax], [effect], [macro],
    a [meta] that [use] follows, or a doc comment. *)

val member_start : Token.t -> Token.t option -> bool
(** Whether a token, given the token after it, begins a member of a block: [fn],
    [const], [pub], a doc comment, or another language's word for a function. *)

val step : int -> Lexer.token -> int
(** The bracket depth after a token: a closing bracket closes the innermost open
    bracket, whatever its kind. *)

val cut :
  starts:(Token.t -> Token.t option -> bool) ->
  Lexer.token array ->
  int ->
  int ->
  (int * int) list
(** [cut ~starts ts lo hi] cuts the tokens from [lo] to [hi] into parts, as
    ranges: before each token that [starts] accepts, given the token after it,
    and that follows a separator outside brackets, which is in neither part. *)

val block_close : Lexer.token array -> int -> int -> int
(** [block_close ts b hi] is the index of the bracket that closes the [{] at
    [b], or [hi]. *)

val cut_members : Lexer.token array -> int -> int -> (int * int) list * int
(** [cut_members ts b hi] cuts the block whose [{] is at [b] into its members,
    as ranges, and gives the index of the bracket that closes the block, or
    [hi]. *)
