(** The checks of function values whose types name limits, where they are made
    (facts.limited-function-values). *)

val errors :
  Env.t ->
  Implicit.t ->
  constant:(Tast.expr -> Accept_code.num option) ->
  file:string ->
  through:Hir.var list ->
  Tast.block ->
  Diagnostic.t list
(** The E0204 of a body whose non-escaping parameters are [through], one for
    each line and limit: in each closure literal whose type names limits, each
    operation that breaks one, as though the closure were a function limited by
    them, and each stored call open for one, its calls through the parameters of
    the function around it included; and each function or method named as a
    value of a type that names a limit, which has the fact or a stored call open
    for it. [constant] gives the constants of the rules of acceptance. *)
