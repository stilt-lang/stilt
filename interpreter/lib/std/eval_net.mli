(** The natives of [std.net] (std.net, std.net-listeners, std.net-streams,
    std.net-datagrams and std.net-scopes). Opening, accepting and writing raise
    {!Eval_state.Raised} with their [std.io.IoError] when they fail; reads end
    where they fail. *)

val native :
  Eval_state.t ->
  Eval_state.frame ->
  Ast.loc ->
  string ->
  Value.value array ->
  Value.value
(** [native t fr loc name args] runs the native [name] of [std.net]. The scoped
    natives call their callback from [loc], and close the handle they opened
    however the callback ends but by a panic, which ends the run. *)
