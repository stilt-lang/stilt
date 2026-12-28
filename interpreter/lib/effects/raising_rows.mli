(** The functions whose rows lack a raise, and what each body reports once those
    rows raise the error type (errors.rows-that-lack-a-raise). *)

type body = {
  file : string;
  at : Ast.loc;  (** Where the body is known by, as its declaration's name. *)
  errors : Diagnostic.t list;  (** Those of phase 1. *)
  later : Diagnostic.t list;  (** Those of phases 2 and 3. *)
  own_raise : Diagnostic.t option;
      (** The E0502 of the function's own row for raising, one of [errors]. *)
  lacking : Env.row_owner option;
      (** The row that lacks a raise, since this body raises. *)
}
(** What one check of a body finds. *)

type kept = file:string -> Ast.loc -> Diagnostic.t option
(** The [own_raise] of the first check of each body. *)

val lacking : Env.t -> raises:bool -> Env.fn_sig -> Env.row_owner -> bool
(** Whether a row names no [raise] although a function whose row it is raises,
    or, for a method of an impl, whose row is the trait's method's, although the
    method's own row names one. *)

val settle :
  raising:('env -> Env.row_owner -> 'env) ->
  recheck:('env -> kept -> body list -> body list) ->
  owned:(body -> Env.row_owner -> bool) ->
  names:(body -> string list) ->
  'env ->
  body list ->
  body list
(** [settle ~raising ~recheck ~owned ~names env first]: the bodies as they are
    reported, from what the check against the rows as they are written finds.
    [raising env row] is [env] where [row] also raises the error type, and
    [recheck env kept bodies] checks [bodies] again against it, and may check
    other bodies of their declarations too. [owned body row] tells whether the
    package of a body declares a row, which it could then change.

    Each round checks again the bodies with a diagnostic that name the function
    of a row that the last round found, which [names] tells, and no others: a
    body uses a function's row only where it names the function. *)
