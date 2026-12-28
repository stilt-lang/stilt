(** The order in which the diagnostics of a program are listed: a cause before
    what it may have caused (errors.order). *)

type file = {
  path : string;
  text : string;
  extents : Syntax_parts.extent list Lazy.t;  (** Its items. *)
}

val sort : file list -> Diagnostic.t list -> Diagnostic.t list
(** The diagnostics of a program of these files, in the order of errors.order.
    One in another file, a manifest, comes before the others. *)
