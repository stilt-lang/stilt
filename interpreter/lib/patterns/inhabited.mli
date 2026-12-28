(** Which types have values (patterns.types-without-values). *)

val is_prelude : Types.ty -> string -> bool
(** Whether a type is the prelude's type of this name. *)

val subst : Env.type_info -> Types.ty list -> Types.ty -> Types.ty
(** A type written in a declaration, for the arguments of a use of it. *)

val array_size : Types.ty -> int option
(** The size of an array whose size is known (generics.array-exhaustiveness). *)

val inhabited : Env.t -> Types.ty -> bool
(** Whether a type has values. *)
