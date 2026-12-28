(** What the reference interpreter does with C (c.linking, c.calls and
    c.both-implementations), through its own stubs over the platform's loader
    and libffi: the libraries a program links, its foreign calls, and the memory
    that lent lists and strings copy into. *)

val kind : Types.ty -> int
(** The C type that a foreign call passes a type as (c.types-c-takes), by its
    number in foreign_stubs.c: one for each number type, one for [bool], one for
    every address, and 0 for [()]. *)

val load : string -> bool
(** [load name] loads the library [name] as the dynamic loader finds
    [libNAME.dylib] on macOS and [libNAME.so] elsewhere, its functions visible
    to every later call, and tells whether it found it (c.loading-libraries). *)

val call :
  string -> Types.ty list -> Types.ty -> Value.value list -> Value.value
(** [call name params ret args] calls the C function [name], found among the C
    library and the libraries loaded, with arguments of types [params], and
    gives its result, of type [ret] (c.calls). A name that nothing loaded
    defines ends the program, as running out of memory does.

    @raise Eval_state.Fatal for a name that nothing defines. *)

val read : Types.ty -> int64 -> Value.value
(** [read t address] is the value at [address] of a type [t] that C holds as one
    number, [bool] or address, in its width. A byte other than 0 is [true]
    (c.element-types). *)

val write : Types.ty -> int64 -> Value.value -> unit
(** [write t address v] writes [v], of such a type [t], at [address]. *)

val zero : Types.ty -> Value.value
(** The value of such a type that C holds as bytes that are all 0. *)

val alloc : int -> int64
(** A new C buffer of a number of bytes, each 0, whose address isn't 0 even for
    no byte. {!free} frees it.

    @raise Out_of_memory when there is no room for it. *)

val clear : int64 -> int -> unit
(** [clear address n] writes 0 in the [n] bytes from [address] on. *)

val c_string : string -> int64
(** A new C buffer holding the bytes of a string and a NUL. {!free} frees it. *)

val to_str : int64 -> string
(** The bytes at an address up to the NUL, each maximal subpart of an invalid
    UTF-8 sequence replaced by one U+FFFD. *)

val free : int64 -> unit
