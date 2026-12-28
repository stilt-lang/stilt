(** The values that C holds in its memory, read and written as C lays them out
    (c.records and c.element-types). An address is an [int64]. *)

val read : Foreign_layout.t -> int64 -> Value.value
(** The value at an address. *)

val read_list : Foreign_layout.t -> int64 -> int64 -> Value.value list
(** [read_list elem address n] reads [n] values one after another from [address]
    on, none for a negative [n]. *)

val write : Foreign_layout.t -> int64 -> Value.value -> unit
(** Writes a value at an address, the bytes that none of its fields holds as 0.
*)

val lend : Foreign_layout.t -> Value.value list -> int64
(** [lend elem xs] copies a list's elements into a new C buffer, one after
    another, and gives its address, which isn't 0 even for no element
    (c.lending-buffer). {!Foreign.free} frees it. *)

val zero : Foreign_layout.t -> Value.value
(** The value that C holds as bytes that are all 0 (c.module-std-c). *)
