(* Standard error, as the program writes to it and as a report of how it ends does
   (program.panic-report): the report starts on a line of its own. *)

(* Writes a text of the program to standard error, at once. *)
val write : string -> unit

(* Notes that the program wrote a text to this stream, which is standard error under
   [test], where what a test prints goes there. *)
val wrote : out_channel -> string -> unit

(* Writes a report, after a newline when the program left a line open. *)
val report : string -> unit
