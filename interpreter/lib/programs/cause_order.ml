(* The order in which the diagnostics of a program are listed (errors.order).

   A file is cut into declarations by lines: one starts at the first line of
   each item and of each member of a block, and at the line after the last one
   of what comes before it, where its doc comments are. *)

open Syntax_parts
module Names = Set.Make (String)
module Lines = Map.Make (Int)

type file = { path : string; text : string; extents : extent list Lazy.t }

type declaration = {
  names : Names.t;  (** What it declares. *)
  words : Names.t;  (** The words of its text. *)
  found : Diagnostic.t list;
  mutable listed : bool;
}

let by_position (a : Diagnostic.t) (b : Diagnostic.t) =
  compare (a.file, a.line, a.col, a.code) (b.file, b.line, b.col, b.code)

let is_word = function
  | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> true
  | _ -> false

(* The end of the word of [s] from [i]. *)
let rec word_end s i =
  if i < String.length s && is_word s.[i] then word_end s (i + 1) else i

let words s =
  let rec go found i =
    if i >= String.length s then found
    else
      let e = word_end s i in
      if e = i then go found (i + 1)
      else go (Names.add (String.sub s i (e - i)) found) e
  in
  go Names.empty 0

(* The name that an item declares, which the word at its place in [lines] is. *)
let name_of lines (e : extent) =
  match e.kind with
  | Test | Impl | Other -> Names.empty
  | Fn | Const | Type | Trait | Syntax | Effect | Macro ->
      let line = lines.(e.name.line - 1) in
      let from = e.name.col - 1 in
      Names.singleton (String.sub line from (word_end line from - from))

let is_syntax_error (d : Diagnostic.t) = (d.code :> string) < "E0200"

(* The lines where the declarations of a file start, with what each declares.
   An item whose lines hold a syntax error of [found] counts as one, its doc
   comments and members included. *)
let starts lines extents found =
  let breaks = List.filter is_syntax_error found in
  let broken first last =
    List.exists
      (fun (d : Diagnostic.t) -> first <= d.line && d.line <= last)
      breaks
  in
  let add line names =
    Lines.update line (fun known ->
        Some (Names.union names (Option.value ~default:Names.empty known)))
  in
  let rec go previous found = function
    | [] -> found
    | (e : extent) :: rest ->
        let gap = min (previous + 1) e.first.line in
        let found =
          if broken gap e.last.line then add gap (name_of lines e) found
          else
            let found = add gap Names.empty found in
            let found = add e.first.line (name_of lines e) found in
            let block =
              Option.fold ~none:e.first.line
                ~some:(fun (b : Ast.loc) -> b.line)
                e.block
            in
            go block found e.members
        in
        go e.last.line found rest
  in
  go 0 (Lines.singleton 1 Names.empty) extents

(* The declarations of a file that have some of [found], in order. *)
let declarations file found =
  let lines = Array.of_list (String.split_on_char '\n' file.text) in
  let starts = starts lines (Lazy.force file.extents) found in
  let start (d : Diagnostic.t) =
    fst (Lines.find_last (fun line -> line <= max 1 d.line) starts)
  in
  let text from =
    let next = Lines.find_first_opt (fun line -> line > from) starts in
    let until = Option.fold ~none:(Array.length lines + 1) ~some:fst next in
    let until = min until (Array.length lines + 1) in
    String.concat "\n"
      (Array.to_list (Array.sub lines (from - 1) (until - from)))
  in
  List.fold_left
    (fun by_start d ->
      Lines.update (start d)
        (fun ds -> Some (d :: Option.value ~default:[] ds))
        by_start)
    Lines.empty found
  |> Lines.bindings
  |> List.map (fun (from, ds) ->
      {
        names = Lines.find from starts;
        words = words (text from);
        found = List.sort by_position ds;
        listed = false;
      })

let sort files found =
  let of_file f =
    List.filter (fun (d : Diagnostic.t) -> d.file = f.path) found
  in
  let files =
    List.sort (fun a b -> String.compare a.path b.path) files
    |> List.filter_map (fun f ->
        match of_file f with [] -> None | ds -> Some (f, ds))
  in
  let elsewhere (d : Diagnostic.t) =
    not (List.exists (fun (f, _) -> f.path = d.file) files)
  in
  let all = List.concat_map (fun (f, ds) -> declarations f ds) files in
  let rec list listed d =
    if d.listed then listed
    else (
      d.listed <- true;
      let named other = not (Names.disjoint other.names d.words) in
      let causes = List.filter named all in
      List.rev_append d.found (List.fold_left list listed causes))
  in
  List.sort by_position (List.filter elsewhere found)
  @ List.rev (List.fold_left list [] all)
