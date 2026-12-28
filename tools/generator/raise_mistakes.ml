(* A function that raises and whose row names no [raise], with callers that
   would be right if it did (errors.rows-that-lack-a-raise). *)

open Code

let wanted seed = seed mod 4 = 3

(* What the function raises: its type as a row names it, the item that
   declares the type, the value raised, and the arms that catch it. *)
type error = {
  name : string;
  declared : line list list;
  raised : string;
  arms : string list;
}

let errors =
  [
    {
      name = "str";
      declared = [];
      raised = "\"planted {n}\"";
      arms = [ "e => e.len()" ];
    };
    {
      name = "PlantedError";
      declared = [ line "type PlantedError = | PlantedOdd(i64) | PlantedNone" ];
      raised = "PlantedOdd(n)";
      arms = [ "PlantedOdd(m) => m"; "PlantedNone => 0" ];
    };
    {
      name = "PlantedPlace";
      declared = [ line "type PlantedPlace = { line: i64, n: i64 }" ];
      raised = "PlantedPlace { line: 1, n }";
      arms = [ "{ line: 1, .. } => 0"; "e => e.n" ];
    };
  ]

let expected = " //~ ERROR E0502"

(* The lines of the body that raises when [n] is odd, where [n] is in scope. *)
let body error =
  [
    (0, Printf.sprintf "if n %% 2 != 0 { raise %s }%s" error.raised expected);
    (0, "n / 2");
  ]

(* Each way to declare the function, with its call on an expression. *)
let causes =
  [
    ( (fun error ->
        [ block_lines "fn planted_half(n: i64) -> i64 {" (body error) "}" ]),
      Printf.sprintf "planted_half(%s)" );
    ( (fun error ->
        [
          line "type Planted = { n: i64 }";
          block_lines "impl Planted {"
            (block_lines "fn planted_half(self) -> i64 {"
               ((0, "let n = self.n") :: body error)
               "}")
            "}";
        ]),
      Printf.sprintf "Planted { n: %s }.planted_half()" );
    ( (fun error ->
        [
          line "type Planted = { n: i64 }";
          block_lines "trait PlantedTrait {"
            (line "fn planted_half(self) -> i64")
            "}";
          block_lines "impl PlantedTrait for Planted {"
            (block_lines "fn planted_half(self) -> i64 {"
               ((0, "let n = self.n") :: body error)
               "}")
            "}";
        ]),
      Printf.sprintf "Planted { n: %s }.planted_half()" );
    ( (fun error ->
        [
          block_lines
            (Printf.sprintf "fn planted_inner(n: i64) -> i64 / raise<%s> {"
               error.name)
            [
              (0, Printf.sprintf "if n %% 2 != 0 { raise %s }" error.raised);
              (0, "n / 2");
            ]
            "}";
          line
            ("fn planted_half(n: i64) -> i64 { try planted_inner(n) }"
           ^ expected);
        ]),
      Printf.sprintf "planted_half(%s)" );
  ]

(* The callers, each with a body of its own, given the error and the call. *)
let callers =
  [
    (fun error call ->
      line
        (Printf.sprintf
           "fn planted_passed(n: i64) -> i64 / raise<%s> { try %s + 1 }"
           error.name (call "n")));
    (fun error call ->
      block_lines "fn planted_caught(n: i64) -> i64 {"
        (block_lines
           (Printf.sprintf "try %s catch {" (call "n + 2"))
           (List.map (fun arm -> (0, arm)) error.arms)
           "}")
        "}");
    (fun _ call ->
      block_lines "fn planted_kept(n: i64) -> i64 {"
        (block_lines
           (Printf.sprintf "match Result.of(|| try %s) {" (call "n + 3"))
           [ (0, "Ok(m) => m"); (0, "Err(_) => 0") ]
           "}")
        "}");
    (fun _ call ->
      line
        (Printf.sprintf
           "test \"planted\" { assert Result.of(|| try %s) == Ok(2) }"
           (call "4")));
    (* Its own row lacks what it passes on, and the test catches that. *)
    (fun _ call ->
      line
        (Printf.sprintf "fn planted_chained(n: i64) -> i64 { try %s + 5 }"
           (call "n"))
      @ line
          "test \"planted chain\" { assert (try planted_chained(4) catch _ => \
           7) == 7 }");
    (fun error call ->
      line
        (Printf.sprintf
           "fn planted_mapped(ns: List<i64>) -> List<i64> / raise<%s> { try \
            ns.map(|n| %s + 6) }"
           error.name (call "n")));
  ]

let items seed =
  let r = Pick.make (seed + 77) in
  let error = Pick.one r errors in
  let declared, call = Pick.one r causes in
  let first = Pick.below r (List.length callers) in
  let count = Pick.between r 1 (List.length callers) in
  let used i =
    (i - first + List.length callers) mod List.length callers < count
  in
  error.declared @ declared error
  @ (List.filteri (fun i _ -> used i) callers
    |> List.map (fun caller -> caller error call))

let scatter seed planted items =
  let r = Pick.make (seed + 78) in
  List.fold_left
    (fun items item ->
      let at = Pick.below r (List.length items + 1) in
      List.filteri (fun i _ -> i < at) items
      @ [ item ]
      @ List.filteri (fun i _ -> i >= at) items)
    items planted
