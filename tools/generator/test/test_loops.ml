(* Tests of the programs of loops, which every check of a release build
   compares with the reference interpreter. *)

open Stilt_gen

let words = String.split_on_char ' '

(* The functions of a program that are declared at the start of a line, each as
   its name and its body's lines. *)
let functions text =
  let rec go = function
    | l :: rest when String.starts_with ~prefix:"fn " l ->
        let rec take body = function
          | "}" :: rest -> (List.rev body, rest)
          | l :: rest -> take (String.trim l :: body) rest
          | [] -> (List.rev body, [])
        in
        let body, rest = take [] rest in
        let name = List.hd (String.split_on_char '(' (List.nth (words l) 1)) in
        (name, body) :: go rest
    | _ :: rest -> go rest
    | [] -> []
  in
  go (String.split_on_char '\n' text)

let seeds = List.init 300 (fun i -> i + 1)

(* A program with two equal bodies has the warning W0302, which the comparison
   with the reference interpreter takes for a failure (docs.duplicate-bodies).
   Those that call the drawn functions, whose names start with [run_] and
   [trap_], differ in the function that each calls. *)
let%expect_test "no two bodies of a program are equal" =
  let equal = ref [] in
  let look seed =
    let seen = Hashtbl.create 100 in
    let one (name, body) =
      let key = Test_bodies.unnamed body in
      let calls = List.exists (fun p -> String.starts_with ~prefix:p name) in
      if
        (not (calls [ "run_"; "trap_" ]))
        && Code.tokens (String.concat "\n" body) + 2 >= 20
      then
        match Hashtbl.find_opt seen key with
        | Some first -> equal := (seed, first, name) :: !equal
        | None -> Hashtbl.add seen key name
    in
    List.iter one (functions (Csmith_loops.program seed))
  in
  List.iter look seeds;
  List.iter (fun (s, a, b) -> Printf.printf "%d: %s, %s\n" s a b) !equal;
  [%expect {||}]

(* The counts that `just differential` relies on: 36 functions a program, each
   called from [main], eight of them with arguments that make them panic too. *)
let%expect_test "a program calls each of its 36 functions" =
  let counts seed =
    let all = functions (Csmith_loops.program seed) in
    let main = String.concat "\n" (List.assoc "main" all) in
    let called prefix =
      let is (name, _) =
        let n = String.length prefix in
        String.starts_with ~prefix name
        && List.mem_assoc (String.sub name n (String.length name - n)) all
        && List.exists
             (String.starts_with ~prefix:(name ^ "("))
             (words (String.concat " " (String.split_on_char '\n' main)))
      in
      List.length (List.filter is all)
    in
    (called "run_", called "trap_")
  in
  List.sort_uniq compare (List.map counts seeds)
  |> List.iter (fun (run, trap) ->
      Printf.printf "%d called, %d of them risky\n" run trap);
  [%expect {| 36 called, 8 of them risky |}]
