(* Tests that no two functions of a bundle have equal bodies, which W0302 would
   report (docs.duplicate-bodies). *)

open Stilt_gen

let lines text = String.split_on_char '\n' text
let indent l = String.length l - String.length (String.trim l)

(* Whether [l] opens a function whose code is drawn: one of a program's own,
   [g12], one that uses a macro, [mf12], one of a module of macros, [h12], or
   the method [weight] of the trait. *)
let drawn l =
  let named p =
    let start = "fn " ^ p and l = String.trim l in
    let n = String.length start in
    String.starts_with ~prefix:start l
    && String.length l > n
    && (l.[n] = '(' || (l.[n] >= '0' && l.[n] <= '9'))
  in
  List.exists named [ "g"; "mf"; "h"; "weight" ]
  && String.ends_with ~suffix:"{" l

(* The bodies of the functions of [text] whose code is drawn, each as its
   lines. *)
let bodies text =
  let rec take closing body = function
    | l :: rest when l <> closing -> take closing (String.trim l :: body) rest
    | rest -> (List.rev body, rest)
  in
  let rec go = function
    | l :: rest when drawn l ->
        let body, rest = take (String.make (indent l) ' ' ^ "}") [] rest in
        body :: go rest
    | _ :: rest -> go rest
    | [] -> []
  in
  go (lines text)

(* The body with the number of each name left out, so that two bodies that
   differ in their names alone are one. A number that is no part of a name,
   such as a mark, stays. *)
let unnamed body =
  let letter c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') in
  let digit c = c >= '0' && c <= '9' in
  let out = Buffer.create 256 and named = ref false in
  String.iter
    (fun c ->
      if letter c || (c = '_' && !named) then named := true
      else if not (digit c) then named := false;
      if not (digit c && !named) then Buffer.add_char out c)
    (String.concat "\n" body);
  Buffer.contents out

(* A thousand consecutive seeds, a hundred times as many as a bundle holds:
   of the bodies that W0302 compares, of 20 tokens or more with their braces
   (docs.body-size), no two are equal, whatever their names. *)
let%expect_test "no two bodies are equal" =
  let seen = Hashtbl.create 10_000 and equal = ref 0 in
  let look body =
    let key = unnamed body in
    if Hashtbl.mem seen key then incr equal else Hashtbl.add seen key ()
  in
  for seed = 20261213255001 to 20261213256000 do
    List.concat_map (fun (_, text) -> bodies text) (Csmith.module_files seed)
    |> List.filter (fun body -> Code.tokens (String.concat "\n" body) + 2 >= 20)
    |> List.iter look
  done;
  Printf.printf "thousands of bodies: %b, equal: %d\n"
    (Hashtbl.length seen > 3000)
    !equal;
  [%expect {| thousands of bodies: true, equal: 0 |}]
