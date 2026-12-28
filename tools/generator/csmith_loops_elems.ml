(* The elements of the lists that the loops of {!Csmith_loops} fill: for each
   type, how an element is made from an integer, read as one, changed, and
   changed in place. Each has its own layout in a list: a word, a narrow
   scalar, several words, or a reference that is counted. No operation here
   can panic when the integers are small. *)

open Code

type t = {
  ty : string;
  tag : string;
  make : string -> string;
  read : string -> string;
  step : Pick.t -> string -> string;
  poke : Pick.t -> string -> string -> line list;
}

let spf = Printf.sprintf
let small r = Pick.between r 1 9
let assign place value = line (spf "%s = %s" place value)

(* The operations of an integer type that wrap, or that can't overflow. *)
let int_step r x =
  Pick.one r
    [
      spf "(%s ^ %d)" x (small r);
      spf "(%s +%% %d)" x (small r);
      spf "(%s *%% %d)" x (Pick.between r 2 3);
      spf "%s.max(%d)" x (small r);
    ]

(* An integer type, whose elements are made by [make] and read by [read]. *)
let int ty make read =
  {
    ty;
    tag = ty;
    make;
    read;
    step = int_step;
    poke =
      (fun r place v ->
        match Pick.below r 3 with
        | 0 -> assign place (make v)
        | 1 -> line (spf "%s +%%= %d" place (small r))
        | _ -> line (spf "%s ^= %d" place (small r)));
  }

let i64 = int "i64" Fun.id Fun.id

let narrow ty =
  let back = if ty = "u64" then "wrap_to_i64" else "to_i64" in
  int ty (fun e -> spf "(%s).wrap_to_%s()" e ty) (fun x -> spf "%s.%s()" x back)

let f64 =
  {
    ty = "f64";
    tag = "f64";
    make = spf "((%s).to_f64() * 0.5)";
    read = (fun x -> spf "(%s.floor().to_i64() else 5)" x);
    step =
      (fun r x ->
        Pick.one r
          [
            spf "(%s + 1.25)" x;
            spf "(%s * %d.0)" x (small r);
            spf "%s.max(2.0)" x;
          ]);
    poke = (fun r place _ -> line (spf "%s -= %d.5" place (small r)));
  }

let bool =
  {
    ty = "bool";
    tag = "bool";
    make = spf "((%s) %% 3 != 0)";
    read = spf "(if %s { 4 } else { 9 })";
    step = (fun r x -> if Pick.chance r 0.5 then spf "!%s" x else x);
    poke = (fun _ place v -> assign place (spf "((%s) %% 2 == 0)" v));
  }

let str =
  {
    ty = "str";
    tag = "str";
    make = spf "\"s{%s}\"";
    read = spf "%s.len()";
    step =
      (fun r x ->
        Pick.one r
          [
            spf "\"{%s}!\"" x;
            spf "\"{%s.len()}{%s}\"" x x;
            spf "%s.ascii_upper()" x;
          ]);
    poke =
      (fun r place v ->
        if Pick.chance r 0.5 then assign place (spf "\"{%s}.\"" place)
        else assign place (spf "\"p{%s}\"" v));
  }

let pair =
  {
    ty = "(i64, str)";
    tag = "pair";
    make = (fun e -> spf "(%s, \"t{%s}\")" e e);
    read = spf "%s.0";
    step = (fun r x -> spf "(%s.0 +%% %d, %s.1)" x (small r) x);
    poke =
      (fun r place v ->
        if Pick.chance r 0.5 then assign (place ^ ".0") v
        else assign (place ^ ".1") (spf "\"{%s.1}-\"" place));
  }

let packed =
  {
    ty = "(u8, bool, i32)";
    tag = "packed";
    make =
      (fun e ->
        spf "((%s).wrap_to_u8(), (%s) %% 2 == 0, (%s).wrap_to_i32())" e e e);
    read = (fun x -> spf "((%s.0.to_i64() *%% 4) ^ %s.2.to_i64())" x x);
    step = (fun r x -> spf "(%s.0 +%% %d, !%s.1, %s.2 ^ 6)" x (small r) x x);
    poke =
      (fun r place _ ->
        if Pick.chance r 0.5 then line (spf "%s.0 ^= %d" place (small r))
        else assign (place ^ ".1") ("!" ^ place ^ ".1"));
  }

let option =
  {
    ty = "Option<i64>";
    tag = "option";
    make = (fun e -> spf "(if (%s) %% 3 == 0 { None } else { Some(%s) })" e e);
    read = spf "(%s else 7)";
    step = (fun r x -> spf "%s.map(|w| w +%% %d)" x (small r));
    poke = (fun _ place v -> assign place (spf "Some(%s)" v));
  }

let list =
  {
    ty = "List<i64>";
    tag = "list";
    make = (fun e -> spf "[%s, %s]" e e);
    read = (fun x -> spf "(%s.get(0) else %s.len())" x x);
    step =
      (fun r x ->
        if Pick.chance r 0.5 then spf "%s.concat([%d])" x (small r)
        else spf "%s.map(|w| w ^ %d)" x (small r));
    poke =
      (fun r place v ->
        if Pick.chance r 0.5 then line (spf "%s.push(%s)" place v)
        else
          let i = Pick.below r 2 in
          line (spf "if %d < %s.len() { %s[%d] = %s }" i place place i v));
  }

let record =
  {
    ty = "Rec";
    tag = "rec";
    make = (fun e -> spf "Rec { n: %s, name: \"r{%s}\", xs: [%s, 1] }" e e e);
    read = spf "%s.n";
    step = (fun r x -> spf "Rec { ..%s, n: %s.n +%% %d }" x x (small r));
    poke =
      (fun r place v ->
        match Pick.below r 4 with
        | 0 -> assign (place ^ ".n") v
        | 1 -> line (spf "%s.xs.push(%s)" place v)
        | 2 -> assign (place ^ ".name") (spf "\"{%s.name}+\"" place)
        | _ -> line (spf "if 0 < %s.xs.len() { %s.xs[0] = %s }" place place v));
  }

let variant =
  {
    ty = "Hue";
    tag = "hue";
    make = (fun e -> spf "(if (%s) %% 4 == 0 { Red } else { Rgb(%s, 3) })" e e);
    read = spf "(match %s { Red => 2, Rgb(w, _) => w })";
    step =
      (fun r x ->
        spf "(match %s { Red => Rgb(%d, 1), Rgb(w, b) => Rgb(w +%% 1, b ^ 1) })"
          x (small r));
    poke = (fun _ place v -> assign place (spf "Rgb(%s, 9)" v));
  }

let chain =
  {
    ty = "Chain";
    tag = "chain";
    make = (fun e -> spf "Link(%s, Link(1, End))" e);
    read = spf "(match %s { End => 2, Link(w, _) => w })";
    step = (fun r x -> spf "Link(%d, %s)" (small r) x);
    poke =
      (fun r place v ->
        if Pick.chance r 0.5 then assign place (spf "Link(%s, %s)" v place)
        else
          assign place
            (spf "(match %s { End => End, Link(_, rest) => rest })" place));
  }

(* A type whose one value is [value], which holds nothing: a list of them has
   a length and no more. *)
let holding_nothing ty tag value =
  {
    ty;
    tag;
    make = (fun _ -> value);
    read = (fun x -> spf "(if (%s == %s) { 4 } else { 9 })" x value);
    step = (fun _ x -> x);
    poke = (fun _ place _ -> assign place value);
  }

let empties =
  [
    (6, holding_nothing "Mark" "mark" "Mark {}");
    (2, holding_nothing "()" "unit" "()");
    (1, holding_nothing "(Mark, ())" "blank" "(Mark {}, ())");
    (1, holding_nothing "(Mark, Mark)" "marks" "(Mark {}, Mark {})");
    (1, holding_nothing "Only<Mark>" "only_mark" "Only { it: Mark {} }");
    (1, holding_nothing "Only<()>" "only_unit" "Only { it: () }");
  ]

let empty r = Pick.weighted r empties

(* A type that holds one integer beside what holds nothing: [make] gives an
   element made from the integer, which [place] holds at [field]. *)
let beside ty tag make field =
  let at place = spf "%s.%s" place field in
  {
    ty;
    tag;
    make;
    read = at;
    step = (fun r x -> make (int_step r (at x)));
    poke =
      (fun r place v ->
        if Pick.chance r 0.5 then assign place (make v)
        else line (spf "%s = %s" (at place) v));
  }

let besides =
  [
    (2, beside "Beside" "beside" (spf "Beside { gone: Mark {}, n: %s }") "n");
    (1, beside "(Mark, i64)" "marked" (spf "(Mark {}, %s)") "1");
    (1, beside "Only<i64>" "only_i64" (spf "Only { it: %s }") "it");
  ]

let decls =
  [
    line "type Mark = {}";
    line "type Beside = { gone: Mark, n: i64 }";
    line "type Only<T> = { it: T }";
    line "type Chain = | End | Link(i64, Chain)";
    line "type Hue = | Red | Rgb(i64, u8)";
    line "type Rec = { n: i64, name: str, xs: List<i64> }";
    line "type Held<T> = { items: List<T>, n: i64 }";
  ]

let numbers =
  [
    (10, i64);
    (2, narrow "i32");
    (2, narrow "u8");
    (1, narrow "i16");
    (1, narrow "u64");
    (2, f64);
    (2, bool);
  ]

let number r =
  if Pick.chance r 0.1 then empty r else Pick.weighted r (numbers @ besides)

let pick r =
  Pick.weighted r
    (numbers @ empties @ besides
    @ [
        (4, str);
        (2, pair);
        (2, packed);
        (2, option);
        (2, list);
        (3, record);
        (1, variant);
        (2, chain);
      ])
