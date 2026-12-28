(* Tests of the order in which diagnostics are listed (errors.order), which the
   suite never compares. The compiler's are the same, in
   compiler/stilt-cli/tests/diagnostic_order.rs. *)

let main text = Diagnostics.listed [ ("main.lt", text) ]

let%expect_test
    "a declaration comes before the code of another file that names it" =
  Diagnostics.listed
    [
      ( "main.lt",
        "use numbers\n\n\
         test \"doubles\" { assert numbers.double(2) == missing_a }\n\n\
         test \"alone\" { assert missing_b }\n" );
      ("numbers.lt", "pub fn double(n: i64) -> i64 { n * missing_c }\n");
    ];
  [%expect
    {|
    numbers.lt:1: E0211
    main.lt:3: E0211
    main.lt:5: E0211 |}]

let%expect_test "a chain of uses is listed from its end" =
  main
    "test \"first\" { assert first(1) == missing_a }\n\
     fn first(n: i64) -> i64 { second(n) + missing_b }\n\
     fn second(n: i64) -> i64 { n + missing_c }\n";
  [%expect {|
    main.lt:3: E0211
    main.lt:2: E0211
    main.lt:1: E0211 |}]

let%expect_test "of the declarations of a cycle, the first comes last" =
  main
    "fn even(n: i64) -> bool { odd(n - missing_a) }\n\
     fn odd(n: i64) -> bool { even(n - missing_b) }\n\
     fn alone() -> i64 { missing_c }\n";
  [%expect {|
    main.lt:2: E0211
    main.lt:1: E0211
    main.lt:3: E0211 |}]

let%expect_test "a member is a declaration, and its doc comments are apart" =
  main
    "type Box = { n: i64 }\n\n\
     impl Box {\n\
    \  fn twice(self) -> i64 { self.once() + missing_a }\n\n\
    \  /// ex: Box { n: 1 }.twice() == missing_b\n\
    \  fn once(self) -> i64 { self.n + missing_c }\n\
     }\n";
  [%expect {|
    main.lt:7: E0211
    main.lt:4: E0211
    main.lt:6: E0211 |}]
