import Stilt.Lexical.Comments
import Stilt.Lexical.Printing
import Stilt.Lexical.Source

/-!
# The chapter's examples

Each text that the chapter gives, read by the lexer. The kernel computes them.
-/

namespace Stilt.Lexical.Examples

/-- The error of a text, if it has one. -/
def fault (cs : Text) : Option (ErrorKind × Nat) := (lex cs).2.map fun f => (f.kind, f.offset)

/-- The tokens that the parser reads, as they are written. -/
def seen (cs : Text) : List Text :=
  match tokenize cs with
  | .tokens ts none => ts.map (·.tok.write)
  | _ => [text% "error"]

/-- The tokens that `cs` is written with, before the terminators. -/
def written (cs : Text) : List Text := (placed cs).map (·.tok.write)

/-- Characters outside tokens (lexical.whitespace). -/
example : ['~', '\\', '`', '×', '\x0c', '\u00a0', 'é'].map (fun c => fault ['a', c])
    = List.replicate 7 (some (.unexpectedCharacter, 1)) := by decide +kernel

/-- Names with no letter, and names whose first letter follows underscores (lexical.case). -/
example : fault (text% "__") = some (.noLetter, 0) ∧ fault (text% "a _1") = some (.noLetter, 2)
    ∧ tokens (lex (text% "_ _x __Ab self Self")).1 = [.wildcard, .lower (text% "_x"),
      .upper (text% "__Ab"), .keyword .self, .keyword .Self] := by decide +kernel

/-- Digits after a `.` are a decimal integer, and `0..n` holds no float
(lexical.digits-after-dot). -/
example : written (text% "t.0.1") = [text% "t", text% ".", text% "0", text% ".", text% "1"]
    ∧ written (text% "0..n") = [text% "0", text% "..", text% "n"]
    ∧ written (text% "0.1") = [text% "0.1"]
    ∧ fault (text% "t.01") = some (.malformedNumber, 2)
    ∧ fault (text% "t.1e3") = some (.malformedNumber, 3)
    ∧ fault (text% "t.0x1") = some (.malformedNumber, 3) := by decide +kernel

/-- Maximal munch: `?.` is two tokens, and `..=`, `+%=` and `>>=` one each (lexical.tokens). -/
example : written (text% "a?.b") = [text% "a", text% "?", text% ".", text% "b"]
    ∧ written (text% "..=+%=>>=>=") = [text% "..=", text% "+%=", text% ">>=", text% ">="] := by
  decide +kernel

/-- What a string literal stands for (lexical.escapes). -/
example : tokens (lex (text% "\"a\\n\\u{1F600}}\\{\"")).1
      = [.str ['a', '\n', Char.ofNat 0x1F600, '}', '{']]
    ∧ ([text% "\"\\}\"", text% "\"\\x41\"", text% "\"\\u0041\"", text% "\"\\u{}\"",
        text% "\"\\u{D800}\"", text% "\"\\u{110000}\"", text% "\"\\u{0000041}\"",
        text% "\"{{\""].map fault)
      = List.replicate 8 (some (.invalidEscape, 1)) := by decide +kernel

/-- An interpolation holds string literals, braces and further interpolations, and its format spec
starts at its first `:` outside them (lexical.interpolation, lexical.nested-interpolation). -/
example : tokens (lex (text% "\"a{f({x: \"b{y:>5}\"}):x}c\"")).1
      = [.strHead ['a'], .lower ['f'], .punct .lparen, .punct .lbrace, .lower ['x'], .punct .colon,
        .strHead ['b'], .lower ['y'], .format ⟨some (none, .right), some 5, none, none⟩, .strTail [],
        .punct .rbrace, .punct .rparen, .format ⟨none, none, none, some .hex⟩, .strTail ['c']]
    ∧ tokens (lex (text% "\"{\"a:b\"}\"")).1 = [.strHead [], .str (text% "a:b"), .strTail []] := by
  decide +kernel

/-- Malformed specs, at their `:`, and an empty one (lexical.format-specs). -/
example : ([text% "\"{x:.2f}\"", text% "\"{n:+5}\"", text% "\"{n:#x}\"", text% "\"{n:65536}\"",
      text% "\"{x:05}\""].map fault) = List.replicate 5 (some (.malformedSpec, 3))
    ∧ fault (text% "\"{42:}{x:0>5}{n:65535.0e}\"") = none := by decide +kernel

/-- A literal that its line leaves open is reported at its quote, and the outermost of those that
one line leaves open is the first (lexical.string-literals). -/
example : fault (text% "x \"a\n\"") = some (.unterminatedString, 2)
    ∧ fault (text% "x \"a{b\n}\"") = some (.unterminatedString, 2)
    ∧ fault (text% "x \"a{b + \"c\n}\"") = some (.unterminatedString, 2)
    ∧ fault (text% "x \"a{b:>5\"") = some (.unterminatedString, 2) := by decide +kernel

/-- A newline ends a statement after a name, and not after an operator, before a line that goes on,
or inside parentheses. It does again in a block inside them (lexical.terminator-insertion,
lexical.continuation-lines, lexical.inside-brackets). -/
example : seen (text% "a\n  // note\n\nb") = [text% "a", text% ";", text% "b"]
    ∧ seen (text% "a +\nb") = [text% "a", text% "+", text% "b"]
    ∧ seen (text% "a >\nb") = [text% "a", text% ">", text% ";", text% "b"]
    ∧ seen (text% "a >=\nb") = [text% "a", text% ">=", text% "b"]
    ∧ seen (text% "a\n.b") = [text% "a", text% ".", text% "b"]
    ∧ seen (text% "a\n..b") = [text% "a", text% ";", text% "..", text% "b"]
    ∧ seen (text% "f(a\nb)") = [text% "f", text% "(", text% "a", text% "b", text% ")"]
    ∧ seen (text% "f({a\nb\n})") = [text% "f", text% "(", text% "{", text% "a", text% ";",
      text% "b", text% "}", text% ")"] := by decide +kernel

/-- A line that begins with `without` goes on only before a limit on that line
(lexical.continuation-lines). -/
example : seen (text% "f()\nwithout alloc") = [text% "f", text% "(", text% ")", text% "without",
      text% "alloc"]
    ∧ seen (text% "f()\nwithout unsafe") = [text% "f", text% "(", text% ")", text% "without",
      text% "unsafe"]
    ∧ seen (text% "f()\nwithout core") = [text% "f", text% "(", text% ")", text% ";",
      text% "without", text% "core"]
    ∧ seen (text% "f()\nwithout\nalloc") = [text% "f", text% "(", text% ")", text% ";",
      text% "without", text% ";", text% "alloc"] := by decide +kernel

/-- A file nests 256 levels and no more. The levels are counted up to its first lexical error, so
those that a string left open holds don't count (lexical.nesting). -/
example : tokenize (List.replicate 257 '(') = .nesting 256
    ∧ tokenize (text% "f(\"{" ++ List.replicate 300 '(')
      = .tokens [⟨.lower ['f'], 0, 1, 1⟩, ⟨.punct .lparen, 1, 1, 1⟩]
        (some ⟨.unterminatedString, 2⟩) := by decide +kernel

/-- A line that begins with `@` gets no terminator (lexical.terminator-insertion). -/
example : seen (text% "@a\nb") = [text% "@", text% "a", text% "b"] := by decide +kernel

/-- Separators that separate nothing are ignored, and those between statements are one
(lexical.separators). -/
example : seen (text% ";a;\n;b;;") = [text% "a", text% ";", text% "b"]
    ∧ seen (text% "{;a;}\n") = [text% "{", text% "a", text% "}"] := by decide +kernel

/-- An inserted terminator is on the line of the token before it, just after it, and the end of
the file is just after its last token (lexical.terminator-positions). -/
example : (insert (placed (text% "ab\n\n c "))).map (fun t => (t.offset, t.line))
      = [(0, 1), (2, 1), (5, 3)]
    ∧ endOfFile (placed (text% "ab\n\n c \n")) = (6, 3) := by decide +kernel

/-- Comments that hold a single token (lexical.commented-out-code.single-token). -/
example : Exempt [.punct .minus, .punct .lparen, .int ['1'], .punct .rparen]
    ∧ Exempt [.punct .semi] ∧ Exempt [.punct .lparen, .punct .rparen]
    ∧ Exempt [.punct .minus, .punct .lparen, .punct .rparen] :=
  ⟨.parens 1 0 (.token _ (by simp)), .bare 0 (.token _ (by simp)), .empty 0, .empty 1⟩

end Stilt.Lexical.Examples
