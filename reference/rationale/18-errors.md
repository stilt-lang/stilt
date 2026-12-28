# Rationale: Programs with errors

A program under work has mistakes most of the time, and its diagnostics are what a person or an agent reads to fix them. Two goals shape this chapter. One mistake gives one diagnostic, so the list of diagnostics is the list of things to fix. Every implementation gives the same list, so conformance tests can compare it exactly.

## Root causes

An implementation reports only the diagnostics that no other diagnostic caused ([errors.root-causes](../18-errors.md#errors.root-causes)). Most compilers, rustc, GCC and Clang among them, suppress cascades each in their own way. Leaving that to each implementation is rejected: exact matching is fair only if every implementation suppresses the same diagnostics. So the rules that decide which ones are reported are part of the language.

One mistake doesn't always give one diagnostic. A name or a type that a program writes is trusted, because nothing in the program says that it is the wrong one: `fn sun()` may be the mistake, or the calls of `sum` may be. A rule that guessed would hide real mistakes. In the other direction, a body with an error has no implicit effects ([facts.bodies-with-errors](../15-facts.md#facts.bodies-with-errors)), so an E0204 in its callers waits until it is corrected. Reporting what the broken body might do is rejected: it would be a guess too.

## Syntax errors

Which errors are syntax errors is fixed ([errors.syntax-errors](../18-errors.md#errors.syntax-errors)), because a syntax error hides everything else in its part. A primitive type name used as a name is left to name resolution, so the declaration around it still parses and is checked.

## Reading a file in parts

A compiler can stop at the first syntax error of a file and check nothing else, as Python does. That is rejected: one typo would hide every other mistake of the program, and a person or an agent fixing several mistakes would see them one at a time. So a file with a syntax error is read a part at a time, a part for each declaration ([errors.parts](../18-errors.md#errors.parts)). Each part reports its first syntax error ([errors.part-reports](../18-errors.md#errors.part-reports)), and the rest of the program is checked as usual.

Resuming only where the brackets balance is rejected: a `}` left out keeps every bracket after it open, so the rest of the file would be one part. People and `stilt fmt` begin declarations at a line that starts with a declaration's word in its first column, and inside a body nothing starts there. So reading resumes at such a line ([errors.resuming](../18-errors.md#errors.resuming)), even inside a bracket that the broken part leaves open, and a `}` left out costs one diagnostic. The members of a trait or an impl are indented, so in a block that breaks the same holds of the column where its members start ([errors.broken-blocks](../18-errors.md#errors.broken-blocks)). A doc example that doesn't parse is reported, but breaks nothing ([errors.breaks](../18-errors.md#errors.breaks)), because its function is still whole.

In a part with a syntax error, nothing else is reported ([errors.part-reports](../18-errors.md#errors.part-reports)). The type errors of a declaration that doesn't parse are mostly the syntax error seen again.

## What a part that breaks declares

A part that breaks still declares what it begins ([errors.broken-parts](../18-errors.md#errors.broken-parts)), so the rest of the program can use it without a diagnostic for each use. A function whose body breaks keeps the signature written before it, and its callers are checked against that signature. Only a whole signature counts, so a function never gets a type that its author didn't write. A trait or an impl that breaks inside its block keeps the members that parse ([errors.broken-blocks](../18-errors.md#errors.broken-blocks)), so one broken method doesn't make every call of the others an error.

A function written `extern` that breaks is declared as a function with an error, never as a foreign one. The part that declares it may well have had a body, and requiring `unsafe` at its calls would turn one mistake into many.

## The error type

A name or an expression with an error gets the error type ([errors.error-type](../18-errors.md#errors.error-type)), which fits everywhere and causes nothing. Compilers such as rustc use an error type internally to stop cascades. Stilt makes it part of the language, so every implementation stops the same cascades. A `try` around it, a `catch` of it and a match on it are all accepted ([errors.error-type-raises](../18-errors.md#errors.error-type-raises)). A binding that can't be named as written gets it too ([errors.primitive-type-bindings](../18-errors.md#errors.primitive-type-bindings)), so its declaration is the only diagnostic.

## Rows that lack a raise

A function that raises and whose row doesn't say so is one of the most common mistakes, and one that its callers suffer most from. They mark its calls with `try`, catch its error by its variants and compare its `Result`. Against the row as it is written, each of these is an error or a warning. One missing `raise` in a program of two files gave 16 diagnostics, the cause last. The E0502 in the function's body already says what is missing, so the callers report nothing that comes from it ([errors.rows-that-lack-a-raise](../18-errors.md#errors.rows-that-lack-a-raise)).

The callers are checked again as if the row raised the error type, rather than having some of their diagnostics left out. Leaving out a W0500, and an E0312 for the error's type, was considered. It misses the patterns of a `catch`, the fields of its error, and each other form that the consequence takes. It also hides what the consequence hid: an E0312 is reported only when a body has no other error. The error type already stops cascades, so one rule covers every form.

Nothing real is lost. Once the row names its `raise`, each caller is checked against it as usual. If the author removes the `raise` from the body instead, the row lacks nothing, and a `try` that marks nothing is a W0500 again.

Three alternatives are rejected:

- **Inferring the row from the body.** The callers would be checked against what the function really raises. But then the check of one body depends on another's, an edit of a body checks its callers again, and two functions that call each other need a fixed point over types.
- **Reading the raise's type from the E0502.** The callers would be checked against `raise<Problem>` instead of the error type, and more of their mistakes would show. But a body can raise two types, and which one its author meant isn't known.
- **The same rule for a wrong type in a signature.** When a result type doesn't fit the body, the signature may be right and the body wrong, so each caller that disagrees with the signature is a fact worth reporting. A body that raises against a row without `raise` leaves no such doubt about its callers: whatever is wrong, it isn't they.

An impl of a trait from another package can't change the trait's row, so there the body is the mistake, and callers are checked as usual.

## Unknown names

A body reports each unknown name once ([errors.unknown-names](../18-errors.md#errors.unknown-names)). Reporting every place where it is used is rejected: a misspelled name used three times is one mistake, and three diagnostics for it hide which other mistakes there are. Outside bodies every place is reported. Each signature or declaration is read on its own, and a name in one is a mistake of that declaration.

## Bodies and phases

A body is checked in phases ([errors.phases](../18-errors.md#errors.phases)), and a phase runs only when the earlier ones found nothing in that body. Analyses such as exhaustiveness and exclusivity rely on types, so after a type error their results would mostly be consequences of it. Warnings about code that doesn't check yet are noise. The analyses of phase 2 don't depend on one another, so they all run and all their errors are reported.

The registry gives each code its phase ([errors.registry-phases](../18-errors.md#errors.registry-phases)). Placing codes by the prose of this chapter alone is rejected. The prose names areas, not codes, so a new code would have to be placed by reading it, while a phase in the registry is checked mechanically.

Errors that the form of the code decides are in phase 1 ([errors.phase-by-form](../18-errors.md#errors.phase-by-form)), because they are known before any type is. Assigning to what can't be modified belongs with modes and exclusivity. An undecided type is reported last ([errors.undecided-types-last](../18-errors.md#errors.undecided-types-last)), because another error in the body, such as a name that doesn't resolve, often leaves a type undecided.

A warning about a comment is about the comment alone, so it is reported whatever the code around it does ([errors.warnings-with-errors](../18-errors.md#errors.warnings-with-errors)).

## Where diagnostics are reported

An error that involves several places is reported at the last of them ([errors.several-places](../18-errors.md#errors.several-places)), in an order that depends on the paths and positions alone. So every implementation picks the same place. The last is chosen so that the earlier declaration is the one that the rest of the program sees, as a reader who meets the first declaration first expects.

## The order of diagnostics

One mistake that needs one fix can still have several honest reports. When a parameter's type is wrong, the body and each caller disagree with it, and no rule can say which of them is at fault. Then the order does the work: whoever reads from the top meets the declaration before its users ([errors.order](../18-errors.md#errors.order)). A reader that sees only the first few diagnostics, such as an agent with a limited output, still sees the cause.

Order by file and position puts the cause first by luck. `main.lt` comes before `numbers.lt`, and a test often comes before what it tests. One mistake at a time was planted in the signatures of the example programs and of the study's tasks. Where that gave several diagnostics, with the mistake's own among them, it came first in 24% of the programs by file and position, and in 91% by this rule.

Names are compared as words of the text, not as what they resolve to. Resolution would be exact, but a name that fails to resolve is often the mistake, and a method's name resolves only once its receiver has a type. A word that only happens to be the same moves a diagnostic and changes nothing else.

## Running a program with errors

A program with errors still runs, and only the code with errors panics ([errors.running](../18-errors.md#errors.running)). So a person or an agent fixing one function sees the rest of the program run. The rationale of [Programs, modules and packages](04-programs.md#programs-with-errors) explains that choice.
