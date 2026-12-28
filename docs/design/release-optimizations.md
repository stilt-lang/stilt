# When a release build may optimize

Each optimization below is proved in the [Lean model](../../formal/README.md) under conditions, and is wrong without them. For each condition, this page gives the code of the compiler that tests it, and a test that fails when it is left out. A condition that no test catches is named as such, since it is a test to write.

The compiler's files are those of `compiler/stilt-mir/src/opt/`, unless a path says otherwise. A test named by a word or two is a program of `conformance/builds/`, which `just run` also builds as a release build, or a function in one. A test named by a sentence is a unit test of `opt/tests/`.

Each test was seen to fail with its condition taken out of the compiler. A program then prints another value, panics elsewhere, or reads memory that isn't its own. Some conditions cover one another, as the release of a variable's list and the assignment of the next do: these were taken out together.

## Two loops run as one

The first loop appends to a list, and the second reads the list from its start ([builds.fusion](../../reference/20-builds.md#builds.fusion)). `Stilt.Builds.Fusion` proves that running them as one changes nothing when they are `Legal`, and `Stilt.Builds.Around` when the code around them doesn't see what is lost.

| Condition | Compiler | Test |
| --- | --- | --- |
| Neither loop performs an effect, calls a function or writes through a pointer from elsewhere | `Stage::of`, in `fuse/stage.rs` | `unfused_effects`, `unfused_writes_through_pointers`, and `fuse/tests.rs` for a pointer to a value of several words |
| Neither loop holds an inner loop | `legal`, in `fuse.rs` | `unfused_inner_loop` for the second; `holds_a_loop`, in `tests/costs/fusion.lt`, for the first |
| The list is made new each time the two loops run | `made_each_time`, in `fuse.rs`, and `made_by_new`, in `fuse/chain.rs` | `unfused_list_kept_between_turns`, `unfused_list_of_the_caller` |
| The second loop alone reads the list, once for each element | `appended_to`, in `fuse/chain.rs` | `unfused_list_read_again`, `unfused_list_in_a_value` |
| The second loop goes on to the end of this list, and not of a shorter one | `measured`, in `fuse/chain.rs` | `unfused_shorter_list` |
| The second loop reads nothing that the first writes | `legal` | `second_reads` in `unfused_loops_with_a_variable` |
| The first loop, with the element that it appends, reads nothing that the second writes | `legal` | `first_reads` and `first_appends` in the same program |
| The two loops write no variable in common | `legal` | `both_write` in the same program |
| The code between the loops reads nothing that the first writes | `legal` | `reads` in `unfused_code_between` |
| The code between writes nothing that the first reads or writes | `legal` | the two other functions of `unfused_code_between` |
| The code between can't panic | `legal` | `unfused_panic_between` |
| One of the loops at most can panic | `in_either_order`, in `fuse.rs` | `unfused_both_panic` |
| A constant whose computation can panic counts as code that can | `Stage::rvalue`, in `fuse/stage.rs` | `unfused_constant_panics` |
| A second loop that may stop early follows a first that can't panic | `in_either_order` | `unfused_early_stop_before_panic` |
| Then nothing later reads what the first loop computed, the next turn of a loop around them included | `in_either_order` | `unfused_early_stop_read_later`, `unfused_early_stop_in_a_loop` |
| A second loop that can panic, or stop early, follows a first that ends | `chain::ends`, in `fuse/chain.rs` | `spinning`, in `tests/costs/fusion.lt`: no output can show a program that never ends |
| A second loop without one of its checks follows a first that ends and can't panic | `in_either_order`, from the marks that `Stage` reads | `unfused_first_step_proves`, `unfused_first_step_proves_a_divisor` |
| So does code between the loops without one of its checks | `in_either_order` | `unfused_first_step_proves_between`, `unfused_first_step_proves_a_write` |

## One test before a loop

A write to a list tests whether something else holds the list, and copies it then. Where the list is known to be held once, the test goes, or moves in front of the loop that writes ([builds.same-meaning](../../reference/20-builds.md#builds.same-meaning)). `Stilt.Builds.Facts` says which statements keep that fact, and `Stilt.Builds.Once` proves that a program with fewer tests means the same.

| Condition | Compiler | Test |
| --- | --- | --- |
| A copy of the list gives it a second holder | `Cx::stmt`, in `unique.rs` | `copied`, `in_a_value` and `in_a_field` in `list_held_again_between_writes` |
| So does a list or a value that it goes into, and a runtime function that keeps it | `Cx::rvalue` and `Cx::effect` | `in_a_list` in the same program; `a_write_after_the_list_goes_to_a_runtime_function_checks_its_count` |
| So does a call that is given the list | `Cx::term` | `in_a_result`; `a_loop_that_gives_the_list_to_a_call_writes_it_with_its_check` |
| A variable that is given another list holds one that something else may hold | `Cx::forget_slot` | `assigned` |
| So does one that is written through a pointer | `Cx::written` | `stored` |
| So does one that a call is given to write | `Cx::passed` | `by_a_call` |
| Where two ways join, only what both know holds | `solve` | `given_back` in `list_held_again_in_a_loop` |
| A test before a loop is of a variable that holds a list there | `set_before` | `a_list_variable_not_yet_assigned_isnt_made_unique_before_the_loop` |
| Nothing in the loop makes the variable forget that its list is held once | `forgotten_in` | `a_loop_that_gives_the_list_to_a_call_inout_writes_it_with_its_check` |
| A list that `List.new` made is held once while nothing else refers to it | `fresh`, in `unique/fresh.rs` | `a_new_list_that_something_else_references_is_appended_to_with_its_check` |

## A copy in the memory of the last list

A loop that assigns a variable a list which something else holds, then writes it, copies that list in each turn. A release build copies it into the memory of the list that the assignment replaced, the function's spare, rather than free that list and ask for new memory. `Stilt.Builds.Spare` follows the three functions of `spares.h`, and proves that each keeps the counts right and changes no other list that the program holds. It takes three things from the compiler: that the lists' elements hold no reference, that a copy is made only where a write found the list held by something else, and that the function releases its spare before anything that may ask for memory.

| Condition | Compiler | Test |
| --- | --- | --- |
| The list is kept only when nothing else holds it | `lt_keep_list`, in `spares.h` | `lists_copied_in_quiet_turns`, `lists_in_values_written_in_loops` |
| A copy takes the kept list only when there is one | `lt_copy_list`, in `spares.h` | `lists_copied_in_quiet_turns`, `lists_copied_each_turn` |
| The kept list has room for the copy | `lt_copy_list` | `lists_copied_in_quiet_turns`, `lists_copied_each_turn` |
| The copy has its source's length, and all its elements | `lt_copy_list` | `lists_copied_in_quiet_turns` |
| The source loses one reference | `lt_copy_list` | `lists_copied_in_quiet_turns` |
| A kept list serves one copy | `lt_copy_list` | `lists_copied_in_quiet_turns` |
| Keeping a second list releases the first | `lt_keep_list` | `lists_copied_in_quiet_turns` |
| A list that threads share is the runtime's to count | `lt_copy_list` | `lists_copied_on_threads` |
| The function releases the list that it still keeps, once | `lt_free_spare`, and `releases` in `spares.rs` | `lists_copied_in_quiet_turns` |

`spares.h` and `spares.rs` are in `compiler/stilt-codegen-c/src/`. No test fails without two more conditions: that a constant source keeps its count of 0 (`lt_copy_list`), and that a variable which holds no list keeps none (`lt_keep_list`).

## Values freed by their layouts

A release build frees a value of a recursive type in a function written for the layouts of the objects that the program makes. `Stilt.Builds.Threaded` proves that the loop, which links the objects that wait by their first words, leaves the heap that a release leaves. `Stilt.Builds.Freed` proves it again with the conditions below, whichever objects go to the runtime. It takes from the compiler that a layout names each field that may hold an object.

| Condition | Compiler | Test |
| --- | --- | --- |
| A part is freed only when its last reference goes | `lt_is_last_data`, in `releases.h` | `released_deep_left`, `released_deep_right`, `released_by_tasks`, `released_large` |
| A constant is never freed | `lt_is_last_data` | `released_parts`, `released_shared` |
| A list or a string goes to the runtime | `lt_is_own_data`, in `releases.h` | `released_parts`, `lists_copied_to_tasks`, `released_large` |
| So does everything on a thread that doesn't own the pool | `lt_release`, in `releases.rs` | `released_on_threads` |
| So does an object too large for its layout word | `lt_release_by_layout`, in `releases.h` | `released_large` |
| So is an object in a field that threads share | `lt_let_go`, in `releases.h` | `released_on_threads` |
| Each field that may hold an object is released | `define`, in `releases.rs` | `released_deep_left`, `released_parts`, `released_large` |
| A field that holds no object is passed over | `lt_let_go`, in `releases.h` | `released_deep_left`, `released_deep_right`, `released_parts` |

`releases.h` and `releases.rs` are in `compiler/stilt-codegen-c/src/`. No test fails without one more condition: that an object with a tag of the runtime's own goes to the runtime (`LT_RUNTIME_TAGS`).

## Checks left out

A release build leaves out a check that can't fail ([builds.dropped-checks](../../reference/20-builds.md#builds.dropped-checks)). `dropped_checks`, in `Stilt.Builds.Dropped`, has one condition: no run fails the check. The C of a check left out tells clang that it can't fail, so a wrong proof has no meaning at all, and not only a wrong value.

| Condition | Compiler | Test |
| --- | --- | --- |
| The index is at least 0 | `Facts::in_bounds`, in `facts.rs` | `kept_check_negative_index` |
| The index is below the length, and not equal to it | `Facts::in_bounds` | `kept_check_index_at_length` |
| A sum that wraps says nothing of its operands | `Cx::computed`, in `ranges.rs` | `kept_check_index_wraps` |
| A list variable that is given another list has another length | `Cx::redefine`, in `ranges.rs` | `kept_check_list_assigned` |
| So has one that is written through a pointer | `written`, in `ranges.rs` | `kept_check_list_replaced` |
| So has one that a call is given to write | `passed`, in `ranges.rs` | `kept_check_list_passed` |
| Where two ways join, only what both prove holds | `solve`, in `ranges.rs` | `kept_check_negative_index` |
| A sum fits | `add_fits`, in `arith.rs` | `fused_counted_panics` |
| A difference fits | `sub_fits`, in `arith.rs` | `kept_check_difference` |
| A product fits | `mul_fits`, in `arith.rs` | `fused_first_step_panics` |
| A divisor is above 0 | `discharged`, in `opt.rs` | `kept_check_divisor_zero`, `kept_check_remainder_by_zero` |

## What the lowering guarantees

No program was found that breaks these conditions, because of how the compiler lowers what it is given. The compiler tests them all the same, so another kind of loop doesn't pass for one of these:

- The second loop is the `for` of a list. It counts from 0 by 1, and nothing else reads or writes its counter or its length (`counting` and `counter_alone`, in `fuse/chain.rs`). A `while` loop, or a `for` over a range that indexes the list, never fuses as the second loop.
- The first loop leaves by one way, which leads straight to the second (`setup`, in `fuse/chain.rs`), and the two share no block (`legal`).
- A loop that `chain::ends` accepts is the `for` of a range or of a list, whose counter and bound its body can't name.
- A word that the first loop appends, or that the second reads from the list, is copied into a variable of that loop's own. The conditions on what each loop reads and writes see that variable too.
- A list is copied before it goes into a value or is stored, and that copy already counts as a second holder. `unique.rs` forgets the list at those places too, and at a call's results, at what a call lends and at the closure that it calls. `fresh` also asks that a new list be given to one variable only.
- A branch that a proof decided carries no mark, as a check left out does. Fusion needs none: the comment in `in_either_order` gives the reason.
