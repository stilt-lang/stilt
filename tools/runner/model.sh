#!/usr/bin/env bash
# The Lean model's executable semantics as the conformance runner drives it (formal/Stilt/Run):
# `run` writes the program as the model's calculus writes it, with the reference interpreter's
# `model`, then runs it in `stilt-model`. A program the calculus can't write, and a run the
# model declines, end with status 77 after a line that says why, which `just formal` gives the
# runner as the status by which an implementation declines a program. No crash ends with 77: an
# exception in the export ends with Cmdliner's 125, which fails the test. Every other command goes
# to the reference interpreter. A panic's report names neither its message nor its place, so
# `just formal` compares it by its kind (the runner's `--locations absent`). model-underived.txt
# lists the tests whose program the model runs without deriving that it is accepted: another one
# fails its test, and so does a listed one that the model derives, which the list then drops.
set -uo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
reference="$root/_build/install/default/bin/stilt-ref"
if [ "${1:-}" != run ]; then
    exec "$reference" "$@"
fi
shift
program=$1
shift
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
"$reference" model "$program" "$@" > "$dir/program.json" || exit $?
# The model evaluates by rewriting values, far slower than either implementation: a run that
# needs more than 60 s of processor time is declined, not failed. `just formal` gives each test
# 90 s. The longest run, std/random.lt's, needs 7 s on a fast machine, and took more than 20 on a
# hosted runner shared with others.
(ulimit -t 60 && exec "$root/formal/.lake/build/bin/stilt-model" "$dir/program.json" "$dir/underived") \
    > "$dir/out" 2> "$dir/err"
status=$?
# A signal ended the run, unless its last line says that the program ended itself so, with the status
# 134: a handler's body raised after its `resume` (handlers.raise-after-resume).
if [ $status -gt 128 ] && ! tail -n 1 "$dir/err" | grep -qx 'fatal: an operation raised after it resumed'; then
    echo "stilt-model: declined: a run that needs more than the model's 60 s of processor time" >&2
    exit 77
fi
# A program with errors ends with status 2 after its diagnostics, which only the
# implementations write (program.programs-with-errors).
source=$program
[ -d "$source" ] && source="$source/main.lt"
if grep -q '"erroneous":true' "$dir/program.json" && grep -q '^//~ stderr:' "$source" 2> /dev/null; then
    echo "stilt-model: declined: the diagnostics of a program with errors, which the model doesn't write" >&2
    exit 77
fi
case $source in
    */main.lt) test="$(cd "$program" && pwd -P)" ;;
    *) test="$(pwd -P)/$program" ;;
esac
known=no
grep -qxF "${test#"$(cd "$root" && pwd -P)/"}" "$root/tools/runner/model-underived.txt" && known=yes
if [ -s "$dir/underived" ] && [ $known = no ]; then
    echo "stilt-model: the program isn't derived, and model-underived.txt doesn't list it: $(cat "$dir/underived")" >&2
    exit 70
fi
if [ ! -s "$dir/underived" ] && [ $known = yes ]; then
    echo "stilt-model: the program is derived, so model-underived.txt can drop it" >&2
    exit 70
fi
cat "$dir/out"
cat "$dir/err" >&2
exit $status
