#!/usr/bin/env bash
# Worker 2: the cargo fuzz targets in turn, an hour each, their corpora kept across builds.
# The conformance suite and the examples seed parse, format and check (tools/fuzz/README.md).
set -uo pipefail
. "$(dirname "$0")/env.sh"
cd "$SRC"
# Whether the input $2 of the target $1 is slow again when it runs alone: 10 s, libFuzzer's limit
# for a slow unit, or no time at all, when it is stopped first. An input is timed by the clock,
# so a machine that stalls makes any input slow, once.
slow_again() {
    local took
    took=$(CARGO_TARGET_DIR=target/fuzz timeout 300 cargo +nightly fuzz run --fuzz-dir tools/fuzz \
        "${flags[@]}" "$1" "$2" -- -rss_limit_mb=1500 -timeout=60 \
        -artifact_prefix="$FUZZ/work/again-" 2>&1 \
        | sed -nE 's/^Executed .* in ([0-9]+) ms$/\1/p' | tail -1)
    rm -f "$FUZZ/work/again-"*
    [ "${took:-10000}" -ge 10000 ]
}
while true; do
    for t in parse format check lsp pack; do
        mkdir -p "$CORPUS/$t" "$FUZZ/work/artifacts/$t"
        seeds=()
        case $t in parse | format | check) seeds=(conformance examples) ;; esac
        flags=(-O -s none); [ "$t" = lsp ] && flags+=(-a)
        CARGO_TARGET_DIR=target/fuzz timeout 4000 cargo +nightly fuzz run --fuzz-dir tools/fuzz \
            "${flags[@]}" "$t" "$CORPUS/$t" "${seeds[@]}" -- -max_total_time=3600 \
            -rss_limit_mb=1500 -timeout=20 -artifact_prefix="$FUZZ/work/artifacts/$t/" \
            > "$FUZZ/work/$t.log" 2>&1
        for a in "$FUZZ/work/artifacts/$t"/*; do
            [ -f "$a" ] || continue
            # A slow input or a timeout that is quick alone was the machine, and is set aside.
            case $(basename "$a") in
                slow-unit-* | timeout-*)
                    if ! slow_again "$t" "$a"; then
                        mkdir -p "$FUZZ/stalls"
                        mv "$a" "$FUZZ/stalls/$t-$(basename "$a")"
                        continue
                    fi
                    ;;
            esac
            f=$FINDINGS/$t-$(basename "$a")
            mkdir -p "$f"
            # libFuzzer names an artifact for what it found: a crash, a leak, a timeout, running
            # out of memory, or a slow unit, an input slower than -report_slow_units (10 s) that
            # the run goes on after, so the log's tail doesn't show it.
            case $(basename "$a") in
                slow-unit-*) artifact="slow input" ;;
                timeout-*) artifact=timeout ;;
                oom-*) artifact=out-of-memory ;;
                leak-*) artifact=leak ;;
                crash-*) artifact=crash ;;
                *) artifact=failure ;;
            esac
            mv "$a" "$f/input"
            { grep -E '^Slowest unit: ' "$FUZZ/work/$t.log" | tail -1; tail -60 "$FUZZ/work/$t.log"; } > "$f/report"
            printf 'kind=%s\ncommit=%s\nartifact=%q\n' "$t" "$(cat "$STATE/built")" "$artifact" > "$f/finding"
        done
        # libFuzzer's last line, such as "Done 467620 runs in 3601 second(s)".
        execs=$(grep -oE '^Done [0-9]+ runs' "$FUZZ/work/$t.log" | grep -oE '[0-9]+' | tail -1)
        echo "$(date -u +%FT%TZ) $t ${execs:-0}" >> "$STATE/progress"
    done
done
