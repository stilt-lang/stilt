# Studies of how agents write Stilt

The harness, the tasks and the analysis of three studies that
[`docs/design/goals.md`](../../docs/design/goals.md) relies on.

| Study | What agents do | Goals |
| --- | --- | --- |
| `agent` | Solve small tasks in Stilt, Python, Rust and TypeScript, and in Stilt with a feature turned off | `tokens-per-task`, `agent-success-rate`, `guide-fits-context` |
| `error-tax` | Repair the same mistakes in Stilt and in Rust | `quick-fixes` |
| `macro` | Solve tasks in Stilt with compile-time code, and without it | `agents-use-compile-time-code` |

No study has been run with a real model yet: a run costs money.

## Commands

Every command is `uv run tools/study/study.py COMMAND`:

```sh
uv run tools/study/study.py check                       # each task and each mistake is sound
uv run tools/study/study.py test                        # the unit tests of the harness and the analysis
uv run tools/study/study.py guide                       # the tokens of the agent guide
uv run tools/study/study.py estimate                    # the tokens and the price of a full run
uv run tools/study/study.py power                       # what a study of this size can show
uv run tools/study/study.py run agent --models fake     # a dry run, which costs nothing
uv run tools/study/study.py report target/study/agent/runs.jsonl
```

`check` and `run` need the toolchains of the four languages:

- `stilt`, from `target/release/` or `target/bin/`, or the one that `STILT` names
- `rustc`, the version that `rust-toolchain.toml` pins when `rustup` is there
- Node 22.6 or later, and TypeScript: run `npm ci --ignore-scripts` in `tools/study/typescript/`
- Python 3.12 or later, which `uv` gives

## Run a study with a model

A model is `claude:NAME@EFFORT` or `openai:NAME@EFFORT`. Its SDK reads the key from the environment,
as `ANTHROPIC_API_KEY` or `OPENAI_API_KEY`. The command refuses a paid model without `--budget`, the
most output tokens it may use:

```sh
uv run tools/study/study.py run agent --models claude:claude-opus-5-6@medium \
    --only run_length checkout --runs 1 --budget 50000
```

Results go to `target/study/STUDY/runs.jsonl`, a line for each run, with a transcript of each beside
it. A run that is there isn't made again, so the same command goes on after a stop. The budget counts
from zero in each command. Runs under way when it is reached still end, so a command can pass it by
one run for each job.

`--conditions` takes `full`, `no-grammar`, `no-context` and `no-properties`. Each of the last three
turns one feature off:

| Condition | What the agent loses |
| --- | --- |
| `no-grammar` | Decoding of `write_solution` kept to [the published grammar](../../reference/grammar/) |
| `no-context` | The context of holes, and the alternatives of diagnostics |
| `no-properties` | Properties: the guide leaves them out, and the verdict too |

Claude's API doesn't keep a tool's text to a grammar, so with Claude `full` and `no-grammar` are the
same condition. The ablation needs a model of the Responses API. Each record lists the features that
were on.

## What an agent gets

An agent reads the rules, the guide, the statement and the public tests. It has these tools:

- `write_solution` replaces the file, then compiles it and runs its tests.
- `edit_solution` changes a part. In Stilt it names the part by its address and hash, and elsewhere by
  a text that stands in the file once.
- `show`, in Stilt only, gives a part with its address, its facts and its holes.
- `run_python` runs a script apart from the solution. The study counts how often agents use it.

The run ends when every public test passes. The hidden tests then judge the solution in a folder of
its own. A run also ends after 40 turns, 60,000 output tokens or 20 minutes, or when the agent gives
up twice. The harness tells an agent when it hands in a solution that already failed, in every
language.

Generated code runs in a box ([`box.py`](harness/box.py)): `sandbox-exec` on macOS, and `bwrap` on
Linux. It writes and reads only its folder and the toolchains, has no network, starts no process, and
stops at its limits of time and memory. Where neither program is there, nothing runs.

## Add a task

A task is a folder of [`tasks/`](tasks/). [`planned.toml`](tasks/planned.toml) lists the 75 that are
still to write, by title and kind. To write one:

1. Create `task.toml`, with the statement and the signature. The types are `int`, `float`, `bool`,
   `str`, `list<T>`, `option<T>`, `map<K, V>`, tuples, and the records and variants of `[types]`.
   Leave `function` out for a program, which reads its arguments and standard input.
2. Write `cases.json`: one public case or more, and three hidden ones or more. Work each expected
   result out from the statement, never by running a solution. The harness writes the tests of each
   language from them.
3. Write `solution.lt`, `solution.py`, `solution.rs` and `solution.ts`, as a careful programmer of
   each language would. For a `repair` or an `extend` task, add the `start.*` that the agent begins with.
4. Remove the task from `planned.toml`, and run `study.py check --only NAME`.

`check` fails when a solution fails a test, and when the start passes the hidden ones. A solution that
fails in all four languages points at the expected result.

[`macro/`](macro/) holds the tasks of the macro study in the same format, with a solution by hand,
`solution.lt`, and one with compile-time code, `compile_time.lt`. The harness accepts a run only when
its solution is of the kind asked for.

[`error_tax/mistakes.toml`](error_tax/mistakes.toml) holds the mistakes. A planted one is a mistake of
the generator's mutation suite ([`mutants.ml`](../generator/mutants.ml)), and a test keeps the two in
step. A woven one changes a line of a solution, as a slip would.

## The guide

[`guide/stilt.md`](guide/stilt.md) is the agent guide, a draft written for these studies.
[`guide/examples.md`](guide/examples.md) holds its examples, and
[`guide/compile_time.md`](guide/compile_time.md) is a page that only the macro study gives, to agents
asked for compile-time code. The tests compile every snippet, and check what the lists say
([`guide_claims.lt`](tests/guide_claims.lt)).

## Analysis

`report` prints each measure with its 90% interval, whose ends are one-sided 95% bounds. A goal is
`met` when the bound lies on the right side of its limit, `not met` when the other bound lies on the
wrong side, and `undecided` otherwise.

- **Ratios of tokens** come from a linear model of the logarithm of the output tokens, with an effect
  for each language and a random effect for each task. The runs of a task in a language are averaged
  first, since they share what makes that task easier in that language.
- **Differences of success rates** are taken task by task, with a t bound. When the languages agree on
  every task, the bound is still what that many tasks can show: 3 points for 100 tasks.
- **Tokens of the solution** are the final file's alone, on `o200k_base` and `cl100k_base`, without
  reasoning or repairs.
- **Tokens spent for each solved run** count the failed runs too. Read them beside the ratio, which
  only sees solved runs. Their interval is a bootstrap over tasks.

These limits of the design matter when you read a result:

- `tokens-per-task` and `quick-fixes` ask for "no more than", without a margin. A language that is
  exactly equal gives `undecided` 90 times in 100, whatever the size of the study.
- An interval without width, such as attempts that are equal on every mistake, says that nothing
  varied. It doesn't say that nothing can.
- The macro study uses the margin of `agent-success-rate`, 5 points, since its goal states none. Six
  tasks can't show a margin that small, and 60 can.
- The tasks and their solutions are public, so a model trained after their publication may know them.
