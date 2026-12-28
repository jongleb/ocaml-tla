# ocaml-tla

Checks safety properties of pure OCaml modules. It reads the typed tree the
compiler already produced, turns the module's public functions into state
transitions, and has [TLC](https://github.com/tlaplus/tlaplus) visit every
reachable state. When a property fails you get a sequence of OCaml calls. You
never write TLA+.

A passing check means the listed properties hold in every state reachable
through the listed actions and input values. It says nothing about other inputs,
liveness, concurrency or code outside the model.

## Install

Needs OCaml 5.3, 5.4 or 5.5, Java 17 or later, and a POSIX system.

```sh
opam switch create . 5.5.1 --no-install   # or the switch of your project
opam install dune cmdliner yojson
dune build
./scripts/setup-tlc.sh      # downloads TLC 1.8.0 to ~/.cache/ocaml-tla
```

The script checks a pinned SHA-256. The TLA+ project rebuilds its v1.8.0 files in
place, so a new download can stop matching; the script then prints the new digest
and how to accept it. To use another jar, set `TLA2TOOLS_JAR` or pass `--tlc-jar`.

Compiled files can be read only by the compiler version that wrote them, so
install the tool into the switch of the project you check, as you would merlin:

```sh
opam pin add ocaml-tla git+https://github.com/jongleb/ocaml-tla.git#master
```

## A small example

`examples/counter.ml`:

```ocaml
type t = { count : int }

let init = { count = 0 }

let increment s =
  if s.count < 3 then { count = s.count + 1 } else s

let[@tla.invariant] small s = s.count < 3
```

```console
$ dune exec ocaml-tla -- check examples/counter.ml
VIOLATION  Counter.small  (examples/counter.ml:8:0)
0  init         { count = 0 }
1  increment    { count = 1 }
2  increment    { count = 2 }
3  increment    { count = 3 }
```

The exit code is 1.

## An existing module

`examples/bank.ml` knows nothing about this tool and hides its state behind
`bank.mli`. Put the property in a separate module:

```ocaml
module[@tla.model] Model = struct
  include Bank

  let[@tla.invariant] non_negative s = balance s >= 0
end
```

```console
$ dune exec ocaml-tla -- check examples/bank_tla.ml
VIOLATION  Bank_tla.Model.non_negative  (examples/bank_tla.ml:4:2)
0  init            { balance = 100; frozen = false }
1  withdraw Ten    { balance = 90; frozen = false }
2  withdraw Fifty  { balance = 40; frozen = false }
3  withdraw Fifty  { balance = -10; frozen = false }
```

Any ordinary predicate works too, without attributes:

```sh
dune exec ocaml-tla -- check examples/bank.ml --invariant Bank_policy.non_negative
```

## What becomes the model

| Part | Rule |
| --- | --- |
| Module | `--module A.B`, else the one marked `module[@tla.model]`, else the file |
| State | `type t`, or a type marked `type[@tla.state]` |
| Start | `init`, or a value marked `let[@tla.init]` |
| Actions | every exported `t -> ... -> t`; `let[@tla.action]` insists on it, `let[@tla.ignore]` opts out |
| Properties | `let[@tla.invariant]` predicates, `--invariant Unit.value`, and `assert` in reachable code |

`bool`, `unit`, constant variants, and tuples and records of them are tried with
all their values. Every `int` parameter needs a list:

```ocaml
let withdraw s amount = ...
[@@tla.domain ("amount", [10; 20; 50])]
```

or `--domain withdraw.amount=10,20,50`. An action may have at most 10,000
argument combinations.

Run `inspect` to see what was picked and what was left out, and why.

## Commands

```sh
ocaml-tla inspect FILE                  # show the model; needs no Java
ocaml-tla emit FILE --out-dir DIR       # write Model.tla, Model.cfg, Model.map.json
ocaml-tla check FILE [--json] [--timeout 60] [--keep-artifacts]
```

`FILE` is an `.ml` file in a Dune project, which is rebuilt first, or a `.cmt`
file with `-I DIR` for its dependencies. Building runs the project's own rules
and PPXs, so use it on projects you trust. The tool itself never runs your code.

| Exit | JSON `status` | Meaning |
| --- | --- | --- |
| 0 | `ok`, `inspected`, `emitted` | every reachable state was checked, or the command succeeded |
| 1 | `violation` | a property or assertion fails, and the trace was replayed |
| 2 | `invalid_model` | bad usage or input, unsupported code, a missing domain |
| 3 | `tool_error` | Java or TLC is missing, or its answer could not be confirmed |
| 4 | `inconclusive` | timeout, out of memory, or an integer left the range |

`inspect` returns 0 once it can show a model, and lists as diagnostics anything
that would stop `check`.

The JSON object always has `schema_version`, `status`, `model`, `assumptions`,
`diagnostics`, `stats`, `property` and `trace`. Lines count from 1 and columns
count bytes from 0, as in OCaml's own messages. In a trace, `matching_calls`
above 1 means other calls lead to the same state, so the one shown is only one
possible cause.

## As a Dune test

With `(lang dune 3.21)`, this fails `dune runtest` when a property breaks:

```dune
(library
 (name shop_tla)
 (libraries shop))

(rule
 (alias runtest)
 (deps %{cmt:shop_tla} %{cmt:../src/bank} %{cmt:../src/shop})
 (action
  (run ocaml-tla check %{cmt:shop_tla} -I ../src/.shop.objs/byte)))
```

## Supported OCaml

Supported: `unit`, `bool`, `int`, `option`, variants with or without data, tuples,
immutable records; `let`, `if`, exhaustive `match` with nested and or-patterns,
record updates, direct calls between modules; `+`, `-`, comparisons, `=`, `<>`,
`not`, `&&`, `||`, `assert`.

Anything else that an action, `init` or a property reaches is refused, with its
location and call chain. That includes mutation, recursion, exceptions, closures,
labeled arguments, strings, floats, lists, recursive and parameterized types other
than `option`, inline records, labeled tuples, `as` patterns, guards, functors and
multiplication. Such code is fine where the model does not reach it, as long as
loading the module does not run it.

Integers are checked against -1,000,000..1,000,000 at every step. Leaving that
range ends the check as inconclusive. Deadlock is not reported.

## Common errors

| Code | What to do |
| --- | --- |
| `missing_domain` | list the integers with `[@@tla.domain]` or `--domain` |
| `no_properties` | mark a predicate or pass `--invariant` |
| `ambiguous_action` | the function returns the state but does not take it first: add a wrapper, or mark it `[@tla.ignore]` |
| `export_not_checked` | for example `t -> t option`: add a wrapper that returns just `t` |
| `unsafe_initialization` | the module runs code at startup that cannot be shown harmless; move the pure part to its own module |
| `stale_artifact`, `inconsistent_artifacts` | recompile, or pass the `.ml` file |
| `dune_locked` | stop `dune build --watch` |

## Development

```sh
dune runtest              # offline: frontend, emitter, CLI, a stand-in for TLC
dune build @runtest-tlc   # live: needs TLC, fails without it
./scripts/check-examples.sh
```

Both suites compare the translation with the real compiled functions, explored by
a separate enumerator in `test/support/native.ml`. The 32 models in
`test/generated` come from fixed seeds. Only `lib/frontend` uses the compiler's
libraries. What differs between versions is behind `compat.mli`; to support
another one, add its implementation to `lib/frontend/compat` and a rule to
`lib/frontend/dune`.
