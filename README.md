# ocaml-tla

Checks safety and temporal properties of pure OCaml modules. It reads the typed tree the
compiler already produced, turns the module's public functions into state
transitions, and has [TLC](https://github.com/tlaplus/tlaplus) visit every
reachable state. When a property fails you get a sequence of OCaml calls. You
never write TLA+.

A passing check means the listed properties hold in every state and step reachable
through the listed actions and input values, and temporal ones in every run that is fair
as declared. It says nothing about other inputs, concurrency or code outside the model.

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
| Actions | every exported `t -> ... -> t`, also when it returns the state in a tuple, an `option` or a `result`; `let[@tla.action]` insists on it, `let[@tla.ignore]` opts out |
| Properties | `let[@tla.invariant]` predicates, `let[@tla.step]` predicates, `let[@tla.eventually]` and `let[@tla.leads_to]` for [whole runs](#what-must-happen), the options `--invariant`, `--step`, `--eventually` and `--leads-to` with a `Unit.value`, and `assert` in reachable code |

An invariant looks at one state. A property of steps looks at the states before and
after a call, for rules that no single state can break:

```ocaml
let[@tla.step] stays_closed before after = before.phase = Open || after.phase = Closed
```

It is asked about every call that changes the state; a call that returns the same state,
or fails, is not a step.

### What must happen

Invariants and steps say what never goes wrong. Temporal properties say that something
does happen, in every run:

```ocaml
type t = Idle | Waiting | Done

let init = Idle
let ask s = if s = Idle then Waiting else s
let[@tla.fair] answer s = if s = Waiting then Done else s
let reset s = if s = Done then Idle else s

let[@tla.leads_to] answered s = (s = Waiting, s = Done)
```

- `let[@tla.eventually] p : t -> bool` holds in some state of every run.
- `let[@tla.leads_to] p : t -> bool * bool` is a cause and its effect: whenever the first
  is true, the second is true in that state or a later one. With `true` as the cause, the
  effect has to come again and again.

Nobody has to call anything, so a run may stop in any state. Without `[@tla.fair]`, the
example fails:

```console
VIOLATION  M.answered  (m.ml:8:0)
0  init         Idle
1  ask          Waiting
   then the state never changes again
```

Fairness says which calls do come. Only those that change the state count:

| Mark | Option | Meaning |
| --- | --- | --- |
| `let[@tla.fair]` | `--fair ACTION` | the action is called at some point, unless it stops being able to change the state |
| `let[@tla.strongly_fair]` | `--strongly-fair ACTION` | the same, even if in between it is not always able to |

A message that is sent again after each loss needs the second one to be received. Fairness is
about the action, not its arguments: a fair `set` with the domain `[0; 1]` may be called with
`0` forever, and the same goes for the answers of `[@tla.either]`. The report lists every fair
action as an assumption, so mark only what your program really guarantees.

An endless run is shown as its first calls and the way back, such as `then lose leads back to 0,
and so on forever`. It is not always the shortest one.

An action may return `t * reply`, `t option`, `(t, error) result` or a mix of them. The
model follows the state and drops the rest; `None` and `Error` leave the state as it
was.

Parameters are tried with all their values. One that is or contains an `int` or a
`string`, such as `int option`, needs a list of values to use:

```ocaml
let withdraw s amount = ...
[@@tla.domain ("amount", [10; 20; 50])]
```

or `--domain withdraw.amount=10,20,50`. Strings are quoted in both, and one list may
hold both kinds. A list or a recursive type cannot be a parameter of an action. An action may have at
most 10,000 argument combinations.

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
| 1 | `violation` | a property or assertion fails or an exception is not caught, and the trace was replayed |
| 2 | `invalid_model` | bad usage or input, unsupported code, a missing domain |
| 3 | `tool_error` | Java or TLC is missing, or its answer could not be confirmed |
| 4 | `inconclusive` | timeout, out of memory, or an integer left the range |

`inspect` returns 0 once it can show a model, and lists as diagnostics anything
that would stop `check`.

The JSON object always has `schema_version`, `status`, `model`, `assumptions`,
`diagnostics`, `stats`, `property`, `trace` and `loop`. Lines count from 1 and columns
count bytes from 0, as in OCaml's own messages. In a trace, `matching_calls`
above 1 means other calls lead to the same state, so the one shown is only one
possible cause. For a broken temporal property `loop` has the index the run goes back to
and the call that does it, or `null` if the last state stays.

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

Supported: `unit`, `bool`, `int`, `float`, `string`, `option`, `result`, `list`, tuples,
immutable records, variants with or without data, including inline records, recursive types
and instances of parameterized types, polymorphic variants; `let`, local functions,
functions that take functions, `let*` and other binding operators, `if`, exhaustive `match`
with nested patterns, `|`, `as` and `when`, recursive functions, record updates, direct
calls between modules, labeled arguments, partial application where a function is passed or
named with `let`; `+`, `-`, `*`, `/`, `mod`, `succ`, `pred`, `abs`, `min`, `max`,
comparisons, `=`, `<>`, `not`, `&&`, `||`, `assert`; exceptions with `raise`, `failwith`,
`invalid_arg`, `try` and `match ... with exception`; and these standard functions:

- `List`: `append`, `assoc`, `assoc_opt`, `concat`, `concat_map`, `cons`, `drop`,
  `drop_while`, `exists`, `filter`, `filter_map`, `filteri`, `find`, `find_index`,
  `find_map`, `find_opt`, `fold_left`, `fold_right`, `for_all`, `hd`, `init`, `is_empty`,
  `iter`, `length`, `map`, `mapi`, `mem`, `mem_assoc`, `nth`, `nth_opt`, `partition`,
  `remove_assoc`, `rev`, `rev_append`, `sort`, `sort_uniq`, `stable_sort`, `take`,
  `take_while`, `tl`
- `Option`: `bind`, `fold`, `get`, `is_none`, `is_some`, `iter`, `join`, `map`, `some`,
  `to_list`, `to_result`, `value`
- `Map.Make`: `add`, `bindings`, `cardinal`, `empty`, `exists`, `filter`, `filter_map`,
  `find`, `find_opt`, `fold`, `for_all`, `is_empty`, `map`, `mapi`, `max_binding`,
  `max_binding_opt`, `mem`, `min_binding`, `min_binding_opt`, `of_list`, `remove`,
  `singleton`, `to_list`, `union`, `update`
- `Set.Make`: `add`, `cardinal`, `diff`, `disjoint`, `elements`, `empty`, `equal`, `exists`,
  `filter`, `fold`, `for_all`, `inter`, `is_empty`, `map`, `max_elt`, `max_elt_opt`, `mem`,
  `min_elt`, `min_elt_opt`, `of_list`, `remove`, `singleton`, `subset`, `to_list`, `union`
- `Result`: `bind`, `error`, `fold`, `get_error`, `get_ok`, `is_error`, `is_ok`, `map`,
  `map_error`, `ok`, `to_option`, `value`

The keys of a map or set must be `int` or `string`, ordered by their usual `compare`.
Maps with the same bindings are one state, however they were built; `=` on them is
refused, because in OCaml it depends on that.

Floats can be computed, stored and passed on, but their value is not known to the
model, so code that compares or rounds them is refused. Mark the comparison, and the
model tries both answers:

```ocaml
let tick s ~now = if (now -. s.since > 30.) [@tla.either] then lose s else s
```

This works on any `bool` expression, which is then neither translated nor evaluated, and
the compiler ignores the mark. Every evaluation picks anew, so two readings of one clock
may disagree and a trace may show something that cannot happen; a trace names the answers
it depends on. To ask once, bind the result with `let`. The mark is refused in `init` and in
properties. The report lists every one.

In a function given to `List.filter`, `List.map` and the like, each item gets its own
answer, for lists of up to 4 items. A longer list ends the check as inconclusive;
`[@tla.either 6]` allows for 6 items, and 10 is the most. Every item doubles the cases,
so keep the lists of a model short. A list function inside another one cannot use it.

A type can be kept out of the model too, along with its implementation:

```ocaml
[@@@tla.opaque: Duration.t]
```

Functions of its unit that return the type are then assumed to neither fail nor have
effects; the report lists this. Name the type the way `inspect` prints it. This is also how
to use a type of a library that was installed without its `.cmt` files.

Every unit that a model uses must be shown to start without failing. Libraries and PPXs often
run code there that the model does not support. If you know it is harmless, say so in the
model's file, and the report lists each such unit:

```ocaml
[@@@tla.trust_startup]
```

The model's own file is still checked.

Strings are nearly opaque too: they can be written, matched, compared, trimmed and put in
upper or lower case, and nothing else. A list
that grows without a limit gives endless states, so the check ends as inconclusive when the
time runs out.

An exception that leaves an action or a property is a violation, like a failed `assert`; the
report says which one and where it was raised. Handlers catch what they catch in OCaml, but
never a limit of the model, such as an integer out of range. When two different exceptions
compete and OCaml leaves the order open, as in `f x + g x`, the check ends as inconclusive.
The state and the parameters of actions cannot hold an `exn`.

Anything else that an action, `init` or a property reaches is refused, with its location and
call chain. That includes mutation, functions as data, local exceptions, effects, recursive
functions that take functions, optional arguments, characters, recursive polymorphic
variants, types that contain themselves with other arguments, labeled tuples, bit
operations and other functors. Such code is fine where the model does not reach it, as long
as loading the module does not run it.

Recursion is followed for up to 1,000 calls inside each other. A deeper one, or one that
never ends, ends the check as inconclusive. `[@tla.either]` cannot be used in a recursive
function. To run TLC yourself on what `emit` wrote, give Java a bigger stack: `-Xss256m`.

Integers are checked against -1,000,000..1,000,000 at every step. Leaving that
range ends the check as inconclusive. Deadlock is not reported.

## Common errors

| Code | What to do |
| --- | --- |
| `missing_domain` | list the integers or strings with `[@@tla.domain]` or `--domain` |
| `no_properties` | mark a predicate, or pass `--invariant`, `--step`, `--eventually` or `--leads-to` |
| `ambiguous_action` | the function returns the state but does not take it first: add a wrapper, or mark it `[@tla.ignore]` |
| `export_not_checked` | for example `t -> t list` or `t -> t * t`: add a wrapper that returns just `t` |
| `unsafe_initialization` | the module runs code at startup that cannot be shown harmless; move the pure part to its own module, or trust it with `[@@@tla.trust_startup]` |
| `stale_artifact`, `inconsistent_artifacts` | recompile, or pass the `.ml` file |
| `dune_locked` | stop `dune build --watch` |

## Development

```sh
dune runtest              # offline: frontend, emitter, CLI, a stand-in for TLC
dune build @runtest-tlc   # live: needs TLC, fails without it
./scripts/check-examples.sh
```

Both suites compare the translation with the real compiled functions, explored by
a separate enumerator in `test/support/native.ml`; `test/support/liveness.ml`
decides temporal properties a second time. The 32 models in `test/generated` come from fixed seeds. Only `lib/frontend` uses the compiler's
libraries. What differs between versions is behind `compat.mli`; to support
another one, add its implementation to `lib/frontend/compat` and a rule to
`lib/frontend/dune`.

## License

MIT, see [LICENSE](LICENSE).
