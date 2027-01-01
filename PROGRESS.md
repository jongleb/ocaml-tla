# ocaml-tla progress

- **Status**: M0 to M5 implemented. All gates pass locally on macOS arm64 and in CI (Linux on 5.3, 5.4 and 5.5; macOS on 5.5 in manual runs: `gh workflow run ci`).
- **Versions**: OCaml 5.3.0 (Dune 3.21.1), 5.4.0 (Dune 3.24.1) and 5.5.1 (Dune 3.24.2), OpenJDK 26.0.1, macOS arm64.
- **TLC**: v1.8.0 from GitHub, `2026.12.31.144741 (rev: 7695719)`, SHA-256 `31fe0a81bb10c68f42b1a3fbfb9b3134122e866bfe6191869291b4d41a55191c`. Upstream rebuilds these assets in place.
- **Commands**: `dune runtest` (281 offline tests on 5.3, 285 on 5.4 and 5.5), `dune build @runtest-tlc` (199 live tests), `scripts/check-examples.sh` (7 exact exit codes).
- **Counts**: counter fails at depth 3, fixed counter has 4 states, buggy bank fails at depth 3 both ways, fixed bank has 22 states both ways, wallet has 11.
- **T-IDs**: T01 to T14 covered. Offline: T03, T05, T06, T08, T10, T12, T13. Live: T01, T02, T04, T07, T09, T11, T14 (T14 also offline).

## Deviations from PLAN.md

- TLC setup is `scripts/setup-tlc.sh`, not a CLI command.
- `inspect` exits 0 with error diagnostics when it can still show a model.
- An invariant annotated in an included module is checked even when that module's interface hides it.
- Startup code that cannot be evaluated by the model is refused, even when it is probably harmless.
- `child.ml` kills the direct child only; TLC starts no processes of its own.
- OCaml 5.3 to 5.5 are supported, not 5.3 alone; `lib/frontend/compat.mli` hides the differences.
- `option` and variants with data were deferred by the plan and are now supported. A type with only constant constructors is still encoded as strings; the others as `<<tag, data...>>`, so TLC can compare any two values of a type.
- List functions become one fold in the model; local functions and callbacks are expanded where they are called.
- An action may return the state in a tuple, an option or a result. A small wrapper in the model takes it out, so the emitter and the replay still see `t -> t`.
- A function that takes a function is expanded where it is called; this covers `let*`, whether it is `Result.bind` or written by hand. Polymorphic variants have one encoding whatever their row, so a value can pass between types without conversion.
- `[@tla.either]` adds a boolean parameter to the function around it and to all its callers, up to the action. TLC then tries it like any other argument. In a list function there is one parameter per item, up to a limit, and a longer list is a fault of its own kind.
- `[@tla.step]` predicates over two states are checked as TLC action properties `[][P]_s`. The subscript leaves out calls that keep the state, and failed ones, because a fault keeps the last state.
- `[@tla.eventually]` is `<>P` and `[@tla.leads_to]` is `P ~> Q`; only then the specification has a `Spec` with `WF` and `SF` for the fair actions. Fairness covers an action with any of its arguments. TLC may blame several properties for one run, so the replay picks one that the run breaks; it also checks that the run is fair.
- `Map.Make` and `Set.Make` over `int` and `string` are lists sorted by key in the model, so equal contents are one state. TLC cannot order strings, so the specification carries a rank for every string of the model. `String.trim` and the functions for upper and lower case are tables over the same strings, closed under those that the model uses.
- A product is checked against the range before it is computed, because TLC stops at 32 bits. `/` and `mod` are built from the sizes of their operands, because `\div` rounds down and `%` needs a positive divisor. `Division_by_zero` is raised like any other exception.
- Recursive functions become `RECURSIVE` operators that count the depth of their calls, and too deep a call is a fault of its own kind. Local ones also take the values they capture.
- The definition of a variant or a record is lazy, so a type can lead back to itself; types are compared by the key of their declaration. `Model.map.json` describes a recursive type once and then refers to it by name.
- An exception is a third kind of result, `<<"raise", site, value>>`, next to `ok` and `fault`; only this kind can be caught. `assert` raises `Assert_failure`. `match ... with exception` becomes a match over a `try` that returns a result.
- `[@@@tla.trust_startup]` turns refusals about the startup code of other units into assumptions of the report, because PPX runtimes and libraries such as Base are never shown to be harmless.
- Strings are encoded with `%xx` escapes, so any bytes survive the trip through TLC.

## Next

- Deferred scope is in PLAN.md section 9.
