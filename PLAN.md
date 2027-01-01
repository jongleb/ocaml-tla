# ocaml-tla — implementation brief for Codex and Claude Code

**Start implementing now.** This document is the task. No previous chat is needed. Work in the current repository. Build a usable OCaml CLI, tests, runnable examples and a short README. Continue through the release checklist while work is possible. A design document, scaffold or hard-coded translation of the sample does not satisfy the task.

## 1. What the developer should be able to do

Take a real, pure OCaml module, derive its state transitions from its typed public API, and check explicitly named safety properties over reachable states. Accept a whole compilation unit, a nested module, or a separate module that includes existing production code. Give a concrete sequence of OCaml calls when a property fails. The user should never have to write TLA+.

The reference experience is [TLA-ts](https://github.com/aidenybai/tla-ts). For OCaml, immutable state is passed explicitly. **Use the compiler's Typedtree from implementation `.cmt` files.** No custom OCaml parser, type inference engine, mandatory PPX, runtime registration, hand-written transition DSL or source rewriting. Preserve `let[@tla.invariant]`. Use the official TLC model checker for v0.1. A small independent enumerator belongs in tests.

### How to start or resume

1. Read the applicable repository instructions, this file, `PROGRESS.md` if present and the current diff. Inspect existing Dune packages and tests. Preserve unrelated work. In an empty directory create the project here. Do not nest another repository.
2. Check the actual tools. Run the commands below as appropriate. Use the project's existing compatible OCaml switch or an isolated local opam switch. Keep the user's global configuration unchanged.
3. Find the first unfinished milestone in section 8. Re-run its predecessor's acceptance test. Write a failing test, make it pass end to end, then handle rejection cases. Prefer a working small check over broad scaffolding.
4. Keep `PROGRESS.md` current using section 10. Continue to the next milestone without waiting for approval of routine choices. If a dependency is unavailable, finish independent code and tests, record exactly what remains unverified and retry when possible. Do not fabricate success.
5. Work locally. Do not publish packages, push branches, replace user files unrelated to this task or choose a project license on the owner's behalf.

```sh
git status --short                 # if this is a Git checkout
opam switch show
ocamlc -version
ocamlc -where
dune --version
java -version
printenv TLA2TOOLS_JAR
```

**First meaningful result** — compile the following as `examples/counter.ml`, inspect its real Typedtree, generate `Model.tla` and `Model.cfg`, run TLC, and show that the third increment violates `small`. Get this working before tackling cross-file resolution.

```ocaml
type t = { count : int }

let init = { count = 0 }

let increment s =
  if s.count < 3 then { count = s.count + 1 } else s

let[@tla.invariant] small s = s.count < 3
```

Expected normalized output, with the actual source location added by the tool.

```text
VIOLATION  Counter.small
0  init         { count = 0 }
1  increment    { count = 1 }
2  increment    { count = 2 }
3  increment    { count = 3 }
```

Change only the invariant to `s.count <= 3` in a separate fixture. Expect four distinct states and a completed check. Keep both fixtures. The increment is capped so the passing case terminates.

## 2. Whole-module acceptance scenario

Create these as actual compiled fixtures. Start with an unwrapped Dune library in `examples/` containing the example modules so that `Bank` and `Bank_policy` resolve by their public names. Keep fixed variants in separate test directories. The code under test has no TLA dependency. Make the first fixture deliberately buggy. The checker must find the bug without editing the fixture.

**examples/bank.mli**

```ocaml
type t
type amount = Ten | Twenty | Fifty

val init : t
val balance : t -> int
val is_frozen : t -> bool
val withdraw : t -> amount -> t
val freeze : t -> t
val unfreeze : t -> t
```

**examples/bank.ml**

```ocaml
type t = { balance : int; frozen : bool }
type amount = Ten | Twenty | Fifty

let init = { balance = 100; frozen = false }
let balance s = s.balance
let is_frozen s = s.frozen

let value = function
  | Ten -> 10
  | Twenty -> 20
  | Fifty -> 50

let withdraw s amount =
  let n = value amount in
  if s.frozen || s.balance <= 0 then s
  else { s with balance = s.balance - n }

let freeze s = { s with frozen = true }
let unfreeze s = { s with frozen = false }
```

**examples/bank_tla.ml**

```ocaml
module[@tla.model] Model = struct
  include Bank

  let[@tla.invariant] non_negative s =
    balance s >= 0
end
```

The root is `Bank_tla.Model`. Discover `withdraw`, `freeze` and `unfreeze` through `include Bank`. Resolve `value` as a private helper through Bank's implementation. The sidecar can use only the public API. The backend needs the private representation of `Bank.t` to model it. Never require the user to expose that representation in the interface.

One shortest witness is `init → withdraw Fifty → withdraw Ten → withdraw Fifty`, giving balances `100 → 50 → 40 → -10`. Accept any replayable shortest witness in the single-worker BFS test. A second fixture changes the guard to `s.frozen || s.balance < n`. Expect exactly **22** reachable bank states, the eleven multiples of ten from 0 through 100 times the two frozen flags. Do not count trace metadata as model state.

Also implement the single-file form. This exercises attribute payloads and selection of an unmarked nested module with `--module Wallet`.

```ocaml
module Wallet = struct
  type t = { balance : int }
  let init = { balance = 100 }

  let withdraw s amount =
    if s.balance < amount then s
    else { balance = s.balance - amount }
  [@@tla.domain ("amount", [10; 20; 50])]

  let[@tla.invariant] non_negative s = s.balance >= 0
end
```

The list in the attribute is literal syntax, never code to execute. This case has 11 reachable states. Removing the domain must fail with a diagnostic that names `Wallet.withdraw` and `amount`.

## 3. CLI contract

These are target commands to implement. Use `dune exec ocaml-tla -- …` before installation.

```sh
ocaml-tla inspect examples/bank.ml
ocaml-tla check examples/counter.ml
ocaml-tla check examples/bank_tla.ml
ocaml-tla check examples/wallet.ml --module Wallet
ocaml-tla check examples/bank.ml --invariant Bank_policy.non_negative
ocaml-tla emit examples/bank_tla.ml --out-dir _out/bank
ocaml-tla check examples/bank_tla.ml --json --timeout 30
ocaml-tla check path/to/bank_tla.cmt -I path/to/artifacts --module Model
```

- `inspect` prints the selected root, artifact paths, public state type, init, action names and input domains, invariants, excluded exports with reasons, relevant private dependencies and diagnostics. It works without Java and with zero invariants. Display the actual checked API so a missing action is obvious.
- `emit` writes deterministic `Model.tla`, `Model.cfg` and `Model.map.json`. Use a fresh or explicitly selected output directory. Refuse unrelated overwrites. No Java needed. Include stable mappings for all generated action, property and error identifiers, input values, fields and source spans.
- `check` uses the same emitter, runs TLC in a fresh directory, interprets its result and renders a trace. Support `--keep-artifacts`, `--tlc-jar PATH`, positive wall timeout in seconds (default 60), `--json`, repeatable `-I` and `--module`. Keep machine output on stdout, progress on stderr. Cmdliner usage errors should map to the documented CLI code.
- `--invariant Bank_policy.non_negative` is an additional, repeatable property root for a bare production module. Add `examples/bank_policy.ml` with `let non_negative s = Bank.balance s >= 0`. Resolve the compiled value and verify its type is exactly `Bank.t -> bool`. A separate policy can depend on Bank. Bank must never need to import its policy. Require the policy artifact to be uniquely discoverable in the build context or explicit include paths.
- `--domain withdraw.amount=10,20,50` is the CLI equivalent of the attribute for integer arguments. Accept one definition per parameter. Report conflicts and unused overrides. Print all assumptions, including the numeric safety range, in human and JSON results.
- The direct production command without a property should still support `inspect`. For `check` and `emit`, require a property or a reachable supported `assert`. With neither, say how to supply one. Never report a vacuous green result. Require at least one action.

| Exit | JSON status for check | Meaning |
| --- | --- | --- |
| 0 | `ok` | TLC completed the configured reachable-state check with no violation |
| 1 | `violation` | A named invariant or supported assertion failed with a validated witness |
| 2 | `invalid_model` | CLI, selection, build input, unsupported code, ambiguous types or missing domain |
| 3 | `tool_error` | Missing tool, broken generated spec, malformed trace, replay mismatch or backend failure |
| 4 | `inconclusive` | Timeout, exhausted resources or reachable unsupported numeric range |

Successful `inspect` and `emit` exit 0 with status `inspected` and `emitted` respectively. A completed check means safety within the printed model and domains. It does not establish general correctness, liveness or equivalence to every execution of a service.

JSON v1 should always carry `schema_version`, `status`, `model`, `assumptions`, `diagnostics`, `stats`, `property`, `trace` and `loop`. Use null where genuinely unavailable and empty arrays for no diagnostics or steps. Each step contains index, OCaml call, typed argument values, decoded state and source location. Index 0 is init. Use project-relative paths and document line/column conventions. Test the schema, including errors and nulls. Do not leak temp paths into golden tests.

## 4. Discovery rules and attributes

Apply rules in this order. Inspect the actual typed bindings and exported signatures rather than matching printed types.

1. Select the requested compilation unit. `--module A.B` selects a static submodule relative to it. Otherwise use the unique `module[@tla.model]` within that unit, falling back to the unit itself. Multiple marked roots require explicit selection. Imported markers do not select the caller's root.
2. Pick one `type t` and `init : t` by convention, or use `type[@tla.state] state = …` and `let[@tla.init] initial = …`. Check type identity after following supported aliases. Reject conflicting declarations.
3. Infer every public, monomorphic, positional function `t -> a1 -> … -> an -> t` as an action, including `t -> t`. State is the first argument. `let[@tla.action]` explicitly requests this check and must satisfy the signature. Each transition is one saturated pure call. State-preserving calls are legal self-loops. A helper called inside an action is part of the same transition.
4. `let[@tla.invariant] p s = …` designates a pure predicate `t -> bool`. Treat every explicitly annotated predicate in the selected implementation as a check even if hidden by its own interface. Use the public signature for automatic actions and visibility across unit boundaries. Never infer an invariant from a boolean return alone. `is_frozen` is an ordinary query.
5. `let[@tla.ignore]` suppresses automatic root discovery only. A reachable call to that binding must still be translated. Reject conflicting roles, unknown `tla.*` names, malformed payloads, duplicate metadata and annotations on unsupported declarations, with locations. Respect unrelated attributes. Support binding metadata in `.ml` first. Diagnose unsupported `tla.*` attributes encountered in interfaces instead of claiming to apply them.
6. Enumerate bool, unit, nullary closed variants and finite products of supported argument types. For int arguments require a nonempty explicit list. Deduplicate by value, preserve stable order and bound the Cartesian product before allocation (default 10,000 argument tuples per action). On excess, report the sizes and reject. No truncation or implicit sampling. An input domain constrains callers only. Never silently filter future states by that domain.
7. Print non-actions and exclusions. For an intended action with unsupported parameters or body, reject the model. Flag suspicious state-returning functions with a different argument order in `inspect`. Require an explicit decision for ambiguous candidates, such as a public `int -> t -> t`. Report suggestions to add a wrapper or `[@tla.ignore]`.

**Important** — `include Bank` can introduce fresh identifiers in the including structure. Link them back to the original exported bindings. Do not treat inclusion as a new independent state. If supporting multiple copies would require guessing, reject that composition with a targeted diagnostic.

## 5. Implementation boundaries

Use OCaml 5.3.0 on a 64-bit host as the initial reproducible target, Dune, `compiler-libs.common`, Cmdliner, Yojson and Unix. Choose a compatible Dune release and record the exact version used in CI. Prefer an existing compatible repo setup. Put version-dependent code behind one adapter and document the supported compiler version. Use a JDK 17+ runtime compatible with the pinned official TLC release. Start with [TLA+ tools v1.8.0](https://github.com/tlaplus/tlaplus/releases/tag/v1.8.0). Verify the actual binary's help and output in the first milestone.

Suggested layout, adaptable to an existing repo. Keep the libraries small until a second use justifies a split.

| Location | Responsibility |
| --- | --- |
| `bin/main.ml` | CLI, exit codes and orchestration |
| `lib/frontend/` | CMT loading, Dune lookup, signature index, attributes, calls, type checks, lowering |
| `lib/core/` | Compiler-independent values, expressions, actions, policies, domains, origins and diagnostics |
| `lib/tla/` | TLA+ names, pretty printing, config, source map and safety instrumentation |
| `lib/tlc/` | Process supervision, output parsing, decoding and single-step witness replay |
| `examples/` | Runnable counter, bank, policy and wallet |
| `test/` | Real compiled fixtures, rejection tests, CLI expectations and independent native reference cases |

### A. Build and artifact lookup

- Start with an explicit `.cmt` and repeated `-I` roots. Compile tiny fixtures with `ocamlc -bin-annot -c` in isolated build directories. Use `Cmt_format.read_cmt` and require `Implementation structure`. Reject partial, packed, interface-only, truncated and incompatible annotations. A `.cmti` or `.cmi` can provide the public signature but cannot supply the body.
- Next support `.ml` in a trusted Dune workspace. Use Dune's workspace description or a generated fixture index and actual build products. Probe the installed Dune command with `--help`, capture an example and test it. Map the canonical source path and build context to a unique implementation artifact. Build the relevant target through Dune when required. Avoid guessing `_build/default/Foo.cmt`. Test a wrapped library, an unwrapped library and two modules with the same basename. Fail with explicit candidate paths on ambiguity. For unsupported workspaces offer the explicit artifact command.
- Preserve the compiler's view of the unit. Check annotation format, recorded source digest against the source it actually describes, unit names, imported interface digests and matching public interfaces where available. When an interface is separate, read the corresponding CMI rather than assuming the CMT embeds it. An unchanged interface digest cannot prove that a body is fresh. Rebuild stale sources in source mode. In explicit artifact mode label the check as applying to the compiled artifacts and diagnose mismatches. Do not compare a generated PPX input digest to unrelated original bytes.
- Never load project executables or evaluate attribute payloads to discover the model. Dune builds can run project rules and PPXs. Document that source mode expects a trusted project and direct artifact mode expects trusted compiler artifacts. Pass argv arrays to child processes. Keep generated files separate from the user's sources.

### B. Typedtree adapter and resolution

Use the installed compiler interfaces as the authority. Read [Typedtree](https://ocaml.org/p/ocaml-compiler/5.3.0/doc/compiler-libs.common/Typedtree/index.html) and [Cmt_format](https://ocaml.org/p/ocaml-compiler/5.3.0/doc/compiler-libs.common/Cmt_format/index.html). Inspect `ocamlc -dtypedtree -bin-annot -c` on the fixtures. Include a real compiler test that locates each attribute before depending on its placement.

- Index compilation units, structures, nested modules, types, values, static aliases and `Tstr_include`. For OCaml 5.3 inspect `Texp_function` parameters and both body forms, including `function` cases. Handle value patterns inside computation patterns for `Texp_match`. Read `vb_attributes`, module binding and type declaration attributes in their actual AST positions. Attribute payloads are Parsetree fragments inside the typed tree. Parse only the documented literal grammar.
- Within a unit resolve lexical bindings by compiler identity. Across units use persistent module paths, verified interfaces, aliases, signature slots and available UIDs. Account for differing UIDs of interface declarations and implementation bindings, local identifier stamps reused across files, include rebinding and Dune wrapper aliases. Normalize identifiers to stable internal IDs before emission. Compare type constructors by identity, including private representation and public abstract view when linked to the same unit. Reject lookalike records from different modules.
- Index signatures before translating bodies. Walk from init, all selected actions, explicit checks and referenced constants into their transitive callees. Resolve `Texp_ident` and saturated `Texp_apply` with the actual paths. Whitelist supported standard primitives by identity, including operators. A local `(+)` may be a user function. Detect recursive strongly connected components and unsupported dynamic calls. A failure reports the complete call chain and the first unsupported span.
- Omit unreachable function bodies. Do not erase observable initialization effects. Reject unsupported eager top-level evaluations or initialization that can change the modeled state or prevent startup in selected units. A never-called function containing I/O and a top-level I/O call are different tests. Limit supported imports to statically resolved local units and the primitive whitelist. No fallback to arbitrary uninterpreted functions.

### C. Supported v0.1 semantics

| Support | Scope |
| --- | --- |
| Data | unit, bool, checked int, closed nullary variants, tuples, immutable records, simple type aliases |
| Expressions | variables, literals, local nonrecursive let, if, total match, record creation/update/projection, tuple construction/projection via patterns, constructors, direct saturated first-order calls |
| Patterns | variables, wildcard, booleans, nullary constructors, supported tuples and immutable records, ordered cases without guards |
| Operators | int addition, subtraction, negation and comparisons, structural equality/inequality on supported same-typed values, boolean negation and short-circuit operations |
| Safety | explicit invariants and `assert p` in reachable action bodies, including `assert p; e`. Reject assertion-disabled compilation when checks rely on assertions. |
| Reject with a location | mutable fields, refs, arrays, exceptions other than supported assertions, partial matches, recursion, polymorphic entry points, closures as data, partial application, optional/labeled calls, functor applications, first-class modules, effects, I/O, Lwt, floats, strings, lists, payload variants, arbitrary external libraries and any unimplemented construct |

Scope the first build to this table. Never silently drop a case or substitute a default value for unsupported code. Keep unsupported syntax outside the selected dependency closure harmless when its initialization is safe.

**Numbers.** Use a documented checked range of −1,000,000 through 1,000,000 for v0.1. Reject literals or input domains outside it. Check intermediate results of each executed arithmetic primitive, including helpers, conditions, init and properties. With the listed primitives and validated operands, the immediate operation fits TLC's integer arithmetic. A reachable range escape must end the run as inconclusive, even when the final mathematical result would return inside the range. Never constrain away such transitions. Do not implement OCaml overflow with unbounded arithmetic. Multiplication and division came after v0.1: a product is compared with the range before TLC computes it, and division rounds toward zero as in OCaml.

**Evaluation.** Lower to a typed expression IR with stable binder IDs, OCaml file spans, validated types and explicit control flow. A model contains one state type, init, actions with parameter domains, properties, helpers and origin metadata. Keep compiler-libs values out of the core. Preserve lexical scope, ordered pattern matching, strict let evaluation, short-circuiting and simultaneous record updates. For unordered sibling evaluations where competing failures would make the result order-dependent, reject the ambiguous case or conservatively report inconclusive. Never move a possibly failing computation outside its branch.

### D. Emission contract

Emit one state variable `s` holding the OCaml state plus a finite diagnostic variable `fault` when needed. Give every normal state the same no-fault value. Never store the last successful action, path, depth or input in the persistent state. Encode variants with unique stable tags, tuples as TLA+ tuples, records as records and unit with its own tag. Ensure names are legal, deterministic and collision-free for keywords, apostrophes, shadowed variables and qualified modules. Retain the reverse mapping. Sort definitions topologically and report cycles.

For the counter, the semantic reference before diagnostic instrumentation is below. Equivalent pretty printing is fine.

```tla
---- MODULE Model ----
EXTENDS Integers
VARIABLE s
Init == s = [count |-> 0]
Increment == s' = IF s.count < 3
                  THEN [s EXCEPT !.count = s.count + 1]
                  ELSE s
Next == Increment
Small == s.count < 3
====
```

```text
INIT Init
NEXT Next
INVARIANT Small
CHECK_DEADLOCK FALSE
```

- Emit `Next` as a disjunction of named actions. For each input use finite existential quantification, e.g. `\E amount \in {10,20,50} : Withdraw(amount)`. Validate each emitted fixture with the pinned TLC. Render operations with explicit parentheses or a precedence-aware printer.
- Carry a value and success/fault result through lowering. Only evaluate child operations on the relevant path with valid operands. For example, use nested `IF` and `LET` to propagate failures. An action assertion failure can produce a terminal state preserving the last valid `s` with a site-specific fault tag. Check a generated fault invariant. Classify assertion sites as violations and range sites as inconclusive. For predicates use distinct guarded checks. For init use a guarded check or pre-evaluate closed init with identical checked semantics. Never disguise an undefined predicate as a false user property. Test the initial-state case separately.
- Each transition defines every primed variable. Scope v0.1 to safety. Disable deadlock reporting deliberately and document it. Do not add fairness, a depth cutoff, random simulation or a state constraint to force success.

## 6. TLC integration and witness quality

Select the jar via `--tlc-jar`, then `TLA2TOOLS_JAR`, then a documented local cache. Provide an explicit setup command for fetching a pinned official artifact with a verified digest, using release metadata where available. Do not commit the jar, download on every check, invent a checksum or use a moving release. Record the version and digest actually exercised. If provisioning is blocked, accept a user-provided local jar and leave live TLC tests visibly pending until run.

Use the [official CLI guide](https://github.com/tlaplus/tlaplus/blob/master/USE.md). Probe the pinned binary on a tiny passing and failing spec first. Capture real outputs as small sanitized fixtures. Run this initial probe from an isolated directory.

```sh
java -cp "$TLA2TOOLS_JAR" tlc2.TLC -workers 1 -tool \
  -config Model.cfg -dumpTrace json trace.json Model.tla
```

1. Read the pinned version's structured message codes, process status, completion statistics and JSON trace format. Test observed formats, including any special handling of a failure in init. Do not parse only an English success string or assume the JSON includes argument labels. Treat parse failures, conflicting messages, unknown terminal results or a missing required witness as tool errors. Allow a validated single-state witness for an initial violation.
2. Drain stdout and stderr safely, bound diagnostic storage, enforce timeout, terminate and reap the child on timeout or cancellation, and remove only owned temporary files. Test missing Java, bad jar, nonzero exit, a hung process, broken JSON and two simultaneous runs. Exit 0 for `check` requires evidence of completed exploration.
3. Decode raw states through the source map. Validate init. For adjacent states enumerate the finite action arguments and replay a **single** transition in a small deterministic IR evaluator. Select a call that reproduces the edge, using TLC labels when reliable. Break ties deterministically and indicate reconstructed or ambiguous calls. Do not claim an exclusive cause when multiple actions reach the same state. Re-evaluate the final property or fault. A disagreement invalidates the report.
4. Print the source-level property and location, actual argument values and OCaml states. For a failed assertion show the attempted call and assertion site. Distinguish it from a successful state update. Keep raw TLC artifacts for debugging when requested. A trace does not need a second production graph explorer.

## 7. Tests that decide whether the implementation is correct

Use real compiled OCaml fixtures. Golden files alone cannot detect a translator that is consistently wrong. Compile the small trusted test modules into a **test-only** OCaml harness. Call their actual functions, independently enumerate their finite input domains and explore states with a queue and structural equality. Do not derive expected values from the translator or its IR evaluator. For abstract Bank, compare through `balance` and `is_frozen`. Never execute arbitrary target code in the normal CLI.

Compare native reachable states and labeled one-step transitions with IR execution on the same fixtures. For small passing cases use TLC state dumps or generated membership checks as a second cross-check alongside counts. For failures compare the property, first failing depth under single-worker BFS, and a replay of every reported step against native calls. TLC may stop before exploring all states on failure. Do not require an exact order among equally short witnesses.

| ID | Required acceptance test |
| --- | --- |
| T01 | Counter fails at depth 3. Fixed counter passes with 4 states. A separately compiled counter with cap 5 and property `count < 5` fails at depth 5. |
| T02 | A false initial property fails at depth 0. Multiple invariants are each checked, with the failing name and source span. |
| T03 | Wallet passes with 11 states. Omitting the int domain, giving an empty list, specifying an unknown parameter, malformed payload or excessive product fails with a precise diagnostic. |
| T04 | Buggy Bank fails at depth 3 via both the sidecar and external policy. Fixed Bank passes with 22 states in both modes. No production annotation required. |
| T05 | Bank's interface hides the representation and the helper. A hidden `t -> t` helper must not become an action. `is_frozen` must not become an invariant. A wrong policy type fails. |
| T06 | Nested roots, identical short names, an explicit selector, re-exported aliases, shadowed operators, repeated slot names and a different module with an identical record shape resolve correctly or fail closed. |
| T07 | Distinct actions giving the same successor do not multiply states. Constant init, a no-op action and a true invariant produce one reachable state. |
| T08 | An unreachable function with I/O is harmless. Reachable I/O, ignored-but-called unsupported code, recursion, mutation, a partial match and eager unsupported initialization are rejected. Include the call chain. |
| T09 | Simultaneous record swap reads both old fields. Nested lets shadow correctly. A skipped branch containing a range escape stays harmless. A strict unused let with the same escape is inconclusive. |
| T10 | A reachable assertion fails with its site and attempted call. A safe action with only a supported assertion can be checked. Zero checks, zero actions, misspelled attributes and conflicting annotations cannot pass. |
| T11 | A range escape in init, action, helper or property is inconclusive. Literal out of range is invalid input. A stuck process times out and leaves no child behind. |
| T12 | Missing, incompatible, stale or ambiguous artifacts produce actionable diagnostics. Changing only a dependency implementation while keeping the interface unchanged changes the next source-mode result. |
| T13 | Malformed TLC output, truncated traces, a deliberately tampered witness, missing tools and a rejected generated spec never produce `ok`. Test paths with spaces and concurrent invocations. |
| T14 | Deterministic fixture generation covers at least 20 small finite models with different caps, guards, variants, products and record updates. Compare actual OCaml behavior, lowered transitions and live TLC outcomes. Record seeds and minimize any failure to a regression fixture. |

## 8. Milestones in implementation order

Each row is an independently resumable chunk. Record real command results. A later phase may have independent tests while a tool is unavailable. Keep any unverified gate open.

| Phase | Implement | Gate before marking done |
| --- | --- | --- |
| M0 | Dune package `ocaml-tla`, executable, minimal test runner, tool/version probes, real CMT reader and TLC smoke test | Build a fresh fixture, print its typed binding names, types and attributes. Run a tiny hand-written passing and failing spec to capture actual TLC behavior. |
| M1 | Vertical slice for explicit `.cmt`, one record, int comparisons, addition, if, direct action, invariant, checked arithmetic and actual TLC | T01 and initial violation in T02. Show changing the source changes the emitted spec and witness. No hard-coded module, field or property names. |
| M2 | Root selection, annotation grammar, supported AST subset, domain generation, stable source mapping, inspect and emit | T03, T07, T09, T10 and numeric parts of T11. All expressions outside the implemented subset give an error. |
| M3 | Module index, cross-file lookup, exported signature filtering, `include`, abstract types, private helpers, external policies and Dune source mode | T04, T05, T06, T08 and T12, with at least one wrapped Dune library. Demonstrate unchanged Bank source checked through two entry points. |
| M4 | Robust TLC supervisor, normalized JSON and text results, replay and diagnostics | Finish T02, T11 and T13. Re-run previous gates through the public CLI. |
| M5 | Independent native reference tests, generated finite cases, CI and user documentation | T14 and all earlier gates from a clean temporary checkout or isolated source copy. Run README commands exactly. |

**When starting with a short context window**, do M0 and the first red/green M1 test first. When resuming, rely on the actual repository and tests over a stale checklist. Continue until M5 or a concrete blocker. No separate approval between phases.

### Commands to make real

```sh
dune build @all
dune runtest
export TLA2TOOLS_JAR=/absolute/path/to/tla2tools.jar
dune build @runtest-tlc
dune exec ocaml-tla -- inspect examples/bank.ml
dune exec ocaml-tla -- emit examples/counter.ml --out-dir _out/counter
dune exec ocaml-tla -- check examples/counter.ml
dune exec ocaml-tla -- check examples/bank_tla.ml --json
dune exec ocaml-tla -- check examples/bank.ml --invariant Bank_policy.non_negative
dune exec ocaml-tla -- check examples/wallet.ml --module Wallet
```

The three deliberately buggy checks above must return 1. Wallet returns 0. Set the jar environment variable for checks or use the documented cache. Provide a test script that asserts these specific exit codes so an expected violation cannot mask an unrelated execution error. `dune runtest` must exercise the frontend and emitter offline. Create the separate Dune alias `@runtest-tlc` for live tests, required in CI, with a hard failure if TLC is missing. Avoid running a nested Dune build against a locked workspace in Dune tests. Use prebuilt fixtures or a temporary independent project for source-mode tests.

## 9. Release checklist and deferred scope

- [x] A new developer can build from documented opam dependencies and run the three examples. The CLI help describes all supported flags, selection rules, domains and exit statuses.
- [x] Full-unit inference, nested selection, a sidecar with `include`, and external policy selection all work with genuine typed artifacts. Both failing and passing Bank variants are reproducible.
- [x] Unsupported reachable constructs, missing properties and inconclusive runs never turn into a passing result. The report names the actual model, domains, checked properties and excluded operations.
- [x] T01–T14 pass, including live TLC and native reference comparisons. The CI job executes both test commands. Report which platforms actually ran.
- [x] README gives one minimal example, one realistic existing-module example, expected traces, remediation for common errors, limitations, TLC setup and language compatibility. No claims of arbitrary OCaml verification.

**After v0.1 only** — payload variants and options, finite lists and maps, more compiler adapters, richer action sequences, explicit scheduler models for Lwt, an optional native checker and proof tooling. Each needs separate semantics and tests. Do not implement a second TLC, a custom theorem prover, general heap analysis or automatic async interleaving during this release.

## 10. Handoff protocol

Create `PROGRESS.md` on the first implementation pass. Keep it short enough for the next agent to load first. Update after each gate and before ending a session. Do not mark planned or mocked work complete.

```markdown
# ocaml-tla progress
- Last verified phase and current task
- OCaml / Dune / Java / TLC versions and artifact source
- Working commands with actual exit codes and relevant counts
- Passed T-IDs and pending T-IDs, separating offline and live tests
- Changed files and any intentional deviations from PLAN.md
- Smallest reproducer for an outstanding failure
- Next concrete edit and the command that will validate it
- Blockers and what has been tried
```

When a version-specific API differs from an example, follow the installed interface and document the adjustment. Keep the public examples and safety semantics intact. If an acceptance expectation appears wrong, reproduce it independently before changing it and record the evidence. End each session with a concise report of what works, which checks actually ran, remaining limitations and the next unfinished gate.
