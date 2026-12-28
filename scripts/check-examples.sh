#!/bin/sh
# Runs the README examples and asserts each exact exit code.
set -u
cd "$(dirname "$0")/.."
dune build ./bin/main.exe || exit 1
failed=0
expect() {
  wanted=$1
  shift
  ./_build/default/bin/main.exe "$@" >/dev/null 2>&1
  got=$?
  if [ "$got" -eq "$wanted" ]; then echo "ok   $got  $*"; else echo "FAIL $got (wanted $wanted)  $*"; failed=1; fi
}
expect 0 inspect examples/bank.ml
expect 0 emit examples/counter.ml --out-dir _out/counter
expect 1 check examples/counter.ml
expect 1 check examples/bank_tla.ml --json
expect 1 check examples/bank.ml --invariant Bank_policy.non_negative
expect 0 check examples/wallet.ml --module Wallet
expect 2 check examples/bank.ml
exit $failed
