#!/usr/bin/env bash
# RUSTC_WRAPPER that leaves the cryptographic primitives and the fuzzing helpers
# without coverage instrumentation. Their coverage is noise and slows signing.
# Cargo does not notice a new wrapper, so remove fuzz/target after editing this.
set -euo pipefail

skip=' --crate-name (ml_dsa|ml_kem|module_lattice|keccak|sha2|sha3|shake|pqcert_fuzz) '
if [[ " $* " =~ $skip ]]; then
  args=()
  for arg in "$@"; do
    [[ $arg == *sancov* || $arg == *sanitizer-coverage* ]] || args+=("$arg")
  done
  set -- "${args[@]}"
fi
exec "$@"
