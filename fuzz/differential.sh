#!/usr/bin/env bash
# List the chains in the corpus of the `chain` target that pqcert accepts and
# OpenSSL 3.5 or later rejects, one per line with OpenSSL's reason.
# Expect self-issued certificates, which OpenSSL may take for self-signed ones,
# and malformed values in extensions that pqcert treats as opaque.
#
# Usage: differential.sh [corpus directory] [output directory for the PEM files]
set -euo pipefail
shopt -s failglob

fuzz=$(dirname "$0")
out=${2:-$(mktemp -d)}
mkdir -p "$out"
cargo run --quiet --release --manifest-path "$fuzz/Cargo.toml" --example skeleton -- \
  accepted "${1:-$fuzz/corpus/chain}" "$out"

verify() {
  openssl verify -x509_strict -check_ss_sig -policy_check -no-CApath -no-CAstore "${@:2}" \
    -CAfile "${1%.chain}.anchor" -untrusted "$1" "$1" 2>&1
}

now=1893456000
total=0
for chain in "$out"/*.chain; do
  total=$((total + 1))
  result=$(verify "$chain" -attime $now) && continue
  # OpenSSL 3.x treats notAfter as exclusive, so it may have expired just now.
  if [[ $result == *"has expired"* && $(verify "$chain" -attime $((now - 1))) != *"has expired"* ]]; then
    result=$(verify "$chain" -no_check_time) && continue
  fi
  reason=$(grep -aoE 'depth lookup: .*|error:[0-9A-F]{8}:[^:]*:[^:]*:[^:]*' <<< "$result" | paste -sd';' || true)
  printf '%s\t%s\n' "$chain" "${reason:-unknown}"
done
echo "checked $total chains in $out" >&2
