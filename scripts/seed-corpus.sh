#!/usr/bin/env bash
# Seed the corpus of a fuzz target from the test vectors.
#
# Usage: seed-corpus.sh <target>
set -euo pipefail

cd "$(dirname "$0")/.."
target=$1
corpus=fuzz/corpus/$target
mkdir -p "$corpus"

if [[ $target =~ ^(parse|verify)$ ]]; then
  for file in testdata/*/*.{crt,csr,key,pub}; do
    [[ -f $file ]] || continue
    name=$(basename "$file")
    cp "$file" "$corpus/$name.pem"
    grep -v -e '^-----' "$file" | base64 -d > "$corpus/$name.der"
  done
fi

if [[ $target == mtc ]]; then
  for file in testdata/mtc/*.crt; do
    grep -v -e '^-----' "$file" | base64 -d > "$corpus/$(basename "$file").der"
  done
  cp testdata/mtc/subtrees.txt "$corpus"
  pqcert() { cargo run --quiet -- "$@"; }
  ca=$(mktemp)
  trap 'rm "$ca"' EXIT
  rm -f "$corpus/log"
  pqcert mtc ca testdata/openssl/root.key 2d 32473.1 > "$ca"
  pqcert mtc new-log "$ca" "$corpus/log"
  for _ in 1 2 3; do
    pqcert mtc sign testdata/openssl/root.key "$ca" "$corpus/log" 1d server-auth \
      testdata/openssl/no-extensions.csr > /dev/null
    pqcert mtc landmark "$corpus/log" > /dev/null
  done
fi

# See fuzz/src/skeleton.rs.
if [[ $target =~ ^(parse|request|chain)$ ]]; then
  cargo run --quiet --release --manifest-path fuzz/Cargo.toml --example skeleton -- \
    seed "$target" testdata/openssl "$corpus"
fi

if [[ $target == name ]]; then
  label=$(printf 'a%.0s' {1..63})
  for name in 'CN=a\, b\\ , OU=x+ O=Example,C=US' '2.5.4.3=#0c0161,DC=com' 'ip:2001:db8::1' \
    "dns:*.$label.$label.$label.example.com" 'email:a.b+c@example.com' 'uri:https://u@[::1]:8443/?q#f'; do
    printf '%s' "$name" > "$corpus/seed-${#name}"
  done
fi
