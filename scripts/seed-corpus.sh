#!/usr/bin/env bash
# Seed a fuzz corpus with the test vectors, as both PEM and DER.
#
# Usage: seed-corpus.sh <corpus directory>
set -euo pipefail

mkdir -p "$1"
for file in "$(dirname "$0")"/../testdata/*/*.{crt,csr,key,pub}; do
  [[ -f $file ]] || continue
  name=$(basename "$file")
  cp "$file" "$1/$name.pem"
  grep -v -e '^-----' "$file" | base64 -d > "$1/$name.der"
done
