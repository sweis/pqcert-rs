#!/usr/bin/env bash
# Generate Merkle Tree Certificate vectors with the draft's reference tool, built
# from demo/ in https://github.com/ietf-plants-wg/merkle-tree-certs. Its
# signatures are randomized, so the output differs on every run.
#
# Usage: gen-mtc-vectors.sh <path to the demo binary> <output directory>
set -euo pipefail

demo=$(realpath "$1")
keys=$(realpath "$(dirname "$0")/../testdata/openssl")
mkdir -p "$2"
cd "$2"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

private() { grep -v -e '^-----' "$keys/$1.key" | tr -d '\n'; }
public() { openssl pkey -in "$keys/$1.key" -pubout -outform DER | base64 -w0; }
dates='"NotBefore": "2025-01-01T00:00:00Z", "NotAfter": "2045-12-31T23:59:59Z"'
server="$dates, \"PublicKey\": \"$(public leaf)\", \"DNSNames\": [\"a.example\"],
  \"KeyUsage\": [\"DigitalSignature\"], \"ExtKeyUsage\": [\"ServerAuth\"]"
ca='"Checkpoint": "standalone", "Cosigners": ["32473.1"]'
both='"Checkpoint": "standalone", "Cosigners": ["32473.2.1", "32473.1"]'

cat > "$tmp/config.json" <<JSON
{
  "Version": "plants-07", "ID": "32473.1", "LogNumber": 2,
  "Cosigners": [
    {"CosignerID": "32473.1", "SignatureAlgorithm": "mldsa87", "PrivateKey": "$(private root)"},
    {"CosignerID": "32473.2.1", "SignatureAlgorithm": "mldsa87", "PrivateKey": "$(private ca)"}
  ],
  "CACert": {$dates, "IsCA": true, "KeyUsage": ["CertSign"],
    "MinSerial": {"Log": 2, "Index": 5}, "MaxSerial": {"Log": 2, "Index": 1000}},
  "Entries": [
    {"Repeat": 4, "Null": true},
    {$server, "Certificates": [{$ca}]},
    {"Repeat": 5, $server},
    {$server, "Checkpoints": ["standalone"], "Certificates": [
      {$ca},
      {$both},
      {"SubtreeStart": 8, "SubtreeEnd": 16, "Cosigners": ["32473.1"]},
      {"Checkpoint": "landmark"},
      {"Checkpoint": "landmark", "ExtraCosignatures": [{"CosignerID": "32473.0", "Signature": ""}]},
      {$ca, "BitFlipProof": true},
      {"Checkpoint": "landmark", "BitFlipProof": true},
      {"Checkpoint": "landmark", "UnusedBit": true},
      {$both, "DontSortCosigners": true},
      {"Checkpoint": "standalone", "Cosigners": ["32473.2.1"]},
      {$ca, "OverrideTBSSignatureAlgorithm": "MAsGCWCGSAFlAwQDEw=="},
      {$ca, "OverrideSignatureAlgorithm": "MAsGCWCGSAFlAwQDEw=="}
    ]},
    {"Repeat": 20, "Null": true},
    {$server, "MTCEntryExtensions": "AAEAAA==", "Checkpoints": ["standalone", "landmark"],
      "Certificates": [{$ca}]},
    {"Repeat": 1000, "Null": true},
    {$server, "Checkpoints": ["standalone"], "Certificates": [{$ca}]}
  ]
}
JSON
"$demo" generate -config "$tmp/config.json" -out "$tmp/out" > "$tmp/log"
cp "$tmp/out/ca_cert.pem" ca.crt
sed -nE 's/^ +Landmark subtree \[(.+), (.+)\) with hash /trusted-subtree 32473.1 2 \1 \2 /p' \
  "$tmp/log" > subtrees.txt

: > certificates.tsv
# expect <generated file> <name> <"ok" or part of the error message>
expect() {
  sed -n '/BEGIN CERTIFICATE-/,$p' "$tmp/out/cert_$1.pem" > "$2.crt"
  printf '%s\t%s\n' "$2" "$3" >> certificates.tsv
}
expect 4_0 below-min-serial "revoked range"
expect 10_0 standalone ok
expect 10_1 two-cosigners ok
expect 10_2 larger-subtree ok
expect 10_3 landmark ok
expect 10_4 landmark-grease ok
expect 10_5 standalone-bit-flip "signature verification failed"
expect 10_6 landmark-bit-flip "does not match the trusted subtree"
expect 10_7 unused-bit "whole number of bytes"
expect 10_8 unsorted-cosigners "unique and sorted"
expect 10_9 no-ca-cosigner "neither trusted nor signed"
expect 10_10 wrong-inner-algorithm "must match"
expect 10_11 wrong-outer-algorithm "is not allowed"
expect 31_0 entry-extension ok
expect 1032_0 above-max-serial "revoked range"
