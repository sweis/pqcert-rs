#!/usr/bin/env bash
# Cross-check pqcert against OpenSSL 3.5 or later.
#
# Usage: interop.sh <path to pqcert>
set -euo pipefail

pqcert=$(realpath "$1")
repo=$(realpath "$(dirname "$0")/..")
tmp=$(mktemp -d)
trap 'kill $(jobs -p) 2> /dev/null || true; rm -rf "$tmp"' EXIT
cd "$tmp"
openssl version

echo "== Stored vectors are reproducible"
"$repo/scripts/gen-vectors.sh" vectors 2> /dev/null
diff -r vectors "$repo/testdata/openssl"

echo "== OpenSSL accepts every vector that pqcert accepts"
while IFS=$'\t' read -r anchors chain expected; do
  [[ $expected == ok ]] || continue
  # RFC 5280 section 4.1.2.5 makes notAfter inclusive. OpenSSL 3.x treats it as exclusive.
  [[ $chain == valid-for-one-second ]] && continue
  (cd vectors && for c in ${chain//,/ }; do cat "$c.crt"; done) > chain.pem
  # OpenSSL does not try a second anchor with the same name and key identifier.
  openssl verify -x509_strict -check_ss_sig -attime 1893456000 \
    -CAfile "vectors/${anchors##*,}.crt" -untrusted chain.pem chain.pem > /dev/null
done < vectors/certificates.tsv

echo "== OpenSSL accepts pqcert keys, requests and certificates"
"$pqcert" generate-key > root.key
"$pqcert" self-sign root.key 10y --subject "CN=Root,O=Exämple,C=US" --ca > root.crt
"$pqcert" generate-key > ca.key
"$pqcert" request ca.key --subject CN=CA --ca |
  "$pqcert" sign root.key root.crt 1y --ca --path-len 0 > ca.crt
"$pqcert" generate-key > server.key
"$pqcert" request server.key --dns localhost > server.csr
"$pqcert" sign ca.key ca.crt 90d server.csr --eku server-auth > server.crt
"$pqcert" generate-key -a ml-kem-1024 > kem.key
"$pqcert" get-public-key kem.key |
  "$pqcert" sign ca.key ca.crt 90d --email a@example.com --eku email-protection > kem.crt

openssl req -in server.csr -verify -noout
openssl verify -x509_strict -check_ss_sig -CAfile root.crt -untrusted ca.crt server.crt kem.crt
for key in server kem; do
  openssl pkey -in $key.key -check -noout
  cmp <(openssl pkey -in $key.key -pubout) <("$pqcert" get-public-key $key.key)
done
openssl x509 -in kem.crt -noout -pubkey > kem.pub
openssl pkeyutl -encap -pubin -inkey kem.pub -out ciphertext -secret sent
openssl pkeyutl -decap -inkey kem.key -in ciphertext -secret received
cmp sent received

echo "== pqcert accepts OpenSSL keys, requests and certificates"
openssl genpkey -algorithm ML-DSA-87 -out openssl.key
cmp <(openssl pkey -in openssl.key -pubout) <("$pqcert" get-public-key openssl.key)
openssl req -new -config /dev/null -key openssl.key -subj /CN=client -outform DER |
  "$pqcert" sign ca.key ca.crt 1d --eku client-auth > client.crt
printf '%s\n' keyUsage=critical,digitalSignature extendedKeyUsage=serverAuth > ext
openssl x509 -req -in server.csr -CA ca.crt -CAkey ca.key -subj /CN=server -extfile ext -days 1 |
  cat - ca.crt | "$pqcert" verify root.crt > /dev/null

echo "== Mutual TLS 1.3 with ML-KEM-1024 and ML-DSA-87"
openssl s_server -accept 127.0.0.1:0 -cert server.crt -key server.key -cert_chain ca.crt \
  -CAfile root.crt -Verify 2 -verify_return_error -groups MLKEM1024 -www > server.log 2>&1 &
for _ in $(seq 50); do grep -q '^ACCEPT' server.log && break; sleep 0.1; done
port=$(sed -n 's/^ACCEPT.*://p' server.log)
printf 'GET / HTTP/1.0\r\n\r\n' |
  openssl s_client -connect "127.0.0.1:$port" -quiet -verify_hostname localhost \
    -verify_return_error -x509_strict -CAfile root.crt -cert client.crt -key openssl.key \
    -cert_chain ca.crt -groups MLKEM1024 2> /dev/null | grep 'Verify return code: 0'

echo "PASS"
