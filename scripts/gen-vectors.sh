#!/usr/bin/env bash
# Generate the CNSA 2.0 profile test vectors with OpenSSL 3.5 or later.
# Keys, serials, dates and signatures are all deterministic.
#
# Usage: gen-vectors.sh <output directory>
set -euf -o pipefail

mkdir -p "$1"
cd "$1"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
: > certificates.tsv
: > requests.tsv

repeat() { printf "$1%.0s" $(seq "$2"); }

# key <name> <algorithm> <seed byte> <seed length>
key() {
  openssl genpkey -algorithm "$2" -pkeyopt "hexseed:$(repeat "$3" "$4")" \
    -provparam ml-dsa.output_formats=seed-only -provparam ml-kem.output_formats=seed-only \
    -out "$1.key"
  openssl pkey -in "$1.key" -pubout -out "$tmp/$1.pub"
}

# RFC 7093 method 2: the first 160 bits of SHA-384(subjectPublicKey).
key_id() {
  openssl pkey -pubin -in "$tmp/$1.pub" -outform DER | tail -c +23 |
    openssl dgst -sha384 -r | cut -c1-40
}

key root ML-DSA-87 01 32
key ca ML-DSA-87 02 32
key ca2 ML-DSA-87 03 32
key leaf ML-DSA-87 04 32
key kem ML-KEM-1024 05 64
key mldsa65 ML-DSA-65 06 32
key mlkem768 ML-KEM-768 07 64
printf '302e020100300506032b657004220420%s' "$(repeat 08 32)" | xxd -r -p |
  openssl pkey -inform DER -out ed25519.key
openssl pkey -in ed25519.key -pubout -out "$tmp/ed25519.pub"

serial=0
# cert <name> <subject> <key> <issuer cert, or "self"> <issuer key> <extension>...
# SERIAL, FROM, TO and SIGOPT override the defaults.
cert() {
  local name=$1 subject=$2 key=$3 issuer=$4 issuer_key=$5
  shift 5
  serial=$((serial + 1))
  printf '%s\n' "$@" > "$tmp/ext"
  local signer=(-CA "$issuer.crt" -CAkey "$issuer_key.key" -force_pubkey "$tmp/$key.pub")
  [[ $issuer == self ]] && signer=(-key "$key.key")
  openssl x509 -new -subj "$subject" "${signer[@]}" -extfile "$tmp/ext" \
    -set_serial "${SERIAL:-$serial}" -not_before "${FROM:-20250101000000Z}" \
    -not_after "${TO:-20451231235959Z}" -sigopt deterministic:1 ${SIGOPT:+-sigopt "$SIGOPT"} \
    -out "$name.crt"
}

# expect <anchor> <comma-separated chain> <"ok" or part of the error message>
expect() { printf '%s\t%s\t%s\n' "$@" >> certificates.tsv; }

CA=basicConstraints=critical,CA:TRUE
CA_KU=keyUsage=critical,keyCertSign,cRLSign
SIGN=keyUsage=critical,digitalSignature
ENCIPHER=keyUsage=critical,keyEncipherment
SERVER=extendedKeyUsage=serverAuth
AKI=authorityKeyIdentifier=keyid:always
NO_AKI=authorityKeyIdentifier=none
ski() { echo "subjectKeyIdentifier=$(key_id "$1")"; }

# Shorthands for certificates issued by the root, or self-signed with its key.
root() { local n=$1 e=$2; shift 2; cert "$n" /CN=Root root self root "$@"; expect "$n" "$n" "$e"; }
ca() { local n=$1 e=$2; shift 2; cert "$n" /CN=CA ca root root "$@"; expect root "$n" "$e"; }
leaf() { local n=$1 e=$2; shift 2; cert "$n" /CN=Leaf leaf root root "$@"; expect root "$n" "$e"; }
kem() { local n=$1 e=$2; shift 2; cert "$n" /CN=KEM kem root root "$@"; expect root "$n" "$e"; }

# --- Certificates that pqcert reproduces byte for byte (see src/tests.rs) ---

# pqcert generates nothing that lasts longer than 180 days.
FROM=20291001000000Z TO=20300329235959Z

cert root "/C=US/O=Example/CN=Root" root self root $CA $CA_KU "$(ski root)" $NO_AKI
expect root root ok
ca ca ok $CA,pathlen:0 $CA_KU "$(ski ca)" $AKI
SAN="subjectAltName=DNS:example.com,DNS:*.example.com,IP:192.0.2.1,IP:2001:db8::1"
SAN=$SAN,email:a@example.com,URI:spiffe://example.com/a
cert leaf /CN=example.com leaf ca ca $SIGN $SERVER,clientAuth $SAN "$(ski leaf)" $AKI
expect root leaf,ca ok
cert kem / kem ca ca $ENCIPHER extendedKeyUsage=emailProtection \
  subjectAltName=critical,email:a@example.com "$(ski kem)" $AKI
expect root kem,ca ok
cert self-signed-leaf /CN=Leaf leaf self leaf \
  $SIGN extendedKeyUsage=critical,timeStamping "$(ski leaf)" $AKI
expect self-signed-leaf self-signed-leaf ok
unset FROM TO

# --- Other valid certificates ---

expect root leaf,ca,root ok
root root-with-aki ok $CA $CA_KU,digitalSignature,nonRepudiation subjectKeyIdentifier=hash $AKI
leaf leaf-non-repudiation ok $SIGN,nonRepudiation $SERVER $AKI
leaf leaf-no-ski ok $SIGN $SERVER subjectKeyIdentifier=none $AKI
leaf leaf-ca-false ok basicConstraints=CA:FALSE $SIGN $SERVER $AKI
leaf leaf-policy ok $SIGN $SERVER $AKI certificatePolicies=1.3.6.1.4.1.32473.1
leaf leaf-unknown-extension ok $SIGN $SERVER $AKI 1.3.6.1.4.1.32473.2=DER:0500
leaf leaf-other-name ok $SIGN $SERVER $AKI "subjectAltName=otherName:1.3.6.1.4.1.32473.3;UTF8:x"
SERIAL=0x7f$(repeat ff 19) leaf leaf-max-serial ok $SIGN $SERVER $AKI

# --- Sections 4 and 6: algorithms and base fields ---

cert root-mldsa65 /CN=Root65 mldsa65 self mldsa65 $CA $CA_KU
cert signed-by-mldsa65 /CN=Leaf leaf root-mldsa65 mldsa65 $SIGN $SERVER $AKI
expect root signed-by-mldsa65 "id-ml-dsa-65 is not allowed"
for k in mldsa65 mlkem768 ed25519; do
  cert key-$k /CN=Leaf $k root root $SIGN $SERVER $AKI
  expect root key-$k "is not allowed by CNSA 2.0"
done
SIGOPT=context-string:x leaf signature-with-context "signature verification failed" $SIGN $SERVER $AKI
SERIAL=0 leaf serial-zero "serial number must be positive" $SIGN $SERVER $AKI
SERIAL=-1 leaf serial-negative "serial number must be positive" $SIGN $SERVER $AKI
SERIAL=0x$(repeat ff 20) leaf serial-too-long "longer than 20 octets" $SIGN $SERVER $AKI

# --- Section 7.1: self-signed CA certificates ---

root root-path-len "must not have a pathLenConstraint" $CA,pathlen:1 $CA_KU
root root-no-ski "must have a subjectKeyIdentifier" $CA $CA_KU subjectKeyIdentifier=none $NO_AKI
root root-no-key-usage "keyUsage must be present" $CA
root root-no-crl-sign "lacks a required bit" $CA keyUsage=critical,keyCertSign

# --- Section 7.2: other CA certificates ---

ca ca-no-aki "authorityKeyIdentifier must be present" $CA $CA_KU $NO_AKI
ca ca-non-critical-constraints "basicConstraints must be critical" basicConstraints=CA:TRUE $CA_KU $AKI
ca ca-non-critical-key-usage "keyUsage must be critical" $CA keyUsage=keyCertSign,cRLSign $AKI
ca ca-key-encipherment "forbidden bit" $CA $CA_KU,keyEncipherment $AKI
ca ca-critical-policy "certificatePolicies must not be critical" $CA $CA_KU $AKI \
  certificatePolicies=critical,1.3.6.1.4.1.32473.1
kem ca-kem-key "CA key must be ML-DSA-87" $CA $CA_KU $AKI
# Valid under the profile, but not implemented, so pqcert fails closed.
ca ca-name-constraints "unsupported extension" $CA $CA_KU $AKI "nameConstraints=permitted;DNS:example.com"
ca ca-policy-constraints "unsupported extension" $CA $CA_KU $AKI policyConstraints=requireExplicitPolicy:0
ca ca-policy-mappings "unsupported extension" $CA $CA_KU $AKI policyMappings=1.2.3:1.2.4
ca ca-inhibit-any-policy "unsupported extension" $CA $CA_KU $AKI inhibitAnyPolicy=0

# --- Section 7.3: end-entity certificates ---

leaf leaf-no-aki "authorityKeyIdentifier must be present" $SIGN $SERVER $NO_AKI
leaf leaf-no-key-usage "keyUsage must be present" $SERVER $AKI
leaf leaf-only-non-repudiation "lacks a required bit" keyUsage=critical,nonRepudiation $SERVER $AKI
leaf leaf-key-encipherment "forbidden bit" $SIGN,keyEncipherment $SERVER $AKI
leaf leaf-key-cert-sign "forbidden bit" $SIGN,keyCertSign $SERVER $AKI
leaf leaf-no-eku "must have extendedKeyUsage" $SIGN $AKI
leaf leaf-any-eku "anyExtendedKeyUsage" $SIGN $SERVER,anyExtendedKeyUsage $AKI
leaf leaf-path-len "only allowed in CA" basicConstraints=DER:3003020100 $SIGN $SERVER $AKI
kem kem-digital-signature "forbidden bit" $ENCIPHER,digitalSignature $SERVER $AKI
kem kem-key-agreement "lacks a required bit" keyUsage=critical,keyAgreement $SERVER $AKI
kem kem-code-signing "inconsistent with keyEncipherment" $ENCIPHER extendedKeyUsage=codeSigning $AKI

# --- RFC 5280 extension rules and DER strictness ---

leaf unknown-critical-extension "unsupported extension" $SIGN $SERVER $AKI \
  1.3.6.1.4.1.32473.2=critical,DER:0500
leaf critical-ski "must not be critical" $SIGN $SERVER $AKI subjectKeyIdentifier=critical,hash
leaf aki-without-key-id "must have a keyIdentifier" $SIGN $SERVER authorityKeyIdentifier=issuer:always
leaf aki-issuer-and-serial ok $SIGN $SERVER $AKI,issuer:always
leaf aki-serial-only "must appear together" $SIGN $SERVER \
  "authorityKeyIdentifier=DER:30198014$(key_id root)820101"
leaf duplicate-policy "duplicate certificate policy" $SIGN $SERVER $AKI \
  certificatePolicies=DER:300e300506032a0304300506032a0304
leaf san-empty-directory-name "empty directoryName" $SIGN $SERVER $AKI subjectAltName=DER:3004a4023000
leaf empty-eku "extendedKeyUsage must not be empty" $SIGN extendedKeyUsage=DER:3000 $AKI
leaf empty-san "subjectAltName must not be empty" $SIGN $SERVER $AKI subjectAltName=DER:3000
leaf empty-policies "certificatePolicies must not be empty" $SIGN $SERVER $AKI certificatePolicies=DER:3000
leaf san-nul-byte "invalid DNS name" $SIGN $SERVER $AKI subjectAltName=DER:30058203610062
leaf san-bad-ip "invalid IP address" $SIGN $SERVER $AKI subjectAltName=DER:30078705c000020100
leaf key-usage-trailing-zeros "not canonical" keyUsage=critical,DER:03020080 $SERVER $AKI
leaf key-usage-unknown-bit "not canonical" keyUsage=critical,DER:0303068040 $SERVER $AKI
leaf explicit-default-ca "not canonical" basicConstraints=DER:3003010100 $SIGN $SERVER $AKI
cert empty-subject / leaf root root $SIGN $SERVER $AKI subjectAltName=DNS:example.com
expect root empty-subject "requires a critical subjectAltName"

# --- Path validation ---

TO=20291231235959Z leaf expired "only valid from" $SIGN $SERVER $AKI
FROM=20300101000001Z leaf not-yet-valid "only valid from" $SIGN $SERVER $AKI
FROM=20300101000000Z TO=20300101000000Z leaf valid-for-one-second ok $SIGN $SERVER $AKI
TO=20291231235959Z ca ca-expired "only valid from" $CA $CA_KU "$(ski ca)" $AKI
expect root leaf,ca-expired "only valid from"
expect root leaf "no trust anchor"
expect root ca,leaf "no trust anchor"
expect root self-signed-leaf "no trust anchor"
expect ca leaf "not self-signed"
leaf aki-mismatch "key identifiers do not match" $SIGN $SERVER \
  "authorityKeyIdentifier=DER:30168014$(key_id ca)"

# Same name and key as the root, but a different serial number.
cert root-reissued "/C=US/O=Example/CN=Root" root self root $CA $CA_KU "$(ski root)" $NO_AKI
expect root-reissued ca ok
expect root-reissued aki-issuer-and-serial "issuer and serial do not match"

# Same name and key identifier as the root, but a different key.
cert impostor "/C=US/O=Example/CN=Root" ca2 self ca2 $CA $CA_KU "$(ski root)" $NO_AKI
cert issued-by-impostor /CN=Leaf leaf impostor ca2 $SIGN $SERVER $AKI
expect root issued-by-impostor "signature verification failed"
expect root issued-by-impostor,impostor "key identifiers do not match"
expect impostor,root leaf,ca ok

cert issued-by-leaf /CN=Other leaf leaf leaf $SIGN $SERVER $AKI
expect root issued-by-leaf,leaf,ca "issuer is not a CA"
cert issued-by-self-signed-leaf /CN=Other leaf self-signed-leaf leaf $SIGN $SERVER $AKI
expect self-signed-leaf issued-by-self-signed-leaf "issuer is not a CA"

# ca has pathlen:0. A CA below it is only allowed as the target or if self-issued.
cert sub-ca /CN=Sub ca2 ca ca $CA $CA_KU "$(ski ca2)" $AKI
cert below-sub-ca /CN=Leaf leaf sub-ca ca2 $SIGN $SERVER $AKI
expect root sub-ca,ca ok
expect root below-sub-ca,sub-ca,ca "pathLenConstraint exceeded"
cert ca-rollover /CN=CA ca2 ca ca $CA $CA_KU "$(ski ca2)" $AKI
cert below-ca-rollover /CN=Leaf leaf ca-rollover ca2 $SIGN $SERVER $AKI
expect root below-ca-rollover,ca-rollover,ca ok
ca ca-path-len-1 ok $CA,pathlen:1 $CA_KU "$(ski ca)" $AKI
expect root below-sub-ca,sub-ca,ca-path-len-1 ok

ca ca-server-only ok $CA $CA_KU $SERVER "$(ski ca)" $AKI
expect root below-sub-ca,sub-ca,ca-server-only ok
expect root leaf,ca-server-only "purpose is not allowed"

# Dates from 2050 use GeneralizedTime. pqcert also reproduces the second one.
TO=20500101000000Z leaf leaf-until-2050 ok $SIGN $SERVER $AKI
FROM=20491231235959Z TO=20500101000000Z root generalized-time \
  "only valid from 2049-12-31T23:59:59Z to 2050-01-01" $CA $CA_KU "$(ski root)" $NO_AKI

# --- Found by fuzzing and formal verification ---

# anyExtendedKeyUsage with a padded arc, and an arc that wraps around to serverAuth.
leaf padded-oid "not canonical or too large" $SIGN extendedKeyUsage=DER:30070605551d258000 $AKI
leaf oversized-oid "not canonical or too large" $SIGN \
  extendedKeyUsage=DER:300e060c2b0601050507039080808001 $AKI
leaf san-padded-registered-id "not canonical or too large" $SIGN $SERVER $AKI \
  subjectAltName=DER:300688042a038004
leaf aki-issuer-not-directory-name "must be one non-empty directoryName" $SIGN $SERVER \
  "authorityKeyIdentifier=DER:301e8014$(key_id root)a103820161820101"
leaf proxy-cert-info "unsupported extension" $SIGN $SERVER $AKI \
  proxyCertInfo=DER:300c300a06082b06010505071501
ca ca-ip-delegation "unsupported extension" $CA $CA_KU "$(ski ca)" $AKI sbgp-ipAddrBlock=IPv4:10.0.0.0/8
ca ca-as-delegation "unsupported extension" $CA $CA_KU "$(ski ca)" $AKI sbgp-autonomousSysNum=AS:64496
expect root-with-aki root-with-aki,root-with-aki "more than once"
expect root sub-ca,ca-server-only ok
cert sub-ca-signing /CN=Sub ca2 ca ca $CA $CA_KU,digitalSignature "$(ski ca2)" $AKI
expect root sub-ca-signing,ca ok
expect root sub-ca-signing,ca-server-only "purpose is not allowed"
# A UUID OID and a UniversalString, which pqcert cannot decode, in an opaque value.
leaf other-name-opaque ok $SIGN $SERVER $AKI \
  subjectAltName=DER:302da02b06092b0601040181fd5903a01e301c06146983f09da7ebcfdee0c7a1a7b2c0948cc8f9d7761c0400000061
leaf aki-issuer-empty "must be one non-empty directoryName" $SIGN $SERVER \
  "authorityKeyIdentifier=DER:301f8014$(key_id root)a104a4023000820101"
# The issuer of an unsigned certificate (RFC 9925) is well-formed despite its empty value.
leaf aki-issuer-unsigned "issuer and serial do not match" $SIGN $SERVER \
  "authorityKeyIdentifier=DER:302f8014$(key_id root)a114a4123010310e300c06082b060105050719010c00820101"

# --- Certificate requests ---

# request <name> <subject> <key> <expected> <extension>...
request() {
  local name=$1 subject=$2 key=$3 expected=$4 args=()
  shift 4
  for ext in "$@"; do args+=(-addext "$ext"); done
  openssl req -new -config /dev/null -subj "$subject" -key "$key.key" "${args[@]}" \
    -sigopt deterministic:1 ${SIGOPT:+-sigopt "$SIGOPT"} -out "$name.csr"
  printf '%s\t%s\n' "$name" "$expected" >> requests.tsv
}

request leaf /CN=example.com leaf ok $SIGN $SERVER,clientAuth $SAN
request no-extensions /CN=Leaf leaf ok
request asks-for-ca /CN=Leaf leaf ok $CA $CA_KU
request no-names / leaf "needs a subject"
request other-name /CN=Leaf leaf "only DNS, IP" "subjectAltName=otherName:1.3.6.1.4.1.32473.3;UTF8:x"
request mldsa65 /CN=Leaf mldsa65 "id-ml-dsa-65 is not allowed"
SIGOPT=context-string:x request bad-signature /CN=Leaf leaf "signature verification failed"

rm mldsa65.key mlkem768.key ed25519.key ca2.key
