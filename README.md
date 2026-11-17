# pqcert-rs: CNSA 2.0 X.509 certificates

A small Rust library and CLI that creates and validates X.509 certificates and
certificate requests using only CNSA 2.0 algorithms.

**Warning**: This code is experimental and not ready for production. It is
mostly AI generated and has not had human review.

| Algorithm | Use | Standards | Private key | Public key | Signature |
|---|---|---|---|---|---|
| `ml-dsa-87` | All signatures; subject keys | FIPS 204, RFC 9881 | 32 (seed) | 2,592 | 4,627 |
| `ml-kem-1024` | End-entity subject keys | FIPS 203, RFC 9935 | 64 (seed) | 1,568 | n/a |

Sizes are in bytes. SHA-384 is used for key identifiers and fingerprints. The
CNSA 2.0 certificate profile does not allow LMS or XMSS in certificates.

## Install

```sh
cargo install --path .
```

## Quick start

```sh
# Create a root CA
pqcert generate-key -o ca.key
pqcert self-sign ca.key 10y --subject "CN=Example Root,O=Example,C=US" --ca > ca.crt

# Request a certificate
pqcert generate-key -o my.key
pqcert request my.key --subject CN=example.com --dns example.com > my.csr

# Review the request and issue the certificate
pqcert inspect my.csr
pqcert sign ca.key ca.crt 90d my.csr --eku server-auth > my.crt

# Verify it
pqcert verify ca.crt my.crt
```

```
OK
                 type  certificate
              subject  CN=example.com
               issuer  CN=Example Root,O=Example,C=US
               serial  64ec2c2722fd13769b191e4fadcb59414429e47c
           not before  2026-11-17T19:06:14Z
            not after  2027-02-15T19:06:13Z
        key algorithm  id-ml-dsa-87
  signature algorithm  id-ml-dsa-87
                   ca  false
            key usage  DigitalSignature
   extended key usage  id-kp-serverAuth
            alt names  dns:example.com
       subject key id  7f255dbd5bcde57dac9944012a2a7a789468a4da
     authority key id  331e19560b577a57eede8a77cd3170e68c5df420
               sha384  cc7181f797ce39e110ec14d8ed1f59e2cdd5ecd4ab16...
                cnsa2  ok
         trust anchor  CN=Example Root,O=Example,C=US
```

## Usage

| Command | Purpose |
|---|---|
| `generate-key [-a ALG] [-o FILE]` | Generate a private key. `-o` creates the file with mode 0600. |
| `get-public-key KEY` | Print the public key. |
| `self-sign KEY DURATION` | Create a self-signed certificate. |
| `request KEY` | Create a PKCS #10 request. |
| `sign CA_KEY CA_CERT DURATION [REQUEST]` | Issue a certificate. |
| `verify TRUSTED [CHAIN] [--at TIME] [--json]` | Validate a chain. Exits with 1 on failure. |
| `inspect [FILE] [--json]` | Show certificates, requests or public keys, and why they do not conform. Does not check certificate signatures. |

Inputs may be PEM or DER. `-` means stdin, which is the default for the last
argument of `sign`, `verify` and `inspect`. Output is PEM on stdout.

`self-sign`, `request` and `sign` take these options:

- Subject: `--subject`, and repeatable `--dns`, `--ip`, `--email`, `--uri`
- Usage: `--ca [--path-len N]`, or repeatable `--eku` with `server-auth`,
  `client-auth`, `code-signing`, `email-protection`, `time-stamping`,
  `ocsp-signing` or a dotted OID

`sign` copies the subject and alternative names from the request, unless any
subject option is given, in which case it uses only the options. It never copies
anything else: the CA operator must pass `--ca` or `--eku`.

```sh
# Self-signed end-entity certificate
pqcert self-sign my.key 30d --subject CN=localhost --dns localhost --eku server-auth > self.crt
pqcert verify self.crt self.crt

# Intermediate CA. Chains list the target first.
pqcert generate-key -o sub.key
pqcert request sub.key --subject "CN=Example CA" --ca |
  pqcert sign ca.key ca.crt 1y --ca --path-len 0 > sub.crt
pqcert sign sub.key sub.crt 90d my.csr --eku server-auth | cat - sub.crt | pqcert verify ca.crt

# ML-KEM keys cannot sign a request, so the CA certifies the public key directly
# and must establish proof of possession some other way.
pqcert generate-key -a ml-kem-1024 -o kem.key
pqcert get-public-key kem.key |
  pqcert sign ca.key ca.crt 90d --email a@example.com --eku email-protection > kem.crt
```

See `src/lib.rs` for the library API. Use `default-features = false` to skip the
CLI's dependencies.

## What is checked

Parsing a certificate enforces canonical DER and
[draft-jenkins-cnsa2-pkix-profile-07](https://datatracker.ietf.org/doc/draft-jenkins-cnsa2-pkix-profile/)
sections 4, 6 and 7, plus the RFC 5280 rules for the fields it reads.
`verify` then checks name and key identifier chaining, signatures, validity,
`cA`, `pathLenConstraint`, and that a CA's extendedKeyUsage allows the target's.

Not implemented:

- **Name and policy constraints.** Certificates with nameConstraints,
  policyConstraints, policyMappings or inhibitAnyPolicy are rejected. The
  profile requires relying parties to process them, so this is a compliance gap.
- **Revocation.** CRLs and OCSP are neither generated nor checked.
- **Application checks.** `verify` does not match host names or require a purpose.
- **Path building.** Chains must be in order, and trust anchors must be self-signed.
- **Encrypted private keys**, and keys in the `expandedKey` format (no seed).

See [notes/design.md](notes/design.md) for the reasoning and references.

## Development

```sh
make          # rustfmt, clippy and tests (a few seconds)
make interop  # cross-check with OpenSSL 3.5+, including a mutual TLS handshake
make audit    # cargo audit and cargo deny
make fuzz TARGET=parse DURATION=60   # also: verify, request, issue
```

Test vectors are described in [testdata/README.md](testdata/README.md).
