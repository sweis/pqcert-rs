# pqcert-rs: CNSA 2.0 X.509 certificates

A small Rust library and CLI that creates and validates X.509 certificates and
certificate requests using only CNSA 2.0 algorithms. It also supports
[Merkle Tree Certificates](#merkle-tree-certificates), which need SHA-256.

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
pqcert generate-key ca.key
pqcert self-sign ca.key 180d ca "CN=Example Root,O=Example,C=US" > ca.crt

# Request a certificate
pqcert generate-key my.key
pqcert request my.key server-auth CN=example.com dns:example.com > my.csr

# Review the request and issue the certificate
pqcert inspect my.csr
pqcert sign ca.key ca.crt 90d server-auth my.csr > my.crt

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
| `generate-key KEY [ALGORITHM]` | Write a new private key to a new file with mode 0600. |
| `get-public-key KEY` | Print the public key. |
| `self-sign KEY DURATION USAGE SUBJECT [ALT_NAME...]` | Create a self-signed certificate. |
| `request KEY USAGE SUBJECT [ALT_NAME...]` | Create a PKCS #10 request. |
| `sign CA_KEY CA_CERT DURATION USAGE [REQUEST]` | Issue a certificate for a request. |
| `sign-key CA_KEY CA_CERT DURATION USAGE PUBLIC_KEY SUBJECT [ALT_NAME...]` | Issue a certificate for an ML-KEM public key. |
| `verify TRUSTED [CHAIN] [SUBTREES] [--at TIME] [--json]` | Validate a chain. Exits with 1 on failure. |
| `inspect [FILE] [--json]` | Show certificates, requests or public keys, and why they do not conform. Does not check certificate signatures. |

| Argument | Values |
|---|---|
| `ALGORITHM` | `ml-dsa-87` (default) or `ml-kem-1024` |
| `DURATION` | A number of minutes, hours or days, such as `30m`, `12h` or `90d`. At most `180d`. |
| `USAGE` | `ca:N` for a CA with up to N levels of CAs below it, from 0 to 4; `ca` for `ca:0`, or for a root in `self-sign`; or a comma-separated list of `server-auth`, `client-auth`, `code-signing`, `email-protection`, `time-stamping`, `ocsp-signing` or dotted OIDs |
| `SUBJECT` | An RFC 4514 distinguished name: `KEY=value` pairs separated by commas, such as `CN=example.com` or `"CN=Example Root,O=Example,C=US"` |
| `ALT_NAME` | `dns:NAME`, `ip:ADDRESS`, `email:ADDRESS` or `uri:URI` |

Inputs may be PEM or DER. `-` means stdin, which is the default for the last
argument of `sign`, `verify` and `inspect`. Output is PEM on stdout.
`generate-key -` writes the key to stdout.

`sign` copies the subject and alternative names from the request and nothing
else. The usage is always the one that the CA operator passes.

### Certificate lifetimes

pqcert never generates a certificate that is valid for more than 180 days. This
includes root CAs, and a certificate cannot outlast its issuer. To renew a root
that pqcert made, run `self-sign` again with the same key and subject:
certificates issued under the old one verify under the new one. `verify` accepts
longer-lived certificates made by other tools.

## Examples by certificate type

| Type | Key | Command | Usage | keyUsage |
|---|---|---|---|---|
| Root CA | ML-DSA-87 | `self-sign` | `ca` | keyCertSign, cRLSign |
| Intermediate CA | ML-DSA-87 | `sign` | `ca` or `ca:N` | keyCertSign, cRLSign |
| TLS server or client | ML-DSA-87 | `sign` | `server-auth`, `client-auth` | digitalSignature |
| Code signing | ML-DSA-87 | `sign` | `code-signing` | digitalSignature |
| S/MIME signing | ML-DSA-87 | `sign` | `email-protection` | digitalSignature |
| S/MIME encryption | ML-KEM-1024 | `sign-key` | `email-protection` | keyEncipherment |
| Time stamping | ML-DSA-87 | `sign` | `time-stamping` | digitalSignature |
| OCSP responder | ML-DSA-87 | `sign` | `ocsp-signing` | digitalSignature |
| Self-signed end entity | ML-DSA-87 | `self-sign` | any purpose | digitalSignature |

The examples build on each other. Run them in order in an empty directory.

### Root CA

```sh
pqcert generate-key root.key
pqcert self-sign root.key 180d ca "CN=Example Root,O=Example,C=US" > root.crt
```

### Intermediate CA

Here `ca` is short for `ca:0`: this CA can only issue end-entity certificates.
`ca:N` allows up to `N` levels of CAs below it. `N` is at most 4, and must be
smaller than the issuer's. The value in the request is ignored. A self-signed
root has no such limit, because the profile forbids it.

```sh
pqcert generate-key issuer.key
pqcert request issuer.key ca "CN=Example Issuing CA,O=Example,C=US" > issuer.csr
pqcert sign root.key root.crt 90d ca issuer.csr > issuer.crt
```

### TLS server

Chains list the target first, followed by its issuers.

```sh
pqcert generate-key server.key
pqcert request server.key server-auth CN=example.com \
  dns:example.com "dns:*.example.com" ip:192.0.2.1 > server.csr
pqcert sign issuer.key issuer.crt 30d server-auth server.csr > server.crt

cat server.crt issuer.crt > server-chain.pem
pqcert verify root.crt server-chain.pem
```

### TLS client, or a workload that is both client and server

```sh
pqcert generate-key client.key
pqcert request client.key client-auth CN=alice email:alice@example.com |
  pqcert sign issuer.key issuer.crt 7d client-auth > client.crt

pqcert generate-key workload.key
pqcert request workload.key server-auth,client-auth CN=payments \
  uri:spiffe://example.com/payments |
  pqcert sign issuer.key issuer.crt 12h server-auth,client-auth > workload.crt
```

### Code signing

```sh
pqcert generate-key code.key
pqcert request code.key code-signing "CN=Release Signing,O=Example,C=US" |
  pqcert sign issuer.key issuer.crt 30d code-signing > code.crt
```

### S/MIME signing and encryption

Signing uses an ML-DSA key and encryption uses an ML-KEM key. ML-KEM keys cannot
sign a request, so the CA certifies the public key directly and must establish
proof of possession some other way.

```sh
pqcert generate-key mail-sign.key
pqcert request mail-sign.key email-protection CN=Alice email:alice@example.com |
  pqcert sign issuer.key issuer.crt 60d email-protection > mail-sign.crt

pqcert generate-key mail-encrypt.key ml-kem-1024
pqcert get-public-key mail-encrypt.key > mail-encrypt.pub
pqcert sign-key issuer.key issuer.crt 60d email-protection mail-encrypt.pub \
  CN=Alice email:alice@example.com > mail-encrypt.crt
```

### Time stamping authority and OCSP responder

`time-stamping` cannot be combined with other purposes.

```sh
pqcert generate-key tsa.key
pqcert request tsa.key time-stamping "CN=Example TSA" |
  pqcert sign issuer.key issuer.crt 60d time-stamping > tsa.crt

pqcert generate-key ocsp.key
pqcert request ocsp.key ocsp-signing "CN=Example OCSP" |
  pqcert sign issuer.key issuer.crt 7d ocsp-signing > ocsp.crt
```

### Custom purpose

Any extended key usage can be given as a dotted OID.

```sh
pqcert generate-key device.key
pqcert request device.key 1.3.6.1.4.1.32473.1 CN=device-0042 |
  pqcert sign issuer.key issuer.crt 30d 1.3.6.1.4.1.32473.1 > device.crt
```

### Self-signed end entity

```sh
pqcert generate-key dev.key
pqcert self-sign dev.key 30d server-auth CN=localhost dns:localhost ip:127.0.0.1 > dev.crt
pqcert verify dev.crt dev.crt
```

## Merkle Tree Certificates

pqcert implements
[draft-ietf-plants-merkle-tree-certs-08](https://datatracker.ietf.org/doc/draft-ietf-plants-merkle-tree-certs/).
The CA appends each certificate to a log and proves inclusion instead of signing
the certificate. Keys and cosignatures are ML-DSA-87 or ML-KEM-1024, but these
certificates are **outside the CNSA 2.0 profile**: the tree uses SHA-256, the
only hash the draft defines. `verify` only accepts them if `TRUSTED` contains
their Merkle Tree CA.

| Command | Purpose |
|---|---|
| `mtc ca KEY DURATION ID` | Create or renew the unsigned CA certificate. |
| `mtc new-log CA_CERT LOG [NUMBER]` | Create an empty issuance log. |
| `mtc sign CA_KEY CA_CERT LOG DURATION USAGE [REQUEST]` | Log and issue a standalone certificate. |
| `mtc sign-key CA_KEY CA_CERT LOG DURATION USAGE PUBLIC_KEY SUBJECT [ALT_NAME...]` | The same for an ML-KEM public key. |
| `mtc landmark LOG` | Add a landmark and print the subtrees to trust. |
| `mtc compact LOG [CERT]` | Convert a certificate to its landmark-relative form. |

`ID` is an OID below your IANA Private Enterprise Number, without the
`1.3.6.1.4.1` prefix. 32473 is reserved for documentation.

```sh
pqcert generate-key mtc.key
pqcert mtc ca mtc.key 180d 32473.1 > mtc.crt
pqcert mtc new-log mtc.crt mtc.log

# A standalone certificate carries the CA's signature (about 7.5 KB)
pqcert mtc sign mtc.key mtc.crt mtc.log 7d server-auth server.csr > standalone.crt
pqcert verify mtc.crt standalone.crt

# A landmark-relative certificate carries no signature (about 3 KB), so the
# verifier needs the current subtree hashes
pqcert mtc landmark mtc.log > subtrees.txt
pqcert mtc compact mtc.log standalone.crt > compact.crt
pqcert verify mtc.crt compact.crt subtrees.txt
```

- Protect `subtrees.txt` like a trust anchor. Whoever can change it, or the log
  it comes from, can make verifiers accept any certificate from this CA.
- Never restore the log from an older copy or run two copies of it. If it is
  lost, start a new one with the next log number.
- Do not use the CA key for anything else.
- Identify these certificates by issuer and serial. The proof, and so the
  fingerprint, differs between the standalone and compact forms.
- Only the CA's cosignature is checked, so there is no transparency guarantee.
  External cosigners, checkpoints and log serving are not implemented.

## Library

See `src/lib.rs` for the library API. Use `default-features = false` to skip the
CLI's dependencies.

## What is checked

Parsing a certificate enforces canonical DER and
[draft-jenkins-cnsa2-pkix-profile-07](https://datatracker.ietf.org/doc/draft-jenkins-cnsa2-pkix-profile/)
sections 4, 6 and 7, plus the RFC 5280 rules for the fields it reads.
`verify` then checks name and key identifier chaining, signatures, validity,
`cA`, `pathLenConstraint`, and that a CA's extendedKeyUsage allows the target's.
A CA that may also sign other data and has no extendedKeyUsage counts as asking
for every purpose. Unknown extensions, otherName values and policy qualifiers
are opaque.

Not implemented:

- **Name and policy constraints.** Certificates with nameConstraints,
  policyConstraints, policyMappings or inhibitAnyPolicy are rejected. The
  profile requires relying parties to process them, so this is a compliance gap.
  Proxy certificates and IP address or AS number delegations are rejected too.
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
make fuzz TARGET=parse DURATION=60  # also: verify, chain, request, issue, name, mtc
make fuzz-differential              # check the chain corpus against OpenSSL 3.5+
make lean lean-conformance          # check the proofs, compare model and code
```

Fuzzing and the Lean targets are optional and do not run in CI.

Test vectors are described in [testdata/README.md](testdata/README.md), and the
formal model and its proofs in [lean/README.md](lean/README.md).
