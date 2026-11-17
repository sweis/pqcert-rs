# Test vectors

All private keys here are public test keys. Never use them for anything else.

| Directory | Source | What the tests check |
|---|---|---|
| `rfc9881/` | [RFC 9881](https://www.rfc-editor.org/rfc/rfc9881) Appendix C | ML-DSA-87 key formats and certificate. Re-signing the TBSCertificate reproduces the RFC's bytes. ML-DSA-44 and ML-DSA-65 are rejected. |
| `rfc9935/` | [RFC 9935](https://www.rfc-editor.org/rfc/rfc9935) Appendix C | ML-KEM-1024 key formats and certificate. The signature verifies and is reproduced, but the certificate lacks the extendedKeyUsage that CNSA 2.0 requires. |
| `openssl/` | `scripts/gen-vectors.sh` | Positive and negative cases for the CNSA 2.0 profile, RFC 5280, DER and path validation. |
| `mtc/` | [ietf-plants-wg/merkle-tree-certs](https://github.com/ietf-plants-wg/merkle-tree-certs) `demo/` at 1419426 | Large inclusion proofs, reference encodings of log entries and a CA certificate, and certificates made by its generator (`scripts/gen-mtc-vectors.sh`, not deterministic) with expected results in `certificates.tsv`. The draft's Appendix C vectors are in `src/mtc/tree.rs`. |

`openssl/` is deterministic: `make vectors` regenerates it and `make interop`
checks that it is reproducible. pqcert reproduces `root`, `ca`, `leaf`, `kem`,
`self-signed-leaf`, `generalized-time` and `leaf.csr` byte for byte.

`openssl/certificates.tsv` has one case per line, to be verified at
2030-01-01T00:00:00Z:

1. Trust anchors (comma-separated names of `.crt` files)
2. Chain, starting from the target
3. `ok`, or part of the expected error message

`openssl/requests.tsv` has the name of a `.csr` file and the expected result.

Malformations that OpenSSL cannot produce, such as algorithm parameters,
HashML-DSA, unique identifiers and duplicate extensions, are built and signed
in `src/tests.rs`.
