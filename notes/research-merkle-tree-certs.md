# Merkle Tree Certificates (MTC)

Research and decisions from November 2026. The code is in `src/mtc/`.

## Which draft

[draft-davidben-tls-merkle-tree-certs-09](https://www.ietf.org/archive/id/draft-davidben-tls-merkle-tree-certs-09.html)
(December 2025) was adopted by the PLANTS working group. The current version is
[draft-ietf-plants-merkle-tree-certs-08](https://datatracker.ietf.org/doc/draft-ietf-plants-merkle-tree-certs/)
(November 2026). The two are not compatible:

| | davidben-09 | plants-08 |
|---|---|---|
| OIDs | Experimental (`1.3.6.1.4.1.44363.47.*`) | Allocated by IANA |
| Issuer | One log, ID as UTF8String | CA ID as RELATIVE-OID, with a series of logs |
| Serial | Entry index | `(log_number << 48) \| index` |
| Signed message | `mtc-subtree/v1`, binary IDs | `subtree/v1`, tlog-compatible names, timestamp |
| MTCProof | 64-bit bounds | Entry extensions, 48-bit bounds, sorted cosignatures |
| Log entry | Full TBSCertificateLogEntry | Contents octets, plus the key algorithm |
| CA certificate | Not defined | Unsigned certificate (RFC 9925) with a critical extension |
| Test vectors | None | Appendix C |

## How it works

- The CA appends a `TBSCertificateLogEntry` to an append-only Merkle tree. The
  entry is the TBSCertificate without serial and signature algorithm, and with
  the public key replaced by its hash.
- A certificate is ordinary X.509 whose signature algorithm is `id-alg-mtcProof`
  (`1.3.6.1.5.5.7.6.67`). Its signature value holds an inclusion proof to a
  subtree and zero or more cosignatures over that subtree.
- A *standalone* certificate carries cosignatures, at least the CA's. A
  *landmark-relative* certificate carries none: the verifier already has the
  subtree hash.
- Only step (a)(1) of RFC 5280 section 6.1.3 changes. All other checks stay.

Sizes with an ML-DSA-87 subject key and a subtree of 1,024 entries (SHA-256):

| Certificate | Approximate DER size |
|---|---|
| Directly signed (today) | 7.6 KB |
| Standalone, CA cosignature only | 7.9 KB |
| Landmark-relative | 3.3 KB |

The size benefit comes only from landmark-relative certificates.

## Conflicts with CNSA 2.0

1. **Signature algorithm.** The CNSA 2.0 profile (section 6.1) requires
   `id-ml-dsa-87` in the signature fields. An MTC cannot satisfy this, even if
   every cosignature is ML-DSA-87. An unsigned CA certificate cannot either.
2. **Hash.** The profile (section 4) requires SHA-384 or SHA-512 for hashing
   outside ML-DSA. The draft only defines `id-pe-mtcCertificationAuthority-SHA256`
   and leaves other hashes to future documents. We found none. SHA-384 would need
   a private OID, and no other implementation would accept it.
3. **Security level.** Authenticity rests on collision resistance (draft section
   12.1), and entries have no unpredictable serial. SHA-256 collisions define
   NIST category 2 and SHA-384 collisions category 4. ML-DSA-87 is category 5.

MTCs can therefore use CNSA 2.0 keys and signatures, but should be reported as
outside the CNSA 2.0 certificate profile.

## Decisions

- **plants-08 with SHA-256**, for interoperability. `tree.rs` is generic over the
  hash so that SHA-384 can follow once it has an identifier.
- **Opt-in by trust anchor.** The CA extension is only accepted in an unsigned
  certificate, which can only be a trust anchor. A conventional root cannot
  bring its relying parties under SHA-256. `Certificate::is_cnsa2` is false for
  these certificates.
- **Profile relaxations.** Only the signature fields change, plus what the
  reference code omits: authorityKeyIdentifier in certificates, and
  subjectKeyIdentifier and cRLSign in the CA certificate. We still emit all three.
- **One entry per batch.** A standalone certificate proves a single-leaf subtree,
  so its inclusion proof is empty and issuance needs one signature.
- **Append, sync, then sign.** `Log::issue` validates first, calls back to store
  the entry, and only then signs. The CLI holds an exclusive file lock. A missing
  log is an error and is never created implicitly. A running checksum detects
  damaged or reordered entries, but not a rollback.
- **Landmarks expire with their last certificate.** This meets the draft's MUST
  rules without a clock and lets the log parser recompute every landmark line.
- **Self-issued certificates are rejected**, because they escape
  pathLenConstraint (section 12.9).
- **Trusted subtrees** use the line format of the reference code's policy file.
  Other policy lines are rejected because we could not enforce them.

Not implemented: checkpoints, consistency proofs, external cosigners and quorums,
extra revoked ranges, landmark and tile publishing, ACME, and TLS negotiation.
The whole log is read and rehashed on each command.

## Test material

- Draft Appendix C: accumulated vectors for trees up to 130 entries (SHA-256).
- [ietf-plants-wg/merkle-tree-certs](https://github.com/ietf-plants-wg/merkle-tree-certs)
  `demo/`: large proof vectors, and a Go generator and verifier that supports
  ML-DSA-87 cosigners, SHA-256 only, and both draft versions above.
  Its verifier accepted pqcert's standalone and landmark-relative certificates
  (checked by hand at 1419426), and both agree on `testdata/mtc/certificates.tsv`.
- OpenSSL 3.6 does not know these OIDs, so it cannot serve as a reference.

## References

- [draft-ietf-tls-trust-anchor-ids-07](https://datatracker.ietf.org/doc/draft-ietf-tls-trust-anchor-ids/)
- [RFC 9162](https://www.rfc-editor.org/rfc/rfc9162) (Merkle tree definition)
- [RFC 9925](https://www.rfc-editor.org/rfc/rfc9925) (unsigned certificates)
