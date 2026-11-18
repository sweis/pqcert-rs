# Lean verification of pqcert

A Lean 4 model of certificate checking, path validation and issuance, declarative
specifications, proofs that the model meets them, and a differential test that compares
the model with the Rust code.

```sh
make lean               # check the proofs and the audit (about 1 minute)
make lean-conformance   # compare the model with the library (about 2 minutes)
```

Both are optional, are not run in CI, and need [elan](https://github.com/leanprover/elan).
The Lean version is pinned in `lean-toolchain`. There are no dependencies beyond Lean's
standard library.

## What is and is not verified

**The theorems are about a hand-written model, not the Rust source.** The model follows
`src/` function by function, with the same checks in the same order. The conformance
test ties the two together by testing, not proof. When you change `src/`, change the
model to match.

To review the claims, read `Pqcert/Types.lean`, `Pqcert/Spec/` and the statements below.
The specifications do not import the model, and they read the raw extension list rather
than the decoded `Extensions` struct.

Assumed, as the fields of `Primitives`, so that each theorem holds for any implementation:

- ML-DSA-87 signing and verification, public key validation and `key_id`. No theorem
  assumes unforgeability. Only the two issuance completeness theorems assume that
  signing works.
- `check_name`, `check_oid`, the DNS, email and URI syntax checks, and `names_are_similar`.
  The last is assumed to be reflexive.
- `TrustAnchorId::from_name`, `Proof::decode`, and `verify_proof` after it has checked that
  the certificate carries a proof. The theorems say where these are called, on what and
  with which trusted subtrees, not that a proof is sound.

Assumed in the shape of the model:

- DER. The model starts from the decoded certificate, with each known extension decoded
  or marked malformed. `tbsDer` is taken to be the encoding of the decoded fields, equal
  values to have equal encodings, INTEGERs to be minimal, and decoding our own output,
  including each extension value, to return the encoded fields or fail (`decodeOwn`). It
  fails over the size limit and for a template purpose with a non-canonical OID encoding.
- `Certificate::from_der` is the only constructor (`Certificate.Parsed`).

Next: `src/mtc/log.rs`, `tree.rs`, `proof.rs`, `subtree.rs` and `create_ca`. The issuance
theorems cover `self_sign` and `issue` only, not `Log::issue`.

Not covered: PEM, private key formats, `parse_name`, `Request::new`, the CLI, random
number generation and its failure, panics, timing and zeroization. Integers are natural
numbers, which matches the Rust arithmetic because it only compares, takes minima and
subtracts with saturation. From RFC 5280 section 6.1, revocation is not checked, and the
name and policy steps are covered only by showing that the extensions that drive them
are absent.

## Theorems

`Audit.lean` fails if any declaration in `Pqcert/` uses `sorry` or an axiom other than
`propext`, `Classical.choice` and `Quot.sound`, if its compiled code is not its
definition, or if a file is not imported or imports anything but `Pqcert/`. `make lean`
then replays every declaration, including Lean's own, in a fresh kernel.

| Theorem | Statement |
|---|---|
| `Certificate.fromX509_isOk_iff` | The parser accepts exactly the certificates that satisfy one of three profiles (`Cnsa2`, the CNSA 2.0 MUST rules; `MtcCertificate`; `MtcAuthority`), the listed RFC 5280 rules (`Rfc5280Fields`) and the listed stricter rules (`LocalRules`). |
| `Certificate.Parsed.isCnsa2_iff`, `cnsa2` | `is_cnsa2` holds exactly for conventional certificates, and they satisfy `Cnsa2`, taking "self-signed" to be what the certificate claims. |
| `verifyChain_sound` | An accepted chain has 1 to 8 distinct certificates and presents a path from the returned trusted anchor that satisfies `Rfc5280Path` and `LocalPathRules`, for any reflexive name comparison. Links below a Merkle Tree CA have a proof accepted for the caller's subtrees, and all others a valid signature. If a CA limits purposes, the target's are among them, and a target that lists none can sign only certificates and CRLs. The anchor's pathLenConstraint applies. |
| `verifyChain_complete` | The converse, when names are compared exactly. |
| `path_nodup`, `issuers_are_cas` | No certificate repeats, and every issuer, including the anchor, is a CA. |
| `anchor_conforms` | The anchor is a Merkle Tree CA, or is really self-signed and meets section 7.1 if it is a CA. |
| `path_has_no_mtcCa`, `conventional_path` | A Merkle Tree CA can only be the anchor. Below any other anchor, every certificate is conventional and every link is an ML-DSA-87 signature. |
| `path_conforms` | Conventional certificates in the path satisfy `Cnsa2` with "self-signed" read literally, apart from gap 1. |
| `selfSign_sound`, `issue_sound` | The output is conventional, conforms, says exactly what the template says (`Reflects`), lasts at most 180 days and verifies under its issuer. An issued certificate also lies within the issuer's validity and purposes, is not self-issued, has a pathLenConstraint of at most 4 and below the issuer's if it is a CA, and was not signed by a Merkle Tree CA. |
| `selfSign_complete` | Every `Issuable` template with a subject name and no pathLenConstraint is self-signed, if signing works and the DER layer accepts the `Intended` certificate. |
| `issue_complete` | Likewise for every `Issuable` template that the issuer permits (key, CA role, `PathLenAllowed`, name, validity, purposes). |
| `verifyChain_selfSign`, `verifyChain_issue` | The output verifies as its own anchor, or under a root, throughout its validity. |
| `issue_extends_path` | The output extends any valid path to its issuer, if the CAs above leave room. |
| `Request.fromCertReq_eq_ok_iff` | The parser accepts exactly the requests that are signed by their own valid ML-DSA-87 key and hold only valid names, and returns the requested names (`ValidRequest`). |

## Known gaps

1. **Self-signed is judged by key identifiers.** A self-signed CA whose
   authorityKeyIdentifier differs from its subjectKeyIdentifier may carry a
   pathLenConstraint, which section 7.1 forbids.
2. **Name and policy processing is missing.** Certificates with nameConstraints,
   policyMappings, policyConstraints or inhibitAnyPolicy are rejected. Section 7.2 requires
   relying parties to process the last three.
3. **The decoder is stricter than DER.** It rejects OID arcs over 32 bits (such as 2.25
   UUIDs), x400Address names, a pathLenConstraint above 255 and Merkle Tree CA serial
   bounds over 64 bits (`LocalRules.wellFormed`).
4. **Asymmetries.** The RFC 3161 rules for timeStamping, and distinct purposes, are
   enforced when issuing only.

The first proofs also showed that repeated certificates were accepted, that a CA's
extendedKeyUsage did not bind a target without one, and that `issue` did not bound a new
CA's pathLenConstraint. All three are fixed.

## Layout

| Path | Contents |
|---|---|
| `Pqcert/Basic.lean`, `Types.lean` | Errors, parsed X.509 types, input types, primitives |
| `Pqcert/Model/` | The executable model. Each definition names the Rust item it models. |
| `Pqcert/Spec/` | The specifications |
| `Pqcert/Proofs/` | The theorems |
| `Conformance/` | The differential test runner |

## The differential test

`examples/gen_lean_cases` writes one case per line: an operation, its inputs in the
model's terms, and what the library returned. The runner replays each case and fails on
any difference in the result, the error variant or the error's rule text. It prints a
count for each outcome. Use `make lean-conformance SEED=7` for other random cases.

The cases are the stored vectors; every single and paired mutation of ten kinds of
certificate; all key usage and purpose combinations; all pathLenConstraint and
self-issuance patterns for up to four intermediates; similar names, key identifiers and
signatures; landmark-relative proofs; random hierarchies, templates and
requests; and both sides of each limit. The generator builds and signs certificates
without pqcert. Answers for the primitives come from its own tables or from the `der`,
`x509-cert`, `ml-dsa`, `ml-kem` and `sha2` crates. It builds and checks single-leaf Merkle tree proofs itself, and
takes the answer for larger ones from `testdata/mtc/certificates.tsv`.

A run has 454,602 cases. To check that the test can fail, small bugs were planted in `src/`
one at a time: removed, weakened and reordered checks, off-by-one limits, and altered
output. The generated cases caught all 103 tried on the current code. Before Merkle Tree
Certificates were added, they caught 137 of 139, and the other two did not change behavior.
