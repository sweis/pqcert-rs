# Design notes

## Specifications

- [draft-jenkins-cnsa2-pkix-profile-07](https://datatracker.ietf.org/doc/draft-jenkins-cnsa2-pkix-profile/):
  the CNSA 2.0 certificate profile (in the RFC Editor queue; obsoletes RFC 8603)
- [draft-jenkins-cnsa2-cmc-profile-04](https://datatracker.ietf.org/doc/draft-jenkins-cnsa2-cmc-profile/)
  section 5.1: requests include keyUsage. We always send it but do not require it.
- [RFC 9881](https://www.rfc-editor.org/rfc/rfc9881) (ML-DSA) and
  [RFC 9935](https://www.rfc-editor.org/rfc/rfc9935) (ML-KEM): identifiers, key formats, examples
- [RFC 5280](https://www.rfc-editor.org/rfc/rfc5280), [RFC 2986](https://www.rfc-editor.org/rfc/rfc2986),
  [RFC 7093](https://www.rfc-editor.org/rfc/rfc7093), [RFC 7468](https://www.rfc-editor.org/rfc/rfc7468)

## Decisions

- **Parse, don't validate.** A `Certificate` always conforms to the profile, a
  `Request` always has a valid signature and names we can issue, and a `PublicKey` is always well formed.
- **Canonical DER.** Certificates, requests, public keys and known extension
  values must re-encode to the input bytes. The `der` crate otherwise sorts SETs,
  accepts explicit DEFAULT values and drops unknown keyUsage bits. Names can then
  be compared as values, which is stricter than RFC 5280 section 7.1.
- **Producers run the verifiers.** Every signature is verified before release,
  and every new certificate or request is parsed back through the same checks.
- **Hedged signing** with operating system randomness. The public API has no
  way to supply an RNG. Tests use an all-zero RNG, which is the deterministic
  variant of ML-DSA, to match reference vectors.
- **The CA decides usage.** Only names are copied from a request, and only DNS,
  IP, email and URI alternative names.
- **At most 180 days.** No generated certificate, CA or end entity, is valid for
  longer than six months. The library enforces this in one place (`encode_tbs` in
  `issue.rs`). It is an issuance policy, so verification does not apply it.
- **Bounded depth.** Every CA that we issue under another CA has a
  pathLenConstraint of at most 4, and the CLI defaults to 0. This is also an
  issuance policy. It only looks at the issuer, not at the CAs above it.
- **Positional CLI arguments.** Required inputs are positional and appear in the
  same order everywhere: keys, duration, usage, subject, alternative names.
  Flags are only for optional output and time settings.
- **Fail closed** on critical extensions and constraints we do not implement.
- **No SHA-1.** `x509-cert`'s builder depends on it, so `issue.rs` defines the
  TBSCertificate it encodes. `deny.toml` keeps non-CNSA algorithms out of the build.
- **Seeds only.** Keys are written in the `seed` format. The `both` format, which
  OpenSSL writes by default, is accepted after a consistency check.
- **ML-DSA keys with `t1 = 0`** are rejected to catch zeroed buffers. Other keys
  with a small `t1 * 2^13 mod q` are just as forgeable and are not detected.
- **Zeroization is best effort.** Seeds, expanded keys and file buffers are wiped
  on drop. Copies on the stack or in stdio buffers may remain.

Stricter than the specifications require: certificatePolicies must be
non-critical in self-signed CAs too; serial numbers must be positive; names may
only hold PrintableString, UTF8String or IA5String values without control
characters; clientAuth is treated as inconsistent with keyEncipherment;
authorityCertIssuer must be a single directoryName; email addresses must not have
a quoted local part; OID arcs must fit in 32 bits, which excludes `2.25` UUIDs.

Merkle Tree Certificates are covered in
[research-merkle-tree-certs.md](research-merkle-tree-certs.md).

## Third-party interoperability

The ML-DSA-87 and ML-KEM-1024 artifacts in
[IETF-Hackathon/pqc-certificates](https://github.com/IETF-Hackathon/pqc-certificates)
(r5, commit d6538dd) were checked once by hand. All `seed` and `both` keys in RFC
format loaded. Ten providers' trust anchors verified. Every other certificate
was rejected for a profile or DER violation, most often a missing keyUsage,
subjectKeyIdentifier or extendedKeyUsage. The hackathon does not target CNSA 2.0.

## Toward formal verification

The logic to verify is small and free of I/O, clocks and global state:

| Module | Property to prove |
|---|---|
| `encoding` | The verified message is exactly the encoded TBS field. Accepted DER is canonical. |
| `profile` | `check` accepts exactly the certificates that satisfy the profile's MUST rules. |
| `verify` | Acceptance implies RFC 5280 section 6.1 acceptance for the same path. |
| `issue` | `build` encodes the template, and its output passes `profile` and `verify`. |

`key.rs` is the only module that calls primitives, so a model can treat signing
and verification as parameters. `testdata/openssl/*.tsv` can serve as the
conformance suite that ties a model to the code.
