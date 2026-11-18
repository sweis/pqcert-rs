---
name: verify
description: Verify pqcert changes by driving the CLI end to end and cross-checking with OpenSSL 3.5+.
---

# Verifying pqcert

The surface is the `pqcert` CLI. `cargo build` puts it at `target/debug/pqcert`.

1. Run the `sh` blocks of README.md in a scratch directory. Each `verify` must print `OK`.
2. Run `make interop`, which drives the CLI against OpenSSL, including a TLS handshake.
3. Probe failures. Each must exit with 1 or 2 and a clear error:
   - Flip a byte in a DER certificate or request.
   - Subject `'CN=a\'` or `''`, alternative name `uri:https://` or `example.com`.
   - Missing arguments: the output must list the accepted values.
   - Duration `90`, `60s` or `181d`, and a duration that outlasts the CA.
   - `sign` a request for the CA's own name in different case.
   - Random bytes, empty input and input over 1 MiB to `inspect`.
   - RSA, ML-DSA-65, ML-KEM-768, encrypted and `priv-only` keys from OpenSSL.
4. Merkle tree flow: issue several certificates with `mtc sign`, some in parallel, across two
   landmarks. Compact ones verify only with the subtrees file. Truncate the log: it must be refused.
5. `inspect` a request whose subject has escape sequences. They must be printed escaped.

On stable Rust, fuzz with `make fuzz FUZZ="cargo fuzz run -s none"`.
After changing a check or an error message in `src/`, update `lean/` and run `make lean lean-conformance`.
