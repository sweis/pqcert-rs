.PHONY: all check test audit interop vectors fuzz fuzz-differential lean lean-conformance

# The fast loop
all: check test

check:
	cargo fmt --all -- --check
	cargo clippy --all-targets -- -D warnings
	cargo clippy --no-default-features --lib -- -D warnings

test:
	cargo test

# Requires `cargo install cargo-audit cargo-deny`
audit:
	cargo audit --deny warnings
	cargo audit --deny warnings --file fuzz/Cargo.lock
	cargo deny check

# Requires OpenSSL 3.5 or later
interop:
	cargo build
	scripts/interop.sh target/debug/pqcert

# Regenerate testdata/openssl. Requires OpenSSL 3.5 or later.
vectors:
	scripts/gen-vectors.sh testdata/openssl

# Requires nightly and `cargo install cargo-fuzz`. On stable, pass
# FUZZ="cargo fuzz run -s none". Targets: parse, verify, chain, request, issue, name, mtc.
FUZZ ?= cargo +nightly fuzz run
TARGET ?= parse
DURATION ?= 60
fuzz:
	scripts/seed-corpus.sh $(TARGET)
	RUSTC_WRAPPER="$(CURDIR)/fuzz/rustc-wrapper.sh" $(FUZZ) $(TARGET) -- \
		-dict=fuzz/$(if $(filter name issue,$(TARGET)),name,der).dict \
		-max_len=16384 -timeout=10 -max_total_time=$(DURATION)

# Compare the chains found by `make fuzz TARGET=chain` with OpenSSL 3.5 or later.
fuzz-differential:
	fuzz/differential.sh

# Optional, and not run in CI. Both Lean targets require elan.
# Check the proofs and the audit, then replay them in a fresh kernel.
lean:
	cd lean && lake build --wfail && lake env lean Audit.lean
	cd lean && lake env leanchecker --fresh Pqcert

# Compare the Lean model with the library. SEED selects the random cases.
SEED ?= 1
lean-conformance:
	cd lean && lake build conformance
	cargo run --release --example gen_lean_cases -- $(SEED) | lean/.lake/build/bin/conformance
