.PHONY: all check test audit interop vectors fuzz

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
# FUZZ="cargo fuzz run -s none". Targets: parse, verify, request, issue.
FUZZ ?= cargo +nightly fuzz run
TARGET ?= parse
DURATION ?= 60
fuzz:
	scripts/seed-corpus.sh fuzz/corpus/$(TARGET)
	$(FUZZ) $(TARGET) -- -max_len=16384 -max_total_time=$(DURATION)
