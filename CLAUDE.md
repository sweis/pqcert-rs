# Post-Quantum Certificate Tool

Create a standalone Rust tool to create and validate x.509 certificates. It should only support CNSA 2.0 schemes. It should also support generating certificate signing requests.
Keep its features minimal for now and just get it to where we can generate self-signed certs or request signatures from CSRs. Also support consuming CSRs.

1. Use common libraries for underlying cryptographic implementations where possible. Keep this library to be minimal and easy to use and audit.
2. Try to make use of Rust language features, built-in libraries, and idioms.
2. Have a tight development loop and leave longer test runs to be more periodic when a tranche of work is done. Work fast first, then fix problems.
2. Focus on usability and create a very simple CLI tool. I like the CLI sematics of this repo: https://github.com/sweis/protoken-rs/
3. Follow best security practices across the board. Run standard dependency scanners. Support fuzzing.
4. Try to build a set of test vectors to verify correctness and compliance with specifications. Look for standard specs on post-quantum x.509 certificates.
5. OpenSSL 3.5+ supports them and can be used as a reference implementation.
6. After we have a stable and working library, I would like to explore doing some formal verfification of both generation and verification.
