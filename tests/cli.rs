//! End-to-end tests of the command-line tool.

#![cfg(feature = "cli")]
#![allow(clippy::unwrap_used, clippy::panic)]

use std::io::Write as _;
use std::path::PathBuf;
use std::process::{Command, Stdio};

/// A scratch directory in which to run the tool.
struct Sandbox(PathBuf);

impl Sandbox {
    /// Starts with a root CA (ca.key, ca.crt) and a request (my.key, my.csr).
    fn new(name: &str) -> Self {
        let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(name);
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let sandbox = Self(dir);
        sandbox.save("ca.key", "generate-key");
        sandbox.save("ca.crt", "self-sign ca.key 10y --subject CN=Root --ca");
        sandbox.save("my.key", "generate-key");
        sandbox.save(
            "my.csr",
            "request my.key --subject CN=a --dns a.example --ca",
        );
        sandbox
    }

    /// Returns stdout on success and stderr on failure.
    fn run(&self, args: &str, stdin: &str) -> Result<String, String> {
        let mut child = Command::new(env!("CARGO_BIN_EXE_pqcert"))
            .args(args.split(' '))
            .current_dir(&self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        // The tool may exit without reading its input.
        let _ = child.stdin.take().unwrap().write_all(stdin.as_bytes());
        let output = child.wait_with_output().unwrap();
        match output.status.code() {
            Some(0) => Ok(String::from_utf8(output.stdout).unwrap()),
            Some(1 | 2) => Err(String::from_utf8(output.stderr).unwrap()),
            other => panic!("{args}: exit status {other:?}"),
        }
    }

    fn save(&self, file: &str, args: &str) -> String {
        let output = self.run(args, "").unwrap();
        std::fs::write(self.0.join(file), &output).unwrap();
        output
    }
}

#[test]
fn issues_and_verifies_a_chain() {
    let s = Sandbox::new("chain");
    let sub_ca = s.save("sub.crt", "sign ca.key ca.crt 1y my.csr --ca --path-len 0");
    s.save("kem.key", "generate-key -a ml-kem-1024");
    let public_key = s.save("kem.pub", "get-public-key kem.key");
    let sign = "sign my.key sub.crt 90d --email a@b.example --eku email-protection";
    let leaf = s.run(sign, &public_key).unwrap();

    let report = s.run("verify ca.crt", &(leaf.clone() + &sub_ca)).unwrap();
    assert!(report.starts_with("OK\n") && report.contains("email:a@b.example"));
    assert!(s.run("verify ca.crt", &leaf).is_err());
    let late = "verify ca.crt - --at 2099-01-01T00:00:00Z";
    assert!(
        s.run(late, &sub_ca)
            .unwrap_err()
            .contains("only valid from")
    );
}

#[test]
fn the_ca_chooses_the_usage_and_may_replace_the_subject() {
    let s = Sandbox::new("usage");
    s.save("a.crt", "sign ca.key ca.crt 1d my.csr --eku server-auth");
    let report = s.run("verify ca.crt a.crt --json", "").unwrap();
    assert!(report.contains(r#""ca": false"#) && report.contains("dns:a.example"));

    s.save("b.crt", "sign ca.key ca.crt 1d my.csr --eku 1.2.3 --ip ::1");
    let report = s.run("verify ca.crt b.crt --json", "").unwrap();
    assert!(report.contains(r#""subject": """#) && !report.contains("a.example"));

    let nameless = include_str!("../testdata/openssl/no-names.csr");
    let sign = "sign ca.key ca.crt 1d --eku server-auth";
    assert!(s.run(sign, nameless).is_err());
    s.run(&format!("{sign} --dns b.example"), nameless).unwrap();
}

#[test]
fn self_signed_end_entity() {
    let s = Sandbox::new("self");
    let args = "self-sign my.key 1d --subject CN=a --dns localhost --eku server-auth";
    s.save("my.crt", args);
    s.run("verify my.crt my.crt", "").unwrap();
    assert!(s.run("verify ca.crt my.crt", "").is_err());
}

#[test]
fn rejects_bad_usage() {
    let s = Sandbox::new("errors");
    s.save("kem.key", "generate-key -a ml-kem-1024");
    s.save("kem.pub", "get-public-key kem.key");
    s.save("my.pub", "get-public-key my.key");
    s.save("my.crt", "sign ca.key ca.crt 1d my.csr --eku server-auth");
    s.save("sub.crt", "sign ca.key ca.crt 1d my.csr --ca --path-len 0");
    let cases = [
        ("generate-key -a ml-dsa-65", "ml-dsa-87 or ml-kem-1024"),
        ("generate-key -o ca.key", "exists"),
        ("get-public-key ca.crt", "expected PEM label"),
        ("self-sign ca.key 1d --ca", "--subject is required"),
        ("self-sign ca.key 1d --subject CN=a", "--ca or --eku"),
        ("self-sign ca.key 0s --subject CN=a --ca", "positive number"),
        ("self-sign ca.key 9999y --subject CN=a --ca", "year 9999"),
        (
            "self-sign ca.key 1d --subject CN=a --ca --path-len 1",
            "pathLen",
        ),
        (
            "self-sign kem.key 1d --subject CN=a --eku server-auth",
            "cannot sign",
        ),
        ("request kem.key --subject CN=a", "cannot sign"),
        ("request my.key", "subject is required"),
        ("request my.key --dns a_b", "invalid DNS name"),
        ("sign ca.key ca.crt 1d my.csr", "--ca or --eku"),
        (
            "sign ca.key ca.crt 1d my.csr --ca --eku server-auth",
            "cannot be used",
        ),
        (
            "sign ca.key ca.crt 1d my.csr --eku 2.5.29.37.0",
            "anyExtendedKeyUsage",
        ),
        ("sign ca.key ca.crt 11y my.csr --ca", "beyond the issuer's"),
        (
            "sign ca.key ca.crt 1d my.csr --ca --subject CN=Root",
            "must differ",
        ),
        ("sign my.key ca.crt 1d my.csr --ca", "does not match"),
        ("sign my.key my.crt 1h my.csr --ca", "not a CA"),
        (
            "sign my.key sub.crt 1h my.csr --ca --subject CN=b",
            "may not issue CA",
        ),
        (
            "sign ca.key ca.crt 1d my.pub --ca --subject CN=a",
            "prove possession",
        ),
        (
            "sign ca.key ca.crt 1d kem.pub --eku server-auth",
            "subject is required",
        ),
        (
            "sign ca.key ca.crt 1d kem.pub --ca --subject CN=a",
            "must be ML-DSA-87",
        ),
        (
            "sign ca.key ca.crt 1d my.csr --ca --subject CN=root",
            "must differ",
        ),
        (
            "sign ca.key ca.crt 1d my.csr --eku server-auth --subject=",
            "empty subject",
        ),
        (
            "request my.key --dns a --eku time-stamping --eku 1.2.3",
            "only purpose",
        ),
        ("sign - ca.crt 1d --ca", "only one input"),
        ("verify -", "only one input"),
        ("verify missing.crt my.crt", "missing.crt"),
        ("inspect ca.key", "not a certificate"),
    ];
    for (args, expected) in cases {
        let error = s.run(args, "").unwrap_err();
        assert!(error.contains(expected), "{args}: {error}");
    }
}

#[test]
fn inspect_explains_nonconforming_input() {
    let s = Sandbox::new("inspect");
    let report = s
        .run("inspect", include_str!("../testdata/rfc9881/ml-dsa-65.crt"))
        .unwrap();
    assert!(report.contains("LAMPS WG") && report.contains("not allowed by CNSA 2.0"));
    assert!(s.run("inspect my.csr", "").unwrap().contains("cnsa2  ok"));
}

#[cfg(unix)]
#[test]
fn key_files_are_private() {
    use std::os::unix::fs::PermissionsExt as _;
    let s = Sandbox::new("permissions");
    assert_eq!(s.run("generate-key -o new.key", "").unwrap(), "");
    let metadata = std::fs::metadata(s.0.join("new.key")).unwrap();
    assert_eq!(metadata.permissions().mode() & 0o777, 0o600);
}
