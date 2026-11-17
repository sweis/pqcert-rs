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
        sandbox.save("ca.key", "generate-key -");
        sandbox.save("ca.crt", "self-sign ca.key 180d ca CN=Root");
        sandbox.save("my.key", "generate-key -");
        sandbox.save("my.csr", "request my.key ca CN=a dns:a.example ip:::1");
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
fn defaults_to_a_path_length_of_zero() {
    let s = Sandbox::new("path-len");
    for (args, expected) in [
        ("self-sign ca.key 1d ca CN=a", None),
        ("request my.key ca CN=a", Some("0")),
        ("sign ca.key ca.crt 1d ca my.csr", Some("0")),
        ("sign ca.key ca.crt 1d ca:4 my.csr", Some("4")),
    ] {
        let report = s.run("inspect", &s.run(args, "").unwrap()).unwrap();
        let mut lines = report.lines().map(str::trim);
        let path_len = lines.find_map(|line| line.strip_prefix("path len  "));
        assert_eq!(path_len, expected, "{args}");
    }
}

#[test]
fn issues_and_verifies_a_chain() {
    let s = Sandbox::new("chain");
    let sub_ca = s.save("sub.crt", "sign ca.key ca.crt 90d ca my.csr");
    s.save("kem.key", "generate-key - ml-kem-1024");
    let public_key = s.save("kem.pub", "get-public-key kem.key");
    let sign = "sign-key my.key sub.crt 30d email-protection - CN=b email:a@b.example";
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
fn the_ca_chooses_the_usage() {
    let s = Sandbox::new("usage");
    s.save("a.crt", "sign ca.key ca.crt 1d server-auth,1.2.3 my.csr");
    let report = s.run("verify ca.crt a.crt --json", "").unwrap();
    for expected in [r#""ca": false"#, "dns:a.example", "ip:::1", "1.2.3"] {
        assert!(report.contains(expected), "{expected}");
    }
}

#[test]
fn a_renewed_root_verifies_existing_certificates() {
    let s = Sandbox::new("renewal");
    s.save("a.crt", "sign ca.key ca.crt 1d server-auth my.csr");
    s.save("renewed.crt", "self-sign ca.key 180d ca CN=Root");
    s.run("verify renewed.crt a.crt", "").unwrap();
}

#[test]
fn self_signed_end_entity() {
    let s = Sandbox::new("self");
    s.save(
        "my.crt",
        "self-sign my.key 1d server-auth CN=a dns:localhost",
    );
    s.run("verify my.crt my.crt", "").unwrap();
    assert!(s.run("verify ca.crt my.crt", "").is_err());
}

#[test]
fn rejects_bad_usage() {
    let s = Sandbox::new("errors");
    s.save("kem.key", "generate-key - ml-kem-1024");
    s.save("kem.pub", "get-public-key kem.key");
    s.save("my.pub", "get-public-key my.key");
    s.save("my.crt", "sign ca.key ca.crt 1d server-auth my.csr");
    s.save("sub.crt", "sign ca.key ca.crt 1d ca my.csr");
    s.save("root.csr", "request my.key ca CN=root");
    let cases = [
        ("generate-key - ml-dsa-65", "ml-dsa-87 or ml-kem-1024"),
        ("generate-key ca.key", "exists"),
        ("generate-key ml-kem-1024", "file name comes before"),
        ("sign ca.key ca.crt 181d ca my.csr", "at most 180 days"),
        ("request my.key 1.2.3,1.2.3 CN=a", "duplicate"),
        ("request my.key 2.5.29.37.0 CN=a", "anyExtended"),
        ("get-public-key ca.crt", "expected PEM label"),
        ("self-sign ca.key 1d ca", "missing <SUBJECT>"),
        ("self-sign", "90d  days"),
        ("self-sign ca.key 1d", "code-signing"),
        ("mtc sign", "Example: pqcert mtc sign"),
        ("self-sign ca.key 1d ca example.com", "KEY=value"),
        ("self-sign ca.key 60s ca CN=a", "30m  minutes"),
        ("self-sign ca.key 1d ca ", "invalid name"),
        ("self-sign ca.key 1d CN=a", "invalid value 'CN=a'"),
        ("self-sign ca.key 0m ca CN=a", "positive number"),
        ("self-sign ca.key 181d ca CN=a", "at most 180 days"),
        ("self-sign ca.key 259201m ca CN=a", "at most 180 days"),
        ("self-sign ca.key 1d ca:1 CN=a", "pathLen"),
        ("self-sign kem.key 1d server-auth CN=a", "cannot sign"),
        ("request kem.key server-auth CN=a", "cannot sign"),
        ("request my.key ca CN=a a.example", "expected dns:"),
        ("request my.key ca CN=a dns:a_b", "invalid DNS name"),
        ("request my.key time-stamping,1.2.3 CN=a", "only purpose"),
        ("sign ca.key ca.crt 1d my.csr", "invalid value 'my.csr'"),
        ("sign ca.key ca.crt 1d 2.5.29.37.0 my.csr", "anyExtended"),
        ("sign ca.key ca.crt 1d ca:5 my.csr", "from 0 to 4"),
        ("sign ca.key ca.crt 1d ca root.csr", "must differ"),
        ("sign ca.key ca.crt 1d ca kem.pub", "expected PEM label"),
        ("sign my.key ca.crt 1d ca my.csr", "does not match"),
        ("sign my.key my.crt 1h ca my.csr", "not a CA"),
        ("sign my.key sub.crt 1h ca root.csr", "may not issue CA"),
        ("sign my.key sub.crt 2d 1.2.3 root.csr", "only valid from"),
        ("sign - ca.crt 1d ca", "only one input"),
        ("sign-key ca.key ca.crt 1d ca my.pub CN=a", "possession"),
        ("sign-key ca.key ca.crt 1d ca kem.pub CN=a", "ML-DSA-87"),
        ("sign-key ca.key ca.crt 1d 1.2.3 kem.pub", "<SUBJECT>"),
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
    assert_eq!(s.run("generate-key new.key", "").unwrap(), "");
    let metadata = std::fs::metadata(s.0.join("new.key")).unwrap();
    assert_eq!(metadata.permissions().mode() & 0o777, 0o600);
}

#[test]
fn merkle_tree_certificates() {
    let s = Sandbox::new("mtc");
    s.save("mtc.key", "generate-key -");
    s.save("mtc.crt", "mtc ca mtc.key 180d 32473.1");
    s.run("mtc new-log mtc.crt log", "").unwrap();
    s.save("kem.key", "generate-key - ml-kem-1024");
    s.save("kem.pub", "get-public-key kem.key");

    // Concurrent issuers must get distinct indices.
    let sign = "mtc sign mtc.key mtc.crt log 1d server-auth my.csr";
    let certs: Vec<_> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..8).map(|_| scope.spawn(|| s.run(sign, ""))).collect();
        threads
            .into_iter()
            .map(|t| t.join().unwrap().unwrap())
            .collect()
    });
    let kem = "mtc sign-key mtc.key mtc.crt log 1d email-protection kem.pub CN=k";
    let kem = s.run(kem, "").unwrap();
    s.save("subtrees", "mtc landmark log");

    for cert in certs.iter().chain([&kem]) {
        s.run("verify mtc.crt", cert).unwrap();
        let compact = s.run("mtc compact log", cert).unwrap();
        let report = s.run("verify mtc.crt - subtrees", &compact).unwrap();
        assert!(report.contains("cnsa2  no: Merkle tree"));
        assert!(s.run("verify mtc.crt", &compact).is_err());
        assert!(s.run("verify ca.crt - subtrees", &compact).is_err());
    }
    let sub_ca = s.save("sub.crt", "mtc sign mtc.key mtc.crt log 1d ca my.csr");
    s.save("b.csr", "request ca.key server-auth CN=b");
    let leaf = s.save("b.crt", "sign my.key sub.crt 1h server-auth b.csr");
    let report = s.run("verify mtc.crt", &(leaf + &sub_ca)).unwrap();
    assert!(report.contains("cnsa2  no: Merkle tree"));

    s.save("renewed.crt", "mtc ca mtc.key 180d 32473.1");
    s.run("verify renewed.crt", &kem).unwrap();

    for (args, expected) in [
        ("mtc ca mtc.key 181d 32473.1", "at most 180 days"),
        ("mtc ca mtc.key 1d x", "invalid trust anchor ID"),
        ("mtc ca kem.key 1d 1.2", "must be ML-DSA-87"),
        ("mtc new-log mtc.crt log", "exists"),
        ("mtc new-log ca.crt other", "not a Merkle Tree CA"),
        ("mtc new-log mtc.crt other 0", "must not be zero"),
        ("mtc sign mtc.key mtc.crt none 1d ca my.csr", "none"),
        ("mtc sign ca.key ca.crt log 1d ca my.csr", "not a Merkle"),
        ("mtc compact log ca.crt", "not in this log"),
        ("sign mtc.key mtc.crt 1d ca my.csr", "must not sign"),
    ] {
        let error = s.run(args, "").unwrap_err();
        assert!(error.contains(expected), "{args}: {error}");
    }
}
