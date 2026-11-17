#![no_main]
use std::collections::HashSet;
use std::sync::LazyLock;

use base64ct::{Base64, Encoding};
use libfuzzer_sys::fuzz_target;
use pqcert::mtc::{Log, TrustAnchorId, TrustedSubtree};
use pqcert::{Certificate, decode_blocks, verify_chain_with_subtrees};
use pqcert_fuzz::{NOW, tlv, use_der_mutator};
use sha2::{Digest, Sha256};

use_der_mutator!();

const VECTORS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../testdata/mtc");

struct Reference {
    ca: [Certificate; 1],
    subtrees: Vec<TrustedSubtree>,
    logged: HashSet<Vec<u8>>,
}

static REFERENCE: LazyLock<Reference> = LazyLock::new(|| {
    let read = |name: &str| std::fs::read(format!("{VECTORS}/{name}")).unwrap();
    let cases = String::from_utf8(read("certificates.tsv")).unwrap();
    let logged = cases.lines().map(|case| {
        let pem = read(&format!("{}.crt", case.split('\t').next().unwrap()));
        logged_fields(&decode_blocks(&pem).unwrap()[0].der)
    });
    Reference {
        ca: [Certificate::parse(&read("ca.crt")).unwrap()],
        subtrees: TrustedSubtree::parse_all(&read("subtrees.txt")).unwrap(),
        logged: logged.collect(),
    }
});

/// The TBSCertificate without its signature algorithm, which a proof does not cover.
fn logged_fields(der: &[u8]) -> Vec<u8> {
    let mut fields = tlv::parse_one(der).unwrap().children()[0].children();
    fields.remove(2);
    fields.iter().flat_map(|field| field.raw).copied().collect()
}

fuzz_target!(|data: &[u8]| {
    check_certificate(data);
    check_text(data);
});

/// Proofs are malleable, but only for contents that the CA logged.
fn check_certificate(data: &[u8]) {
    let Reference {
        ca,
        subtrees,
        logged,
    } = &*REFERENCE;
    if let Ok(cert) = Certificate::from_der(data)
        && verify_chain_with_subtrees(&[cert], ca, subtrees, NOW).is_ok()
    {
        assert!(data == ca[0].as_der() || logged.contains(&logged_fields(data)));
    }
}

/// Mutated logs would otherwise never get past the first changed entry.
fn fix_checksums(log: &[u8]) -> String {
    let log = String::from_utf8_lossy(log);
    let mut checksum = Sha256::digest(log.split('\n').next().unwrap());
    let fix = |line: &str| match line.split(' ').collect::<Vec<_>>()[..] {
        ["entry", entry, _] => {
            let bytes = Base64::decode_vec(entry).unwrap_or_default();
            let leaf = Sha256::digest([&[0], bytes.as_slice()].concat());
            checksum = Sha256::digest([checksum, leaf].concat());
            format!("entry {entry} {}\n", Base64::encode_string(&checksum))
        }
        _ => line.into(),
    };
    log.split_inclusive('\n').map(fix).collect()
}

fn check_text(data: &[u8]) {
    if let Ok(id) = TrustAnchorId::from_bytes(data) {
        assert_eq!(id.to_bytes(), data);
        assert_eq!(id.to_string().parse::<TrustAnchorId>().unwrap(), id);
        assert_eq!(
            TrustAnchorId::from_name(&id.to_name().unwrap()).unwrap(),
            id
        );
    }
    let mut subtrees = TrustedSubtree::parse_all(data).unwrap_or_default();
    if let Ok(mut log) = Log::read(fix_checksums(data).as_bytes()) {
        log.add_landmark(|_| Ok(())).unwrap();
        subtrees.extend(log.active_subtrees(0).unwrap());
    }
    for subtree in subtrees {
        let again = TrustedSubtree::parse_all(subtree.to_string().as_bytes()).unwrap();
        assert_eq!(again, [subtree]);
    }
}
