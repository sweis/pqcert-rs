//! Emits differential-test cases for the Lean model in `lean/`.
//!
//! Each line holds an operation, its inputs, and what this library returned.
//! `make lean-conformance` replays the lines through the model. The inputs are a
//! function of the seed, which is the only argument.

#![allow(
    clippy::unwrap_used,
    clippy::panic,
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects
)]

mod builder;
mod mtc;
mod render;

use std::io::{BufWriter, Write};

use der::asn1::ObjectIdentifier;
use der::{Decode, Encode};
use pqcert::mtc::TrustedSubtree;
use pqcert::{
    AltName, Certificate, MAX_LIFETIME_DAYS, PublicKey, Request, Subject, Template, Usage,
    decode_blocks,
};
use x509_cert::name::Name;

use builder::*;
use mtc::{FLAWS, Flaw, MIN_SERIAL, trusted_subtree};

/// 2030-01-01T00:00:00Z, as in `testdata/README.md`.
const NOW: u64 = 1_893_456_000;
const DAY: u64 = 86_400;
const MAX_TIME: u64 = 253_402_300_799;

/// SplitMix64
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        ((z ^ (z >> 31)) % n as u64) as usize
    }

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<T: Clone>(&mut self, items: &[T]) -> T {
        items[self.below(items.len())].clone()
    }

    fn subset<T: Clone>(&mut self, items: &[T], percent: usize) -> Vec<T> {
        let kept = items.iter().filter(|_| self.chance(percent));
        kept.cloned().collect()
    }
}

// --- Running the library ---

struct Cases {
    out: BufWriter<std::io::StdoutLock<'static>>,
    render: render::Renderer,
    count: usize,
}

impl Cases {
    fn emit(&mut self, fields: &[&str]) {
        writeln!(self.out, "{}", fields.join("\t")).unwrap();
        self.count += 1;
    }

    fn profile(&mut self, der: &[u8]) {
        let result = render::result(&Certificate::from_der(der), render::certificate);
        let cert = self.render.x509(der, &[]);
        self.emit(&["profile", &cert, &result]);
    }

    fn verify(&mut self, chain: &[Der], anchors: &[Der], now: u64) {
        self.verify_with(chain, anchors, now, &[], None);
    }

    /// `stored` is the answer for a vector whose proof `mtc.rs` cannot check.
    fn verify_with(
        &mut self,
        chain: &[Der],
        anchors: &[Der],
        now: u64,
        subtrees: &[String],
        stored: Option<&pqcert::Result<()>>,
    ) {
        let parse = |certs: &[Der]| -> pqcert::Result<Vec<_>> {
            certs.iter().map(|c| Certificate::from_der(c)).collect()
        };
        let result = parse(chain).and_then(|chain| {
            let anchors = parse(anchors)?;
            let trusted = TrustedSubtree::parse_all(subtrees.join("\n").as_bytes()).unwrap();
            let anchor = match trusted.as_slice() {
                [] => pqcert::verify_chain(&chain, &anchors, now)?,
                trusted => pqcert::verify_chain_with_subtrees(&chain, &anchors, trusted, now)?,
            };
            Ok(anchors.iter().position(|a| std::ptr::eq(a, anchor)))
        });
        let mut keys: Vec<_> = (chain.iter().chain(anchors))
            .map(|c| render::subject_key(c))
            .collect();
        keys.sort();
        keys.dedup();
        let certificates: &Vec<_> = &chain.iter().chain(anchors).collect();
        let context = render::Context {
            certificates,
            subtrees,
            stored,
        };
        let mut x509 = |c: &Der| self.render.x509_in(c, &keys, &context);
        let chain = render::list(" ", chain, &mut x509);
        let anchors = render::list(" ", anchors, &mut x509);
        let result = render::result(&result, |index| index.unwrap().to_string());
        let subtrees = render::list(",", subtrees, |line| render::digest(line.as_bytes()));
        let now = now.to_string();
        self.emit(&["verify", &now, &chain, &anchors, &subtrees, &result]);
    }

    /// `issuer` is the CA certificate and whether its subject is similar to the template's.
    fn create(&mut self, signer: usize, issuer: Option<(&Der, bool)>, key: usize, t: &Template) {
        let (signer_key, spki) = (&KEYS[signer], &KEYS[key].spki);
        let result = match issuer {
            None => pqcert::self_sign(&signer_key.private, t),
            Some((issuer, _)) => Certificate::from_der(issuer).and_then(|issuer| {
                let key = PublicKey::from_der(spki).unwrap();
                pqcert::issue(&signer_key.private, &issuer, &key, t)
            }),
        };
        let keys: Vec<_> = (0..DSA_KEYS).map(|i| key_bytes(i).to_vec()).collect();
        let result = render::result(&result, |cert| self.render.x509(cert.as_der(), &keys));
        let (key_id, template) = (render::key_id(key_bytes(key)), render::template(t));
        // Templates are far from MAX_DER_LEN, on one side or the other.
        let decodes = match &t.usage {
            _ if t.subject.alt_names.len() > 100 => "Encoding",
            Usage::EndEntity { purposes }
                if purposes.iter().any(|p| p.as_bytes() == PADDED_OID) =>
            {
                "Profile:object_identifier_is_not_canonical_or_too_large"
            }
            _ => "ok",
        };
        let signer = render::spki(&signer_key.spki);
        match issuer {
            None => self.emit(&["self_sign", &signer, &key_id, &template, decodes, &result]),
            Some((issuer, similar)) => {
                let (issuer, key) = (self.render.x509(issuer, &[]), render::spki(spki));
                let similar = if similar { "1" } else { "0" };
                self.emit(&[
                    "issue", &signer, &issuer, &key, &key_id, &template, similar, decodes, &result,
                ]);
            }
        }
    }

    fn request(&mut self, der: &[u8]) {
        let result = render::result(&Request::from_der(der), render::request);
        let req = self.render.cert_req(der);
        self.emit(&["request", &req, &result]);
    }
}

// --- Stored vectors ---

fn vectors(cases: &mut Cases) {
    let dir = format!("{}/testdata", env!("CARGO_MANIFEST_DIR"));
    let load = |path: &str| {
        let blocks = decode_blocks(&std::fs::read(path).unwrap()).unwrap();
        blocks[0].der.to_vec()
    };
    let rows = |name: &str| std::fs::read_to_string(format!("{dir}/openssl/{name}")).unwrap();
    for row in rows("certificates.tsv").lines() {
        let load_all = |names: &str| -> Vec<_> {
            let path = |name| format!("{dir}/openssl/{name}.crt");
            names.split(',').map(|name| load(&path(name))).collect()
        };
        let fields: Vec<_> = row.split('\t').collect();
        cases.verify(&load_all(fields[1]), &load_all(fields[0]), NOW);
    }
    for row in rows("requests.tsv").lines() {
        let name = row.split('\t').next().unwrap();
        cases.request(&load(&format!("{dir}/openssl/{name}.csr")));
    }
    let subtrees = rows("../mtc/subtrees.txt");
    let subtrees: Vec<_> = subtrees.lines().map(str::to_owned).collect();
    let anchors = [load(&format!("{dir}/mtc/ca.crt"))];
    for row in rows("../mtc/certificates.tsv").lines() {
        let (name, expected) = row.split_once('\t').unwrap();
        let chain = [load(&format!("{dir}/mtc/{name}.crt"))];
        let stored = mtc::stored_answer(expected);
        cases.verify_with(&chain, &anchors, NOW, &subtrees, Some(&stored));
    }
    for source in ["openssl", "rfc9881", "rfc9935", "mtc"] {
        let mut paths: Vec<_> = (std::fs::read_dir(format!("{dir}/{source}")).unwrap())
            .map(|entry| entry.unwrap().path())
            .filter(|path| path.extension().is_some_and(|e| e == "crt"))
            .collect();
        paths.sort();
        for path in paths {
            cases.profile(&load(path.to_str().unwrap()));
        }
    }
}

// --- Conforming certificates ---

/// A name and a key.
#[derive(Clone)]
struct Party {
    name: Der,
    key: usize,
}

fn party(name: &str, key: usize) -> Party {
    let name = cn(name);
    Party { name, key }
}

/// The Merkle Tree CA `mtc::IDS[0]`.
fn mtc_party(key: usize) -> Party {
    let name = mtc_name(0);
    Party { name, key }
}

fn key_id(key: usize) -> Vec<u8> {
    vec![0xa0 + key as u8]
}

fn base(subject: &Party, issuer: &Party) -> Cert {
    let mut cert = Cert {
        version: 2,
        serial: vec![1],
        tbs_algorithm: algorithm(ML_DSA_87),
        issuer: issuer.name.clone(),
        not_before: NOW - DAY,
        not_after: NOW + DAY,
        subject: subject.name.clone(),
        spki: KEYS[subject.key].spki.clone(),
        unique_ids: [vec![], vec![]],
        extensions: vec![],
        algorithm: algorithm(ML_DSA_87),
        signature: Signature::By(issuer.key),
    };
    cert.set(SKI, false, tlv(4, &key_id(subject.key)));
    cert.set(
        AKI,
        false,
        authority_key_id(Some(&key_id(issuer.key)), None, None),
    );
    cert
}

fn ca(subject: &Party, issuer: &Party, path_len: Option<u8>) -> Cert {
    let mut cert = base(subject, issuer);
    cert.set(BC, true, basic_constraints(true, path_len));
    cert.set(KU, true, key_usage(CA_BITS));
    cert
}

fn root(party: &Party) -> Cert {
    let mut cert = ca(party, party, None);
    cert.remove(AKI);
    cert
}

fn end_entity(subject: &Party, issuer: &Party, eku: &[&str]) -> Cert {
    let mut cert = base(subject, issuer);
    cert.set(
        KU,
        true,
        key_usage(if subject.key == KEM { 1 << 2 } else { 1 }),
    );
    cert.set(EKU, false, purposes(eku));
    cert
}

fn set_algorithms(cert: &mut Cert, id: &str) {
    (cert.tbs_algorithm, cert.algorithm) = (algorithm(id), algorithm(id));
}

fn mtc_ca(party: &Party, path_len: Option<u8>) -> Cert {
    let mut cert = ca(party, party, path_len);
    cert.remove(AKI);
    let parameters = mtc_parameters(algorithm(ML_DSA_87), MIN_SERIAL, 2 * MIN_SERIAL);
    cert.set(MTC_CA, true, parameters);
    set_algorithms(&mut cert, UNSIGNED);
    cert.issuer = unsigned_issuer();
    cert.signature = Signature::Zeros { unused: 0, len: 0 };
    cert
}

fn mtc_serial(serial: u64) -> Vec<u8> {
    serial.to_der().unwrap()[2..].to_vec()
}

/// Replace the signature with a proof cosigned by the same key.
fn proven(mut cert: Cert) -> Cert {
    if let Signature::By(key) = cert.signature {
        let (key, flaw) = (Some(key), Flaw::None);
        cert.signature = Signature::Proof { id: 0, key, flaw };
    }
    set_algorithms(&mut cert, MTC_PROOF);
    cert.serial = mtc_serial(MIN_SERIAL + 7);
    cert
}

/// Skip signing, for cases that do not verify this certificate.
fn unsigned(mut cert: Cert) -> Cert {
    match &mut cert.signature {
        Signature::Proof { key, .. } => *key = None,
        Signature::Zeros { .. } => {}
        other => {
            *other = Signature::Zeros {
                unused: 0,
                len: SIGNATURE_LEN,
            }
        }
    }
    cert
}

// --- Profile ---

type Mutation = Box<dyn Fn(&mut Cert)>;

fn setter(oid: &'static str, critical: bool, value: Der) -> Mutation {
    Box::new(move |c| c.set(oid, critical, value.clone()))
}

fn extension_mutations() -> Vec<Mutation> {
    let mut all: Vec<Mutation> = vec![];
    for id in KNOWN_EXTENSIONS {
        all.push(Box::new(move |c| c.remove(id)));
        all.push(Box::new(move |c| {
            let matching = c.extensions.iter_mut().filter(|e| e.oid == id);
            matching.for_each(|e| e.critical ^= true);
        }));
        all.push(Box::new(move |c| {
            let copy = c.extensions.iter().find(|e| e.oid == id).cloned();
            c.extensions.extend(copy);
        }));
        all.push(setter(id, false, vec![5, 0]));
    }
    // The unsupported constraints, their neighbours, and a private extension.
    for id in [
        "2.5.29.30",
        "2.5.29.33",
        "2.5.29.36",
        "2.5.29.54",
        "1.3.6.1.5.5.7.1.7",
        "1.3.6.1.5.5.7.1.8",
        "1.3.6.1.5.5.7.1.14",
        "1.3.6.1.5.5.7.1.28",
        "1.3.6.1.5.5.7.1.29",
        "1.3.6.1.5.5.7.1.1",
        "2.5.29.31",
        "2.5.29.18",
        "1.2.3",
    ] {
        all.extend([false, true].map(|critical| setter(id, critical, vec![5, 0])));
    }
    all.push(Box::new(|c| c.extensions.clear()));
    all.push(Box::new(|c| c.extensions.reverse()));

    for (ca, path_len) in [
        (false, None),
        (false, Some(0)),
        (true, None),
        (true, Some(0)),
        (true, Some(255)),
    ] {
        all.push(setter(BC, true, basic_constraints(ca, path_len)));
    }
    all.push(setter(BC, false, basic_constraints(false, None)));
    all.push(setter(BC, true, seq(&[vec![1, 1, 0]])));
    all.push(setter(BC, true, seq(&[vec![1, 1, 0xff], vec![2, 2, 1, 0]])));
    for mask in [
        0,
        1,
        3,
        4,
        5,
        1 << 5,
        1 << 6,
        CA_BITS,
        CA_BITS | 3,
        CA_BITS | 4,
        1 << 8 | 1,
        1 << 9 | 1,
    ] {
        all.push(setter(KU, true, key_usage(mask)));
    }
    all.push(setter(KU, true, bits(0, &[0x80])));
    all.extend(PURPOSES.map(|p| setter(EKU, false, purposes(&[p]))));
    all.push(setter(EKU, false, purposes(&[])));
    all.extend([PADDED_OID, OVERSIZED_OID].map(|o| setter(EKU, false, seq(&[tlv(6, o)]))));
    for (id, min, max) in [
        (algorithm(ML_DSA_87), MIN_SERIAL, MIN_SERIAL),
        (algorithm(ML_DSA_87), MIN_SERIAL - 1, u64::MAX),
        (algorithm(ML_DSA_87), u64::MAX, MIN_SERIAL - 1),
        (algorithm(ML_DSA_65), MIN_SERIAL, u64::MAX),
        (algorithm(ML_KEM_1024), 0, 0),
        (algorithm_with_null(ML_DSA_87), MIN_SERIAL, u64::MAX),
    ] {
        all.push(setter(MTC_CA, true, mtc_parameters(id, min, max)));
    }
    all.push(setter(EKU, true, purposes(&[SERVER_AUTH, SERVER_AUTH])));
    for list in [
        &[][..],
        &["1.2.3"],
        &["1.2.3", "1.2.4"],
        &["1.2.3", "1.2.4", "1.2.3"],
    ] {
        all.extend([false, true].map(|critical| setter(CP, critical, policies(list))));
    }
    all.extend([&[][..], &[0xa0], &[0xa1], &[0xa0, 1]].map(|id| setter(SKI, false, tlv(4, id))));
    let issuer = [directory_name(&cn("a"))];
    for id in [None, Some(&[0xa0][..]), Some(&[0xa1])] {
        for names in [None, Some(&issuer[..]), Some(&[])] {
            for serial in [None, Some(&[1][..])] {
                all.push(setter(AKI, false, authority_key_id(id, names, serial)));
            }
        }
    }
    for id in [&[][..], &[0xa0, 1]] {
        all.push(setter(AKI, false, authority_key_id(Some(id), None, None)));
    }
    for names in [
        vec![directory_name(&cn("a")), directory_name(&cn("a"))],
        vec![directory_name(&unsigned_issuer())],
        vec![directory_name(&empty_name())],
        vec![directory_name(&invalid_mtc_name())],
        vec![tlv(DNS, b"example.com")],
    ] {
        let aki = authority_key_id(Some(&[0xa0]), Some(&names), Some(&[1]));
        all.push(setter(AKI, false, aki));
    }
    all.extend(
        general_names()
            .into_iter()
            .map(|n| setter(SAN, true, seq(&[n]))),
    );
    all.push(setter(SAN, false, seq(&[])));
    all.push(setter(
        SAN,
        false,
        seq(&[tlv(DNS, b"example.com"), tlv(IP, &[1])]),
    ));
    all
}

fn field_mutations() -> Vec<Mutation> {
    let mut all: Vec<Mutation> = vec![];
    all.extend([0, 1].map(|v| Box::new(move |c: &mut Cert| c.version = v) as Mutation));
    for id in [
        algorithm(ML_DSA_65),
        algorithm(HASH_ML_DSA_87),
        algorithm(ML_KEM_1024),
        algorithm_with_null(ML_DSA_87),
        algorithm_with_null(ML_KEM_1024),
        algorithm(ML_DSA_87),
        algorithm(UNSIGNED),
        algorithm(MTC_PROOF),
        algorithm_with_null(UNSIGNED),
        algorithm_with_null(MTC_PROOF),
    ] {
        let inner = id.clone();
        all.push(Box::new(move |c| c.tbs_algorithm = inner.clone()));
        all.push(Box::new(move |c| c.algorithm = id.clone()));
    }
    for flaw in [Flaw::None].into_iter().chain(FLAWS) {
        all.push(Box::new(move |c| {
            c.signature = Signature::Proof {
                id: 0,
                key: None,
                flaw,
            }
        }));
    }
    for (unused, len) in [
        (0, 0),
        (0, 1),
        (1, 1),
        (0, SIGNATURE_LEN),
        (0, SIGNATURE_LEN - 1),
        (0, SIGNATURE_LEN + 1),
        (1, SIGNATURE_LEN),
    ] {
        all.push(Box::new(move |c| {
            c.signature = Signature::Zeros { unused, len }
        }));
    }
    for serial in [
        vec![0],
        vec![0x7f],
        vec![0x80],
        vec![0xff],
        vec![0, 0x80],
        vec![1, 0],
        vec![0x7f; 20],
        vec![0x80; 20],
        vec![0x7f; 21],
        vec![0x80; 21],
        mtc_serial(MIN_SERIAL - 1),
        mtc_serial(MIN_SERIAL),
        mtc_serial(u64::MAX),
        [vec![1], vec![0; 8]].concat(),
        [vec![0], vec![0x80; 19]].concat(),
        [vec![0], vec![0x80; 20]].concat(),
    ] {
        all.push(Box::new(move |c| c.serial = serial.clone()));
    }
    all.push(Box::new(|c| c.not_after = c.not_before));
    all.push(Box::new(|c| c.not_after = c.not_before.saturating_sub(1)));
    all.push(Box::new(|c| (c.not_before, c.not_after) = (0, MAX_TIME)));
    for name in bad_name_encodings().into_iter().chain([
        empty_name(),
        cn("Other"),
        mtc_name(0),
        mtc_name(1),
    ]) {
        let issuer = name.clone();
        all.push(Box::new(move |c| c.issuer = issuer.clone()));
        all.push(Box::new(move |c| c.subject = name.clone()));
    }
    all.push(Box::new(|c| c.issuer = c.subject.clone()));
    all.push(Box::new(|c| c.issuer = similar(&c.subject)));
    all.push(Box::new(|c| c.unique_ids[0] = tlv(0x81, &[0, 1])));
    all.push(Box::new(|c| c.unique_ids[1] = tlv(0x82, &[0])));
    for spki in bad_keys()
        .into_iter()
        .chain([0, KEM].map(|i| KEYS[i].spki.clone()))
    {
        all.push(Box::new(move |c| c.spki = spki.clone()));
    }
    all
}

fn profile(cases: &mut Cases, rng: &mut Rng) {
    let (top, next) = (party("Root", 0), party("CA", 1));
    let bases = [
        root(&top),
        ca(&top, &top, None),
        ca(&next, &top, Some(1)),
        ca(&party("Root", 1), &top, Some(1)),
        end_entity(&next, &top, &[SERVER_AUTH]),
        end_entity(&party("KEM", KEM), &top, &[SERVER_AUTH]),
        end_entity(&top, &top, &[SERVER_AUTH]),
        mtc_ca(&mtc_party(0), Some(1)),
        proven(ca(&next, &mtc_party(0), Some(1))),
        proven(end_entity(&next, &mtc_party(0), &[SERVER_AUTH])),
    ]
    .map(unsigned);
    let mutations: Vec<_> = (field_mutations().into_iter())
        .chain(extension_mutations())
        .collect();
    let mut run = |base: &Cert, apply: &[&Mutation]| {
        let mut cert = base.clone();
        apply.iter().for_each(|mutation| mutation(&mut cert));
        cases.profile(&cert.to_der());
    };
    for base in &bases {
        run(base, &[]);
        // Pairs fix the order of the checks.
        for (i, first) in mutations.iter().enumerate() {
            run(base, &[first]);
            for second in &mutations[i + 1..] {
                run(base, &[first, second]);
            }
        }
        for mask in 0..512 {
            run(base, &[&setter(KU, true, key_usage(mask))]);
        }
        for mask in 0..256 {
            let chosen = PURPOSES
                .iter()
                .enumerate()
                .filter(|(i, _)| mask >> i & 1 == 1);
            let chosen: Vec<_> = chosen.map(|(_, p)| *p).collect();
            run(base, &[&setter(EKU, false, purposes(&chosen))]);
        }
        for _ in 0..1000 {
            let chosen = (0..3 + rng.below(3)).map(|_| &mutations[rng.below(mutations.len())]);
            run(base, &chosen.collect::<Vec<_>>());
        }
    }
}

// --- Paths ---

/// Every combination of pathLenConstraint and self-issuance for up to four intermediates,
/// or three below a Merkle Tree CA with its own constraint.
fn path_lengths(cases: &mut Cases) {
    fn extend(cases: &mut Cases, anchor: &Der, chain: &[Der], issuer: &Party, names: usize) {
        let is_mtc = issuer.name == mtc_name(0);
        let issue = |cert: Cert| if is_mtc { proven(cert) } else { cert }.to_der();
        let leaf = issue(end_entity(&party("Leaf", 3), issuer, &[SERVER_AUTH]));
        let anchors = std::slice::from_ref(anchor);
        cases.verify(&[&[leaf], chain].concat(), anchors, NOW);
        if chain.len() == 4 || (names >= 10 && chain.len() == 3) {
            return;
        }
        for names in [names, names + 1].into_iter().skip(is_mtc.into()) {
            let subject = party(&format!("CA{names}"), (issuer.key + 1) % 3);
            for path_len in [None, Some(0), Some(1), Some(2)] {
                let mut cert = ca(&subject, issuer, path_len);
                cert.serial = vec![chain.len() as u8 + 1];
                let cert = issue(cert);
                extend(cases, anchor, &[&[cert], chain].concat(), &subject, names);
            }
        }
    }
    let top = party("CA0", 0);
    extend(cases, &root(&top).to_der(), &[], &top, 0);
    for path_len in [None, Some(0), Some(1), Some(2)] {
        let anchor = mtc_ca(&mtc_party(0), path_len).to_der();
        extend(cases, &anchor, &[], &mtc_party(0), 10);
    }
}

/// Chains on each side of the length limit, and repeated or unusual anchors.
fn path_boundaries(cases: &mut Cases) {
    let top = party("Root", 0);
    let anchor = root(&top).to_der();
    let anchors = std::slice::from_ref(&anchor);
    let (mut chain, mut issuer) = (vec![], top.clone());
    for depth in 0..10 {
        cases.verify(&chain, anchors, NOW);
        cases.verify(&[&chain, anchors].concat(), anchors, NOW);
        cases.verify(&vec![anchor.clone(); depth], anchors, NOW);
        let subject = party(&format!("CA{depth}"), (depth + 1) % 3);
        chain.insert(0, ca(&subject, &issuer, None).to_der());
        issuer = subject;
    }
    let mut kem = unsigned(end_entity(&party("KEM", KEM), &top, &[SERVER_AUTH]));
    kem.issuer = kem.subject.clone();
    kem.remove(SKI);
    cases.verify(&[kem.to_der()], &[kem.to_der()], NOW);

    // A self-signed CA with a pathLenConstraint, below a certificate for the same name
    // and key but with another key identifier.
    let next = party("CA", 1);
    let mut disguised = ca(&next, &next, Some(0));
    disguised.set(SKI, false, tlv(4, b"other"));
    let chain = [disguised.to_der(), ca(&next, &top, None).to_der()];
    cases.verify(&chain, anchors, NOW);

    // Target CAs that list no purposes, below a CA that does.
    for allowed in [SERVER_AUTH, ANY_PURPOSE] {
        let mut limited = ca(&next, &top, None);
        limited.set(EKU, false, purposes(&[allowed]));
        for signing_bits in 0..4 {
            let mut target = ca(&party("Sub", 2), &next, None);
            target.set(KU, true, key_usage(CA_BITS | signing_bits));
            cases.verify(&[target.to_der(), limited.to_der()], anchors, NOW);
        }
    }

    // A Merkle Tree CA as the target, as an intermediate, and with each serial bound.
    let log = mtc_party(1);
    let (log_ca, leaf) = (mtc_ca(&log, None), end_entity(&next, &log, &[SERVER_AUTH]));
    let mut adopted = log_ca.clone();
    adopted.issuer = top.name.clone();
    adopted.set(AKI, false, authority_key_id(Some(&key_id(0)), None, None));
    for ca in [log_ca.to_der(), adopted.to_der()] {
        let both = [anchor.clone(), ca.clone()];
        for trusted in [&both[..1], &both[1..], &both] {
            cases.verify(&both[1..], trusted, NOW);
            cases.verify(&[proven(leaf.clone()).to_der(), ca.clone()], trusted, NOW);
            cases.verify(&[leaf.to_der(), ca.clone()], trusted, NOW);
        }
    }
    for flaw in FLAWS {
        let mut leaf = proven(leaf.clone());
        leaf.signature = Signature::Proof {
            id: 0,
            key: Some(1),
            flaw,
        };
        cases.verify(&[leaf.to_der()], &[log_ca.to_der()], NOW);
    }
    // A proof below a conventional CA that has the log's name and key.
    let mut bare = proven(leaf.clone());
    cases.verify(&[bare.to_der()], &[root(&log).to_der()], NOW);
    bare.remove(AKI);
    cases.verify(&[bare.to_der()], &[root(&log).to_der()], NOW);
    for serial in [MIN_SERIAL, 2 * MIN_SERIAL, 2 * MIN_SERIAL + 1] {
        let mut leaf = proven(leaf.clone());
        leaf.serial = mtc_serial(serial);
        cases.verify(&[leaf.to_der()], &[log_ca.to_der()], NOW);
    }
}

/// Values that are close to the right ones: similar names, key identifiers that extend
/// each other, other signatures over the same message, and extreme times.
fn near_misses(cases: &mut Cases) {
    let (top, next) = (party("Root", 0), party("CA", 1));
    let lookalike = |party: &Party, key| Party {
        name: similar(&party.name),
        key,
    };
    let anchor = root(&top);
    let anchors = [anchor.to_der()];
    let leaf = |issuer: &Party| end_entity(&party("Leaf", 3), issuer, &[SERVER_AUTH]);

    let limited = ca(&next, &top, Some(0)).to_der();
    let rollover = lookalike(&next, 2);
    let chain = [
        leaf(&rollover).to_der(),
        ca(&rollover, &next, None).to_der(),
        limited.clone(),
    ];
    cases.verify(&chain, &anchors, NOW);
    cases.verify(
        &[leaf(&lookalike(&next, 1)).to_der(), limited],
        &anchors,
        NOW,
    );
    cases.verify(&[leaf(&lookalike(&top, 0)).to_der()], &anchors, NOW);
    let almost_self_issued = [ca(&top, &lookalike(&top, 0), None).to_der()];
    cases.verify(&[leaf(&top).to_der()], &almost_self_issued, NOW);
    let mut pinned = leaf(&top);
    let names = [directory_name(&similar(&top.name))];
    pinned.set(
        AKI,
        false,
        authority_key_id(Some(&key_id(0)), Some(&names), Some(&[1])),
    );
    cases.verify(&[pinned.to_der()], &anchors, NOW);

    let ids: [&[u8]; 3] = [&[], &[0xa0], &[0xa0, 1]];
    for (subject_id, authority_id) in ids.iter().flat_map(|a| ids.map(|b| (a, b))) {
        let (mut issuer, mut cert) = (anchor.clone(), leaf(&top));
        issuer.set(SKI, false, tlv(4, subject_id));
        cert.set(AKI, false, authority_key_id(Some(authority_id), None, None));
        cases.verify(&[cert.to_der()], &[issuer.to_der()], NOW);
    }

    for original in [anchor.clone(), ca(&top, &top, None)] {
        let zeros = unsigned(original.clone()).signature;
        for signature in [Signature::Again(0), Signature::Corrupt(0), zeros] {
            let other = Cert {
                signature,
                ..original.clone()
            }
            .to_der();
            let both = [other, original.to_der()];
            for trusted in [&both[..1], &both[1..], &both] {
                cases.verify(&both[..1], trusted, NOW);
                cases.verify(&both, trusted, NOW);
                cases.verify(&[leaf(&top).to_der(), both[0].clone()], trusted, NOW);
            }
        }
    }

    let edges = [0, 1 << 31, 1 << 32, MAX_TIME - 1, MAX_TIME];
    for (not_before, not_after) in edges.iter().zip(&edges[1..]) {
        let mut cert = anchor.clone();
        (cert.not_before, cert.not_after) = (*not_before, *not_after);
        let cert = [cert.to_der()];
        for now in edges
            .iter()
            .flat_map(|&t| [t, t + 1])
            .chain([1 << 63, u64::MAX])
        {
            cases.verify(&cert, &cert, now);
        }
    }
}

/// Subtree sets for `cert`: the right one, and ones with another hash, CA, log or index.
fn subtree_sets(cert: &Der, other: &Der) -> Vec<Vec<String>> {
    let serial = MIN_SERIAL + 7;
    let (tbs, other) = (render::to_be_signed(cert), render::to_be_signed(other));
    let (right, wrong) = (
        trusted_subtree(0, serial, tbs),
        trusted_subtree(0, serial, other),
    );
    vec![
        vec![right.clone()],
        vec![wrong.clone()],
        vec![trusted_subtree(1, serial, tbs)],
        vec![trusted_subtree(0, serial + MIN_SERIAL, tbs)],
        vec![trusted_subtree(0, serial + 1, tbs)],
        vec![trusted_subtree(1, serial, other), right.clone()],
        vec![wrong, right],
    ]
}

/// Landmark-relative and standalone certificates, as the target and as an intermediate.
fn landmarks(cases: &mut Cases) {
    let (log, next) = (mtc_party(0), party("CA", 1));
    let anchors = [mtc_ca(&log, None).to_der()];
    let leaf = end_entity(&party("Leaf", 3), &next, &[SERVER_AUTH]).to_der();
    for flaw in [
        Flaw::NoCosigner,
        Flaw::OtherCosigner,
        Flaw::None,
        Flaw::WrongSubtree,
    ] {
        let mut cert = proven(ca(&next, &log, None));
        cert.signature = Signature::Proof {
            id: 0,
            key: Some(0),
            flaw,
        };
        let chain = [leaf.clone(), cert.to_der()];
        for subtrees in subtree_sets(&chain[1], &leaf) {
            cases.verify_with(&chain, &anchors, NOW, &subtrees, None);
            cases.verify_with(&chain[1..], &anchors, NOW, &subtrees, None);
            cases.verify_with(
                &[&chain[..], &anchors].concat(),
                &anchors,
                NOW,
                &subtrees,
                None,
            );
        }
    }
}

/// Break one thing that path validation checks.
fn defect(rng: &mut Rng, cert: &mut Cert, issuer: &Cert, issuer_key: usize) {
    let id = key_id(issuer_key);
    let pin = |names: &[Der], serial: &[u8]| authority_key_id(Some(&id), Some(names), Some(serial));
    let issuer_name = directory_name(&issuer.issuer);
    match rng.below(22) {
        0 => cert.issuer = cn("Other"),
        1 => cert.set(AKI, false, authority_key_id(Some(&[0xee]), None, None)),
        2 => cert.set(SKI, false, tlv(4, &[0xee])),
        3 => cert.remove(AKI),
        4 => cert.remove(SKI),
        5 => cert.set(AKI, false, pin(&[issuer_name], &[0x7e])),
        6 => cert.set(
            AKI,
            false,
            pin(&[directory_name(&cn("Other"))], &issuer.serial),
        ),
        7 => cert.set(
            AKI,
            false,
            pin(&[directory_name(&issuer.subject)], &issuer.serial),
        ),
        8 => cert.signature = Signature::By((issuer_key + 1) % DSA_KEYS),
        9 => cert.signature = Signature::Corrupt(issuer_key),
        10 => cert.not_after = NOW - 1,
        11 => cert.not_before = NOW + 1,
        12 => cert.set(EKU, false, purposes(&[rng.pick(&PURPOSES)])),
        13 => *cert = proven(cert.clone()),
        14 => {
            set_algorithms(cert, ML_DSA_87);
            cert.signature = Signature::By(issuer_key);
        }
        15 | 16 => {
            if let Signature::Proof { key, flaw, .. } = &mut cert.signature {
                *key = Some((issuer_key + rng.below(2)) % DSA_KEYS);
                *flaw = if rng.chance(50) {
                    Flaw::None
                } else {
                    rng.pick(&FLAWS)
                };
            }
        }
        17 => cert.issuer = similar(&cert.issuer),
        18 => cert.subject = similar(&cert.subject),
        19 => cert.set(AKI, false, authority_key_id(Some(&[id[0], 1]), None, None)),
        20 => {
            if let Signature::Proof { flaw, .. } = &mut cert.signature {
                *flaw = Flaw::NoCosigner;
            }
        }
        _ => {
            cert.remove(BC);
            cert.set(KU, true, key_usage(1));
            cert.set(EKU, false, purposes(&[SERVER_AUTH]));
        }
    }
}

/// A random hierarchy from the root down, mostly valid.
fn hierarchy(rng: &mut Rng) -> Vec<Cert> {
    let wanted = rng.subset(&PURPOSES[..7], 25);
    let depth = rng.below(6);
    let is_mtc = rng.chance(30);
    let mut issuer = if is_mtc {
        mtc_party(0)
    } else {
        party("CA0", 0)
    };
    let top = match (is_mtc, rng.below(2)) {
        (true, _) => mtc_ca(&issuer, rng.pick(&[None, None, Some(0), Some(2)])),
        (false, 0) => root(&issuer),
        (false, _) => ca(&issuer, &issuer, None),
    };
    let mut certs = vec![top];
    let mut keys = vec![0];
    for level in 1..=depth + 1 {
        let name = if rng.chance(20) && !(is_mtc && level == 1) {
            issuer.name.clone()
        } else if rng.chance(10) && !(is_mtc && level == 1) {
            similar(&issuer.name)
        } else {
            cn(&format!("CA{level}"))
        };
        let key = (issuer.key + 1 + rng.below(DSA_KEYS - 1)) % DSA_KEYS;
        let subject = Party { name, key };
        let path_len = rng
            .chance(40)
            .then(|| (depth + 1 - level + rng.below(3)).saturating_sub(2));
        let mut cert = match (level > depth, rng.below(4)) {
            (true, 0) => end_entity(
                &Party {
                    key: KEM,
                    ..subject.clone()
                },
                &issuer,
                &[SERVER_AUTH],
            ),
            (true, 1 | 2) if !wanted.is_empty() => end_entity(&subject, &issuer, &wanted),
            _ => ca(&subject, &issuer, path_len.map(|n| n as u8)),
        };
        if level > depth && cert.extensions.iter().all(|e| e.oid != EKU) {
            cert.set(KU, true, key_usage(CA_BITS | rng.below(4) as u16));
        }
        keys.push(issuer.key);
        certs.push(cert);
        issuer = subject;
    }
    for i in 0..certs.len() {
        certs[i].serial = vec![1 + rng.below(100) as u8];
        if is_mtc && i == 1 {
            certs[i] = proven(certs[i].clone());
            if rng.chance(50) {
                certs[i].remove(AKI);
            }
        }
        certs[i].not_before = NOW - rng.pick(&[0, 1, DAY, 2 * DAY + i as u64]);
        certs[i].not_after = NOW + rng.pick(&[0, 1, DAY, 2 * DAY + i as u64]);
        let issuer = certs[i.saturating_sub(1)].clone();
        if i + 1 < certs.len() && rng.chance(25) {
            let allowed = [wanted.clone(), rng.subset(&PURPOSES, 30)].concat();
            certs[i].set(
                EKU,
                false,
                purposes(&[&allowed[..], &[SERVER_AUTH]].concat()),
            );
        }
        if rng.chance(15) {
            let names = [directory_name(&issuer.issuer)];
            let aki = authority_key_id(Some(&key_id(keys[i])), Some(&names), Some(&issuer.serial));
            certs[i].set(AKI, false, aki);
        }
    }
    for _ in 0..rng.pick(&[0, 0, 1, 1, 2]) {
        let i = rng.below(certs.len());
        let issuer = certs[i.saturating_sub(1)].clone();
        defect(rng, &mut certs[i], &issuer, keys[i]);
    }
    certs
}

fn random_paths(cases: &mut Cases, rng: &mut Rng) {
    let impostor = root(&party("CA0", 3)).to_der();
    let mut expired = root(&party("CA0", 0));
    expired.not_after = NOW - 7;
    let (expired, unrelated) = (expired.to_der(), root(&party("Other", 2)).to_der());
    let reissued = root(&party("CA0", 0)).to_der();
    let (log, log_impostor) = (mtc_ca(&mtc_party(0), None), mtc_ca(&mtc_party(3), None));
    let (log, log_impostor) = (log.to_der(), log_impostor.to_der());
    let log_name_root = root(&mtc_party(0)).to_der();
    for _ in 0..1500 {
        let certs = hierarchy(rng);
        let mut chain: Vec<_> = certs.iter().rev().map(Cert::to_der).collect();
        let anchor = chain.pop().unwrap();
        let one = std::slice::from_ref(&anchor);
        cases.verify(&chain, one, NOW);
        cases.verify(&[&chain, one].concat(), one, NOW);
        cases.verify(&chain[rng.below(chain.len())..], one, NOW);
        let subtrees = rng.pick(&subtree_sets(chain.last().unwrap(), &anchor));
        cases.verify_with(&chain, one, NOW, &subtrees, None);

        let cert = rng.pick(&certs);
        let edges = [
            cert.not_before - 1,
            cert.not_before,
            cert.not_after,
            cert.not_after + 1,
        ];
        cases.verify(&chain, one, rng.pick(&edges));

        let pool = [
            &anchor,
            &impostor,
            &expired,
            &unrelated,
            &reissued,
            &log,
            &log_impostor,
            &log_name_root,
            chain.last().unwrap(),
        ];
        let anchors: Vec<_> = (0..rng.below(4)).map(|_| rng.pick(&pool).clone()).collect();
        cases.verify(&chain, &anchors, NOW);
        cases.verify(&[&chain, one].concat(), &anchors, NOW);

        let (i, j) = (rng.below(chain.len()), rng.below(chain.len()));
        match rng.below(3) {
            0 => chain.swap(i, j),
            1 => drop(chain.remove(i)),
            _ => chain.insert(i, chain[j].clone()),
        }
        cases.verify(&chain, one, NOW);
    }
}

// --- Creation ---

fn end_entity_usage(dotted: &[&str]) -> Usage {
    let purposes = dotted.iter().map(|p| ObjectIdentifier::new_unwrap(p));
    Usage::EndEntity {
        purposes: purposes.collect(),
    }
}

fn random_usage(rng: &mut Rng) -> Usage {
    match rng.below(10) {
        0 => Usage::Ca { path_len: None },
        1 | 2 => Usage::Ca {
            path_len: Some(rng.pick(&[0, 1, 3, 4, 5, 255])),
        },
        3 => end_entity_usage(&[rng.pick(&PURPOSES), rng.pick(&PURPOSES)]),
        4 if rng.chance(20) => Usage::EndEntity {
            purposes: vec![ObjectIdentifier::from_bytes(PADDED_OID).unwrap()],
        },
        4 | 5 => end_entity_usage(&rng.subset(&PURPOSES, 30)),
        _ => end_entity_usage(&[rng.pick(&PURPOSES)]),
    }
}

fn random_alt_name(rng: &mut Rng) -> AltName {
    let good = rng.pick(&GOOD_TEXT);
    let (kind, text) = match rng.below(12) {
        0 => (rng.pick(&[DNS, EMAIL, URI]), good.1),
        1 => (good.0, rng.pick(&BAD_TEXT)),
        2 => (
            good.0,
            rng.pick(&["\u{7f}", "\u{80}", "b\u{fc}cher.example"]),
        ),
        3 | 4 => return AltName::Ip(rng.pick(&["192.0.2.1", "::1"]).parse().unwrap()),
        _ => good,
    };
    match kind {
        DNS => AltName::Dns(text.into()),
        EMAIL => AltName::Email(text.into()),
        _ => AltName::Uri(text.into()),
    }
}

/// Returns the template and the group of similar names that its subject belongs to.
fn random_template(rng: &mut Rng, window: (u64, u64)) -> (Template, usize) {
    let groups = similar_names();
    let group = rng.below(groups.len() + 1);
    let name = match groups.get(group) {
        Some(names) => rng.pick(names),
        None => rng.pick(&bad_name_encodings()),
    };
    let alt_names = match rng.below(40) {
        0 => vec![AltName::Dns(long_dns_name()); rng.pick(&[50, 150])],
        n => (0..n % 3).map(|_| random_alt_name(rng)).collect(),
    };
    let longest = MAX_LIFETIME_DAYS * DAY;
    let (start, end) = window;
    let (not_before, not_after) = match rng.below(20) {
        0 => (start - 1, start + DAY),
        1 => (end - DAY, end + 1),
        2 => (start + 1, start),
        3 => (start, start + longest),
        4 => (start, start + longest - 1),
        5 => (end - rng.pick(&[0, 1, DAY]), end),
        6 => (MAX_TIME - 1, MAX_TIME + rng.pick(&[0, 1])),
        7 => (MAX_TIME + rng.pick(&[0, 1]), MAX_TIME),
        8 => (rng.pick(&[0, u64::MAX]), rng.pick(&[0, u64::MAX])),
        _ => (start, start + rng.pick(&[0, 1, DAY])),
    };
    let subject = Subject {
        name: Name::from_der(&name).unwrap(),
        alt_names,
    };
    let usage = random_usage(rng);
    (
        Template {
            subject,
            usage,
            not_before,
            not_after,
        },
        group,
    )
}

fn creation(cases: &mut Cases, rng: &mut Rng) {
    // The window crosses the change from UTCTime to GeneralizedTime in 2050.
    let window = (2_524_608_000 - DAY, 2_524_608_000 + 200 * DAY);
    for _ in 0..2000 {
        let key = if rng.chance(10) {
            KEM
        } else {
            rng.below(DSA_KEYS)
        };
        cases.create(key, None, key, &random_template(rng, window).0);
    }
    let top = party("Root", 0);
    for _ in 0..6000 {
        let group = rng.below(2);
        let subject = Party {
            name: rng.pick(&similar_names()[group]),
            key: 1,
        };
        let mut issuer = unsigned(match rng.below(14) {
            0 => end_entity(&subject, &top, &[SERVER_AUTH]),
            1 => end_entity(
                &Party {
                    key: KEM,
                    ..subject
                },
                &top,
                &[SERVER_AUTH],
            ),
            2..5 => root(&subject),
            5 => mtc_ca(&mtc_party(1), None),
            6 => proven(ca(&subject, &mtc_party(0), Some(1))),
            _ => ca(
                &subject,
                &top,
                rng.pick(&[None, Some(0), Some(1), Some(4), Some(5), Some(255)]),
            ),
        });
        if rng.chance(30) {
            let allowed = [rng.subset(&PURPOSES, 40), vec![SERVER_AUTH]].concat();
            issuer.set(EKU, false, purposes(&allowed));
        }
        (issuer.not_before, issuer.not_after) = (window.0, rng.pick(&[window.1, MAX_TIME]));
        let signer = if rng.chance(90) {
            1
        } else {
            rng.below(KEM + 1)
        };
        let (template, template_group) = random_template(rng, window);
        let similar = group == template_group;
        cases.create(
            signer,
            Some((&issuer.to_der(), similar)),
            rng.below(KEM + 1),
            &template,
        );
    }
}

// --- Requests ---

fn requests(cases: &mut Cases, rng: &mut Rng) {
    let (names, mutations) = (general_names(), extension_mutations());
    let template = end_entity(&party("a", 0), &party("a", 0), &[SERVER_AUTH]);
    for _ in 0..3000 {
        let value = |rng: &mut Rng| {
            let mut cert = template.clone();
            if rng.chance(60) {
                let good = GOOD_TEXT.map(|(tag, text)| tlv(tag, text.as_bytes()));
                let pool = if rng.chance(50) { &good[..] } else { &names };
                let chosen: Vec<_> = (0..rng.below(3)).map(|_| rng.pick(pool)).collect();
                cert.set(SAN, false, seq(&chosen));
            }
            if rng.chance(30) {
                mutations[rng.below(mutations.len())](&mut cert);
            }
            match rng.below(30) {
                0 => vec![5, 0],
                1 => seq(&[seq(&[oid("1.2.3"), vec![1, 1, 0], tlv(4, &[])])]),
                _ => encode_extensions(&cert.extensions),
            }
        };
        let mut attributes = match rng.below(12) {
            0 => vec![],
            1 => vec![(EXTENSION_REQUEST, vec![])],
            2 => vec![(EXTENSION_REQUEST, vec![value(rng), seq(&[])])],
            3 => vec![
                (EXTENSION_REQUEST, vec![value(rng)]),
                (EXTENSION_REQUEST, vec![vec![4, 0]]),
            ],
            _ => vec![(EXTENSION_REQUEST, vec![value(rng)])],
        };
        if rng.chance(10) {
            attributes.push(("1.2.3", vec![vec![5, 0]]));
        }
        let subject = match rng.below(10) {
            0 => rng.pick(&bad_name_encodings()),
            1 | 2 => empty_name(),
            _ => cn("a"),
        };
        let spki = match rng.below(15) {
            0 => rng.pick(&bad_keys()),
            1 => KEYS[KEM].spki.clone(),
            _ => KEYS[0].spki.clone(),
        };
        let id = match rng.below(15) {
            0 => rng.pick(&[algorithm(ML_DSA_65), algorithm(ML_KEM_1024)]),
            1 => algorithm_with_null(ML_DSA_87),
            _ => algorithm(ML_DSA_87),
        };
        let signature = match rng.below(15) {
            0 => rng.pick(&[Signature::By(1), Signature::Corrupt(0)]),
            1 => Signature::Zeros {
                unused: rng.below(2) as u8,
                len: rng.pick(&[1, SIGNATURE_LEN]),
            },
            _ => Signature::By(0),
        };
        cases.request(&request(&subject, &spki, &attributes, &id, &signature));
    }
}

fn main() {
    let seed = std::env::args().nth(1).map_or(1, |s| s.parse().unwrap());
    let rng = &mut Rng(seed);
    let cases = &mut Cases {
        out: BufWriter::new(std::io::stdout().lock()),
        render: Default::default(),
        count: 0,
    };
    vectors(cases);
    profile(cases, rng);
    path_lengths(cases);
    path_boundaries(cases);
    near_misses(cases);
    landmarks(cases);
    random_paths(cases, rng);
    creation(cases, rng);
    requests(cases, rng);
    writeln!(cases.out, "end\t{}", cases.count).unwrap();
}
