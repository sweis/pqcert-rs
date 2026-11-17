#![no_main]
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::sync::atomic::{AtomicU8, Ordering};

use libfuzzer_sys::{Corpus, fuzz_target};
use pqcert::der::Encode;
use pqcert::{Certificate, MAX_CHAIN_LEN, verify_chain};
use pqcert_fuzz::model::{Cert, has_repeats, is_valid_path};
use pqcert_fuzz::skeleton::{Expanded, expand, expand_unsigned, split_chain};
use pqcert_fuzz::{NOW, require, tlv, use_der_mutator};

use_der_mutator!();

// Re-sign mutated chains and trust anchors, and compare the verdict with the model.
fuzz_target!(|data: &[u8]| -> Corpus {
    let Some([chain, anchors]) = split_chain(data) else {
        return Corpus::Reject;
    };
    // Signing is slow, so first drop what the `parse` target already covers.
    let conforms =
        |skeleton| expand_unsigned(skeleton).is_some_and(|der| Certificate::from_der(&der).is_ok());
    if chain.len() > MAX_CHAIN_LEN + 1
        || anchors.len() > 3
        || !chain.iter().chain(&anchors).copied().all(conforms)
    {
        return Corpus::Reject;
    }

    let expand = |list: Vec<_>| list.into_iter().flat_map(expand).collect::<Vec<_>>();
    let (chain, anchors) = (expand(chain), expand(anchors));
    let parse = |list: &[Expanded]| -> Vec<_> {
        let parse = |cert: &Expanded| Certificate::from_der(&cert.der).unwrap();
        list.iter().map(parse).collect()
    };
    let (parsed_chain, parsed_anchors) = (parse(&chain), parse(&anchors));
    for cert in parsed_chain.iter().chain(&parsed_anchors) {
        assert_eq!(cert.as_x509().to_der().unwrap(), cert.as_der());
    }
    let verdict = verify_chain(&parsed_chain, &parsed_anchors, NOW);

    let chain: Vec<_> = chain.iter().map(Cert::new).collect();
    let anchors: Vec<_> = anchors.iter().map(Cert::new).collect();
    if has_repeats(&chain) {
        require(verdict.is_err(), "certificates are not repeated");
        if verdict.is_err() {
            return Corpus::Keep;
        }
    }
    let expected = (anchors.iter()).position(|anchor| is_valid_path(&chain, anchor));
    let expected = expected.map(|index| &parsed_anchors[index]);
    assert_eq!(verdict.as_ref().ok().copied(), expected, "{verdict:?}");
    if verdict.is_ok() {
        chain.iter().for_each(record_shape);
    }
    Corpus::Keep
});

#[repr(align(64))]
struct Counters([AtomicU8; 4096]);

#[used]
#[cfg_attr(
    target_os = "linux",
    unsafe(link_section = "__libfuzzer_extra_counters")
)]
static ACCEPTED_SHAPES: Counters = Counters([const { AtomicU8::new(0) }; 4096]);

/// Count each new shape of an extension that OpenSSL reads as coverage when the
/// chain is accepted. pqcert skips parts of them, which matters to differential.sh.
fn record_shape(cert: &Cert<'_>) {
    for ext in &cert.extensions {
        let depth = match ext.oid {
            [0x55, 0x1d, 15 | 17 | 19 | 32 | 35 | 37] => 5,
            // Any value is accepted, so deeper shapes would use up the counters.
            [0x55, 0x1d, 18 | 31 | 46]
            | [0x2b, 6, 1, 5, 5, 7, 1, 1 | 7 | 8 | 14]
            | [0x60, 0x86, 0x48, 1, 0x86, 0xf8, 0x42, 1, 1] => 1,
            _ => continue,
        };
        record_tags(hash((ext.oid, ext.critical)), ext.value, depth);
    }
}

fn record_tags(seed: u64, value: &[u8], depth: u8) {
    let elements = tlv::parse(value).filter(|_| depth > 0).unwrap_or_default();
    let counters = &ACCEPTED_SHAPES.0;
    let index = hash((seed, elements.len().min(2), value.len().min(2))) as usize;
    counters[index % counters.len()].store(1, Ordering::Relaxed);
    for element in elements {
        // Ignore most of what merely looks like DER, such as key identifiers.
        if matches!(element.tag & 0xdf, 1..=6 | 0x0c | 0x10..=0x1e | 0x80..=0x88) {
            record_tags(hash((seed, element.tag)), element.value, depth - 1);
        }
    }
}

fn hash(value: impl std::hash::Hash) -> u64 {
    BuildHasherDefault::<DefaultHasher>::default().hash_one(value)
}
