//! Convert between test vectors and the inputs of the skeleton-based targets.
//!
//! skeleton seed <target> <testdata directory> <corpus directory>
//! skeleton accepted <corpus directory> <output directory>
//! skeleton expand <file with one skeleton> > object.der

use std::fs;
use std::io::Write as _;
use std::path::Path;

use pqcert::{Certificate, decode_blocks, verify_chain};
use pqcert_fuzz::NOW;
use pqcert_fuzz::skeleton::{expand, join_chain, shrink, split_chain};

fn main() {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        ["seed", target, testdata, corpus] => seed(target, testdata.as_ref(), corpus.as_ref()),
        ["accepted", corpus, output] => accepted(corpus.as_ref(), output.as_ref()),
        ["expand", file] => {
            let der = expand(&fs::read(file).unwrap()).unwrap().der;
            std::io::stdout().write_all(&der).unwrap();
        }
        _ => panic!("see the usage in examples/skeleton.rs"),
    }
}

/// Write skeletons of the chains for `chain`, or of single objects for other targets.
fn seed(target: &str, testdata: &Path, corpus: &Path) {
    let load = |file: &str| {
        let blocks = decode_blocks(&fs::read(testdata.join(file)).unwrap()).unwrap();
        shrink(&blocks[0].der).unwrap_or_else(|| blocks[0].der.to_vec())
    };
    if target != "chain" {
        for entry in fs::read_dir(testdata).unwrap() {
            let file = entry.unwrap().file_name().into_string().unwrap();
            if file.ends_with(".csr") || (file.ends_with(".crt") && target == "parse") {
                fs::write(corpus.join(format!("{file}.skeleton")), load(&file)).unwrap();
            }
        }
        return;
    }
    let load_all = |names: &str| -> Vec<_> {
        let names = names.split(',');
        names.map(|name| load(&format!("{name}.crt"))).collect()
    };
    let rows = fs::read_to_string(testdata.join("certificates.tsv")).unwrap();
    for row in rows.lines() {
        let [anchors, chain, _] = row.split('\t').collect::<Vec<_>>()[..] else {
            panic!("bad row {row:?}");
        };
        let input = join_chain(&load_all(chain), &load_all(anchors));
        fs::write(corpus.join(format!("{chain}@{anchors}")), input).unwrap();
    }
}

/// Write each chain that pqcert accepts as <name>.chain and <name>.anchor in PEM.
fn accepted(corpus: &Path, output: &Path) {
    let parse = |skeletons: Vec<&[u8]>| -> Option<Vec<_>> {
        let skeletons = skeletons.into_iter();
        skeletons
            .map(|skeleton| Certificate::from_der(&expand(skeleton)?.der).ok())
            .collect()
    };
    for entry in fs::read_dir(corpus).unwrap() {
        let entry = entry.unwrap();
        let input = fs::read(entry.path()).unwrap();
        if let Some([chain, anchors]) = split_chain(&input)
            && let (Some(chain), Some(anchors)) = (parse(chain), parse(anchors))
            && let Ok(anchor) = verify_chain(&chain, &anchors, NOW)
        {
            let name = entry.file_name().into_string().unwrap();
            let pem: String = chain.iter().map(|cert| cert.to_pem().unwrap()).collect();
            fs::write(output.join(format!("{name}.chain")), pem).unwrap();
            let anchor = anchor.to_pem().unwrap();
            fs::write(output.join(format!("{name}.anchor")), anchor).unwrap();
        }
    }
}
