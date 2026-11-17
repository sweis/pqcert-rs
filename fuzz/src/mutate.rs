//! A mutator that edits DER as a tree, so that lengths stay consistent.

use std::borrow::Borrow;
use std::sync::LazyLock;

use crate::tlv::{self, CONSTRUCTED, OCTET_STRING};

/// libFuzzer's own mutator: `(buffer, size, max_size) -> new_size`.
pub type MutateBytes = fn(&mut [u8], usize, usize) -> usize;

const MAX_DEPTH: usize = 24;
const TAGS: &[u8] = &[
    0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x0a, 0x0c, 0x12, 0x13, 0x14, 0x16, 0x17, 0x18, 0x1a, 0x1c,
    0x1e, 0x24, 0x2c, 0x30, 0x31, 0x80, 0x81, 0x82, 0x83, 0x84, 0x85, 0x86, 0x87, 0x88, 0xa0, 0xa1,
    0xa2, 0xa3, 0xa4, 0xa5,
];

/// The dictionary entries that are whole elements, and their parts.
static SNIPPETS: LazyLock<Vec<Node>> = LazyLock::new(|| {
    let entries = include_str!("../der.dict").lines();
    let entries = entries.filter_map(|line| line.strip_prefix("\"\\x")?.strip_suffix('"'));
    let unhex = |entry: &str| -> Option<Vec<u8>> {
        let bytes = entry.split("\\x");
        bytes
            .map(|byte| u8::from_str_radix(byte, 16).ok())
            .collect()
    };
    let nodes = entries.filter_map(|entry| Node::parse(&unhex(entry)?, 0));
    let nodes: Vec<_> = nodes.filter(|nodes| nodes.len() == 1).flatten().collect();
    flatten(&nodes).into_iter().cloned().collect()
});

#[derive(Clone)]
struct Node {
    tag: u8,
    body: Body,
}

#[derive(Clone)]
enum Body {
    Bytes(Vec<u8>),
    Children(Vec<Node>),
}

impl Node {
    fn parse(input: &[u8], depth: usize) -> Option<Vec<Self>> {
        let node = |element: tlv::Tlv<'_>| {
            // Extension values are DER inside an OCTET STRING.
            let nested = element.tag & CONSTRUCTED != 0 || element.tag == OCTET_STRING;
            let children = (nested && depth < MAX_DEPTH)
                .then(|| Self::parse(element.value, depth + 1))
                .flatten();
            Self {
                tag: element.tag,
                body: children.map_or_else(|| Body::Bytes(element.value.into()), Body::Children),
            }
        };
        Some(tlv::parse(input)?.into_iter().map(node).collect())
    }

    /// Nodes of the same kind, such as two extensions, can often replace each other.
    fn kind(&self) -> [u8; 3] {
        match (self.tag, &self.body) {
            (0x80.., _) => [0x80, 0, 0],
            (0x17 | 0x18, _) => [0x17, 0, 0],
            (0x0c | 0x12..=0x1e, _) => [0x0c, 0, 0],
            (tag, Body::Children(children)) if !children.is_empty() => {
                [tag, children[0].tag, children[children.len() - 1].tag]
            }
            (tag, _) => [tag, 0, 0],
        }
    }

    fn value(&self) -> Vec<u8> {
        match &self.body {
            Body::Bytes(bytes) => bytes.clone(),
            Body::Children(children) => encode(children),
        }
    }
}

fn encode(nodes: &[Node]) -> Vec<u8> {
    let encoded = nodes
        .iter()
        .map(|node| tlv::encode(node.tag, &node.value()));
    encoded.flatten().collect()
}

fn flatten(nodes: &[Node]) -> Vec<&Node> {
    let below = nodes.iter().flat_map(|node| match &node.body {
        Body::Bytes(_) => Vec::new(),
        Body::Children(children) => flatten(children),
    });
    nodes.iter().chain(below).collect()
}

/// The child indices that lead to each node.
fn paths(nodes: &[Node], prefix: &[usize], out: &mut Vec<Vec<usize>>) {
    for (index, node) in nodes.iter().enumerate() {
        let path = [prefix, &[index]].concat();
        if let Body::Children(children) = &node.body {
            paths(children, &path, out);
        }
        out.push(path);
    }
}

/// The children of the node at `path`, which must have some.
fn children<'a>(nodes: &'a mut Vec<Node>, path: &[usize]) -> &'a mut Vec<Node> {
    path.iter()
        .fold(nodes, |nodes, &index| match &mut nodes[index].body {
            Body::Children(children) => children,
            Body::Bytes(_) => unreachable!(),
        })
}

fn node<'a>(nodes: &'a mut Vec<Node>, path: &[usize]) -> &'a mut Node {
    let (&index, parent) = path.split_last().unwrap();
    &mut children(nodes, parent)[index]
}

/// Give every node whose value is `old` the value `new`.
fn replace_all(nodes: &mut [Node], old: &[u8], new: &Body) {
    for node in nodes {
        if node.value() == old {
            node.body = new.clone();
        } else if let Body::Children(children) = &mut node.body {
            replace_all(children, old, new);
        }
    }
}

struct Rng(u64);

impl Rng {
    /// SplitMix64, reduced to `0..bound`.
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((z ^ (z >> 31)) % bound as u64) as usize
    }

    fn pick<'a, T>(&mut self, items: &'a [T]) -> &'a T {
        &items[self.below(items.len())]
    }
}

/// A random one of `donors`, usually of the given kind.
fn pick_node<T: Borrow<Node>>(donors: &[T], kind: [u8; 3], rng: &mut Rng) -> Node {
    let alike = donors.iter().filter(|node| (*node).borrow().kind() == kind);
    let alike: Vec<_> = alike.collect();
    match alike.is_empty() || rng.below(4) == 0 {
        true => rng.pick(donors).borrow().clone(),
        false => (*rng.pick(&alike)).borrow().clone(),
    }
}

/// Mutate one node of `input`, possibly using a part of `other`.
fn edit(input: &[u8], other: &[u8], rng: &mut Rng, bytes: Option<MutateBytes>) -> Option<Vec<u8>> {
    let parse = |input| Node::parse(input, 0).filter(|nodes| !nodes.is_empty());
    let mut tree = parse(input)?;
    let mut all = Vec::new();
    paths(&tree, &[], &mut all);
    let path = rng.pick(&all).clone();
    let (&index, parent) = path.split_last()?;
    let kind = node(&mut tree, &path).kind();
    let donated = match rng.below(2) {
        0 if bytes.is_some() => pick_node(&SNIPPETS, kind, rng),
        _ => pick_node(&flatten(&parse(other)?), kind, rng),
    };

    // Names, key identifiers and whole certificates occur more than once, and
    // a chain only stays valid if the copies change together.
    let operation = rng.below(10);
    let deepest = if operation < 5 {
        path.len()
    } else {
        parent.len()
    };
    let shared = &path[..deepest.saturating_sub(rng.below(4))];
    let shared = Some(shared).filter(|shared| !shared.is_empty() && rng.below(2) == 0);
    let old = shared.map(|shared| node(&mut tree, shared).value());

    let siblings = children(&mut tree, parent);
    match (operation, bytes) {
        (0..4, Some(bytes)) => {
            let mut value = siblings[index].value();
            let size = value.len();
            value.resize(size + 72, 0);
            let size = bytes(&mut value, size, size + 72);
            value.truncate(size);
            siblings[index].body = Body::Bytes(value);
        }
        (0..5, _) => siblings[index].body = donated.body,
        (5, _) => siblings[index] = donated,
        (6, _) => siblings.insert(index + rng.below(2), donated),
        (7, _) => drop(siblings.remove(index)),
        (8, _) => {
            let other = rng.below(siblings.len());
            match rng.below(2) {
                0 => siblings.swap(index, other),
                _ => siblings.insert(other, siblings[index].clone()),
            }
        }
        _ => siblings[index].tag = *rng.pick(TAGS),
    }

    if let (Some(shared), Some(old)) = (shared, old.filter(|old| old.len() > 2)) {
        let new = node(&mut tree, shared).body.clone();
        replace_all(&mut tree, &old, &new);
    }
    Some(encode(&tree))
}

/// The body of a `fuzz_mutator!`. Some mutations ignore the structure so that
/// malformed encodings are still tried.
pub fn mutate(data: &mut [u8], size: usize, max: usize, seed: u32, bytes: MutateBytes) -> usize {
    let mut rng = Rng(seed.into());
    let input = &data[..size];
    let edited = (rng.below(16) != 0).then(|| edit(input, input, &mut rng, Some(bytes)));
    match edited.flatten().filter(|edited| edited.len() <= max) {
        Some(edited) => {
            data[..edited.len()].copy_from_slice(&edited);
            edited.len()
        }
        None => bytes(data, size, max),
    }
}

/// The body of a `fuzz_crossover!`.
pub fn crossover(first: &[u8], second: &[u8], out: &mut [u8], seed: u32) -> usize {
    let edited = edit(first, second, &mut Rng(seed.into()), None).unwrap_or_default();
    let size = edited.len().min(out.len());
    out[..size].copy_from_slice(&edited[..size]);
    size
}

/// Define the custom mutator and crossover functions of a fuzz target.
#[macro_export]
macro_rules! use_der_mutator {
    () => {
        libfuzzer_sys::fuzz_mutator!(|data: &mut [u8], size: usize, max: usize, seed: u32| {
            $crate::mutate::mutate(data, size, max, seed, libfuzzer_sys::fuzzer_mutate)
        });
        libfuzzer_sys::fuzz_crossover!(|a: &[u8], b: &[u8], out: &mut [u8], seed: u32| {
            $crate::mutate::crossover(a, b, out, seed)
        });
    };
}
