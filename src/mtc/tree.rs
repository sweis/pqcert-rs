//! Merkle trees (RFC 9162 section 2.1) and subtrees (section 4).

use std::ops::Range;

use sha2::digest::{Digest, Output};

pub(crate) fn leaf_hash<D: Digest>(entry: &[u8]) -> Output<D> {
    D::new().chain_update([0]).chain_update(entry).finalize()
}

fn node_hash<D: Digest>(left: &[u8], right: &[u8]) -> Output<D> {
    let hasher = D::new().chain_update([1]);
    hasher.chain_update(left).chain_update(right).finalize()
}

/// Section 4.1.
pub(crate) fn is_valid_subtree(&Range { start, end }: &Range<u64>) -> bool {
    end.checked_sub(start).is_some_and(|size| {
        size.checked_next_power_of_two()
            .map_or(start == 0, |alignment| start.is_multiple_of(alignment))
    })
}

/// Split at the largest power of two smaller than the length. `None` for
/// fewer than two leaves.
fn split<T>(leaves: &[T]) -> Option<(&[T], &[T])> {
    let left_len = leaves.len().next_power_of_two() / 2;
    leaves.split_at_checked(left_len).filter(|_| left_len > 0)
}

/// The Merkle Tree Hash of a list of leaf hashes.
pub(crate) fn tree_hash<D: Digest>(leaves: &[Output<D>]) -> Output<D> {
    match (split(leaves), leaves) {
        (Some((left, right)), _) => node_hash::<D>(&tree_hash::<D>(left), &tree_hash::<D>(right)),
        (None, [leaf, ..]) => leaf.clone(),
        (None, []) => D::digest([]),
    }
}

/// The inclusion proof for `leaves[index]`, as concatenated hashes.
pub(crate) fn inclusion_proof<D: Digest>(leaves: &[Output<D>], index: usize) -> Vec<u8> {
    let Some((left, right)) = split(leaves) else {
        return Vec::new();
    };
    let (mut proof, sibling) = match index.checked_sub(left.len()) {
        None => (inclusion_proof::<D>(left, index), right),
        Some(index) => (inclusion_proof::<D>(right, index), left),
    };
    proof.extend(tree_hash::<D>(sibling));
    proof
}

/// Section 4.3.2: compute the subtree hash that `proof` implies.
pub(crate) fn evaluate_inclusion_proof<D: Digest>(
    subtree: &Range<u64>,
    index: u64,
    entry_hash: &Output<D>,
    proof: &[u8],
) -> Option<Output<D>> {
    let hashes = proof.chunks_exact(<D as Digest>::output_size());
    if !is_valid_subtree(subtree) || !subtree.contains(&index) || !hashes.remainder().is_empty() {
        return None;
    }
    let mut node = index.checked_sub(subtree.start)?;
    let mut last = subtree.end.checked_sub(subtree.start)?.checked_sub(1)?;
    let mut hash = entry_hash.clone();
    for sibling in hashes {
        if last == 0 {
            return None;
        }
        if node & 1 == 1 || node == last {
            hash = node_hash::<D>(sibling, &hash);
            // `node` is odd or equal to the non-zero `last`, so it has a set bit.
            let shift = node.trailing_zeros();
            (node, last) = (node >> shift, last >> shift);
        } else {
            hash = node_hash::<D>(&hash, sibling);
        }
        (node, last) = (node >> 1, last >> 1);
    }
    (last == 0).then_some(hash)
}

/// Section 4.5.1: two subtrees that cover `start..end`.
pub(crate) fn covering_subtrees(Range { start, end }: Range<u64>) -> [Range<u64>; 2] {
    let last = end.saturating_sub(1);
    if last <= start {
        return [start..end, end..end];
    }
    let low_bits = |count: u32| !(u64::MAX << count);
    let mask = low_bits((start ^ last).ilog2());
    let mid = last & !mask;
    let left_height = (!start & mask).checked_ilog2();
    let left_start = start & !left_height.map_or(0, |bit| low_bits(bit) << 1 | 1);
    [left_start..mid, mid..end]
}

/// Appendix C of the draft.
#[cfg(test)]
#[allow(clippy::arithmetic_side_effects)]
mod tests {
    use base64ct::{Base64, Encoding};
    use sha2::Sha256;

    use super::*;

    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    fn leaves() -> Vec<Output<Sha256>> {
        (0..=130).map(|i| leaf_hash::<Sha256>(&[i])).collect()
    }

    fn intervals() -> impl Iterator<Item = Range<u64>> {
        (0..=130).flat_map(|end| (0..=end).map(move |start| start..end))
    }

    fn slice<'a, T>(items: &'a [T], range: &Range<u64>) -> &'a [T] {
        &items[range.start as usize..range.end as usize]
    }

    fn accumulate(lines: impl Iterator<Item = String>) -> String {
        hex(&lines.fold(Sha256::new(), Digest::chain_update).finalize())
    }

    #[test]
    fn subtree_hashes() {
        let leaves = leaves();
        let lines = intervals().filter(is_valid_subtree).map(|r| {
            let hash = tree_hash::<Sha256>(slice(&leaves, &r));
            format!("[{}, {}) {}\n", r.start, r.end, hex(&hash))
        });
        assert_eq!(
            accumulate(lines),
            "b82806ad4265bb151c1119c0f4db437bb4d1a1f887b3a7fba1cd4ebf552e3e81"
        );
    }

    #[test]
    fn inclusion_proofs() {
        let leaves = leaves();
        let mut lines = Vec::new();
        for r in intervals().filter(is_valid_subtree) {
            let subtree = slice(&leaves, &r);
            let expected = tree_hash::<Sha256>(subtree);
            for (offset, leaf) in subtree.iter().enumerate() {
                let index = r.start + offset as u64;
                let proof = inclusion_proof::<Sha256>(subtree, offset);
                let evaluate = |p: &[u8]| evaluate_inclusion_proof::<Sha256>(&r, index, leaf, p);
                assert_eq!(evaluate(&proof), Some(expected));
                for extra in [1, 32] {
                    assert_eq!(evaluate(&[&proof[..], &vec![0; extra]].concat()), None);
                    if !proof.is_empty() {
                        assert_eq!(evaluate(&proof[..proof.len() - extra]), None);
                    }
                }
                let hashes: String = proof.chunks(32).map(|h| format!(" {}", hex(h))).collect();
                lines.push(format!("{index} [{}, {}){hashes}\n", r.start, r.end));
            }
        }
        assert_eq!(
            accumulate(lines.into_iter()),
            "ac2a8f989e44d99e399db448050ff5f19757df53cfb716aa81015d3955d8163f"
        );
    }

    #[test]
    fn covering() {
        let lines = intervals().map(|r| {
            let [a, b] = covering_subtrees(r);
            format!("[{}, {}) [{}, {})\n", a.start, a.end, b.start, b.end)
        });
        assert_eq!(
            accumulate(lines),
            "7fd9c8b926e9d2b5cf831560e8ce295a5ef97ad5c5ede4ea0dea28a8c8fc8bb0"
        );

        const MAX: u64 = u64::MAX;
        for (start, end, left_start, mid) in [
            (0, 1 << 47, 0, 1 << 46),
            (0x5 << 44, 0xd << 44, 0x4 << 44, 0x8 << 44),
            ((1 << 47) - 1, (1 << 47) + 1, (1 << 47) - 1, 1 << 47),
            (0x5 << 60, 0xd << 60, 0x4 << 60, 0x8 << 60),
            ((1 << 63) - 1, (1 << 63) + 1, (1 << 63) - 1, 1 << 63),
            (MAX - 1, MAX, MAX - 1, MAX),
            (MAX, MAX, MAX, MAX),
        ] {
            assert_eq!(covering_subtrees(start..end), [left_start..mid, mid..end]);
        }
    }

    #[test]
    fn large_subtrees() {
        for bits in [48, 63, 64] {
            for end in [(1 << (bits - 1)) + 1, u64::MAX >> (64 - bits)] {
                assert!(is_valid_subtree(&(0..end)));
                assert!(!is_valid_subtree(&(1 << (bits - 2)..end)));
            }
        }

        let vectors = include_str!("../../testdata/mtc/large_inclusion_proofs.tsv");
        for line in vectors.lines() {
            let fields: Vec<_> = line.split('\t').collect();
            let number = |i: usize| fields[i].parse::<u64>().unwrap();
            let bytes = |i: usize| Base64::decode_vec(fields[i]).unwrap();
            let entry_hash = bytes(3).as_slice().try_into().unwrap();
            let subtree = number(1)..number(2);
            let hash =
                evaluate_inclusion_proof::<Sha256>(&subtree, number(0), &entry_hash, &bytes(5));
            assert_eq!(hash.unwrap().as_slice(), bytes(4));
        }
    }
}
