//! A CA's issuance log (section 5.2) and landmark sequence (section 6.4).
//!
//! The log is stored as append-only text:
//!
//! ```text
//! pqcert-mtc-log <CA ID> <log number>
//! entry <base64 MTCLogEntry> <base64 checksum>
//! landmark <tree size> <expiry>
//! ```
//!
//! Each checksum covers the header and all entries so far. It detects damage,
//! but neither deliberate edits nor the loss of whole lines at the end.

use std::io;
use std::ops::Range;

use base64ct::{Base64, Encoding};
use der::Encode;
use getrandom::SysRng;
use sha2::Digest as _;
use x509_cert::serial_number::SerialNumber;

use super::proof::{PROOF_ALGORITHM, cosigned_subtree, entry_not_after, log_entry};
use super::tree::{covering_subtrees, inclusion_proof, leaf_hash, tree_hash};
use super::{
    Cosignature, Hash, MAX_TREE_SIZE, MtcCa, Proof, TreeHasher, TrustAnchorId, TrustedSubtree,
    parse_decimal,
};
use crate::certificate::Certificate;
use crate::encoding::encode_envelope;
use crate::error::{Error, Result};
use crate::issue::{
    IssuerFields, Template, check_issuer, check_terms, encode_tbs, key_id_extensions,
};
use crate::key::{PrivateKey, PublicKey, SIGNATURE_LEN};
use crate::verify::check_issued_by;

const CORRUPT: Error = Error::Mtc("issuance log is corrupt");

/// The in-memory state of an issuance log.
///
/// A CA must never sign two different histories of a log. Callers must hold an
/// exclusive lock from reading the log until they finish appending to it, and
/// must never restore it from an older copy.
#[derive(Debug)]
pub struct Log {
    ca: TrustAnchorId,
    number: u16,
    leaves: Vec<Hash>,
    checksum: Hash,
    /// Set while an append is in doubt: the stored log may be ahead of this one.
    is_stale: bool,
    /// The latest notAfter of any entry.
    expiry: u64,
    /// Landmark zero is implicit.
    landmarks: Vec<Landmark>,
}

#[derive(Debug)]
struct Landmark {
    tree_size: u64,
    expiry: u64,
}

impl Landmark {
    fn line(&self) -> String {
        format!("landmark {} {}\n", self.tree_size, self.expiry)
    }
}

impl Log {
    /// The stored form of a new, empty log for the Merkle Tree CA `ca`.
    pub fn create(ca: &Certificate, number: u16) -> Result<String> {
        if number == 0 {
            return Err(Error::Mtc("log number must not be zero"));
        }
        Ok(format!("pqcert-mtc-log {} {number}\n", ca_id(ca)?))
    }

    /// Read a stored log.
    pub fn read(mut reader: impl io::BufRead) -> Result<Self> {
        let mut line = String::new();
        let mut log: Option<Self> = None;
        while reader.read_line(&mut line)? > 0 {
            let complete = line.strip_suffix('\n').ok_or(Error::Mtc(
                "an append to the log was interrupted: remove its incomplete last line",
            ))?;
            let fields: Vec<_> = complete.split(' ').collect();
            match (&mut log, fields.as_slice()) {
                (None, ["pqcert-mtc-log", ca, number]) => {
                    log = Some(Self {
                        ca: ca.parse()?,
                        number: parse_decimal(number).filter(|&n| n != 0).ok_or(CORRUPT)?,
                        leaves: Vec::new(),
                        checksum: TreeHasher::digest(complete),
                        is_stale: false,
                        expiry: 0,
                        landmarks: Vec::new(),
                    });
                }
                (Some(log), ["entry", entry, checksum]) => {
                    log.push_entry(&Base64::decode_vec(entry).map_err(|_| CORRUPT)?)?;
                    if Base64::encode_string(&log.checksum) != *checksum {
                        return Err(CORRUPT);
                    }
                }
                (Some(log), ["landmark", ..]) => {
                    let next = log.next_landmark().filter(|next| next.line() == line);
                    log.landmarks.push(next.ok_or(CORRUPT)?);
                }
                _ => return Err(CORRUPT),
            }
            line.clear();
        }
        log.ok_or(CORRUPT)
    }

    fn size(&self) -> u64 {
        self.leaves.len() as u64
    }

    fn push_entry(&mut self, entry: &[u8]) -> Result<()> {
        self.expiry = self.expiry.max(entry_not_after(entry)?);
        let leaf = leaf_hash::<TreeHasher>(entry);
        self.checksum = TreeHasher::digest([self.checksum, leaf].concat());
        self.leaves.push(leaf);
        Ok(())
    }

    /// Call after updating the in-memory state. A failed append may still have
    /// reached the disk, so the log is unusable until it is read again.
    fn store(&mut self, line: &str, append: impl FnOnce(&str) -> io::Result<()>) -> Result<()> {
        self.is_stale = true;
        append(line)?;
        self.is_stale = false;
        Ok(())
    }

    fn check_fresh(&self) -> Result<()> {
        if self.is_stale {
            return Err(Error::Mtc("an append failed: read the log again"));
        }
        Ok(())
    }

    fn subtree_leaves(&self, Range { start, end }: &Range<u64>) -> Result<&[Hash]> {
        let index = |n: &u64| usize::try_from(*n).map_err(|_| CORRUPT);
        self.leaves.get(index(start)?..index(end)?).ok_or(CORRUPT)
    }

    /// Add an entry and return its standalone certificate (section 6.3).
    ///
    /// `append` must durably add the given line to the stored log. Nothing is
    /// signed unless it succeeds.
    pub fn issue(
        &mut self,
        ca_key: &PrivateKey,
        ca: &Certificate,
        public_key: &PublicKey,
        template: &Template,
        append: impl FnOnce(&str) -> io::Result<()>,
    ) -> Result<Certificate> {
        self.check_fresh()?;
        if ca_id(ca)? != self.ca {
            return Err(Error::Mtc("log belongs to a different CA"));
        }
        if self.size() >= MAX_TREE_SIZE {
            return Err(Error::Mtc("log is full"));
        }
        if public_key == ca.public_key() {
            return Err(Error::Key("the CA key must not be used for anything else"));
        }
        check_issuer(ca_key, ca, template)?;

        // Each entry is its own batch, so the covering subtree is a single leaf.
        let index = self.size();
        let mut proof = Proof {
            log_number: self.number,
            index,
            entry_extensions: Vec::new(),
            subtree: index..index.saturating_add(1),
            inclusion_proof: Vec::new(),
            // A placeholder, so that the size limit is checked before logging.
            cosignatures: self.cosignatures(vec![0; SIGNATURE_LEN]),
        };
        let issuer = IssuerFields {
            serial_number: SerialNumber::from(proof.serial()),
            algorithm: PROOF_ALGORITHM,
            name: ca.subject().clone(),
            extensions: key_id_extensions(&public_key.key_id(), ca.extensions().subject_key_id())?,
        };
        let tbs = encode_tbs(template, public_key, issuer)?;
        let unproven = assemble(&tbs, &proof)?;
        check_terms(ca, &unproven)?;
        ca_parameters(ca)?.check_serial(proof.serial())?;

        let entry = log_entry(unproven.as_x509().tbs_certificate(), &[])?;
        self.push_entry(&entry)?;
        let [entry, checksum] = [&entry[..], &self.checksum].map(Base64::encode_string);
        self.store(&format!("entry {entry} {checksum}\n"), append)?;

        let hash = tree_hash::<TreeHasher>(self.subtree_leaves(&proof.subtree)?);
        let message = cosigned_subtree(&self.ca, self.number, &proof.subtree, &hash)?;
        proof.cosignatures = self.cosignatures(ca_key.sign(&message, &mut SysRng)?);
        let cert = assemble(&tbs, &proof)?;
        check_issued_by(&cert, ca, &[])?;
        Ok(cert)
    }

    fn cosignatures(&self, signature: Vec<u8>) -> Vec<Cosignature> {
        vec![Cosignature {
            cosigner_id: self.ca.to_bytes(),
            signature,
        }]
    }

    /// A landmark expires with the last certificate it covers. `None` if the
    /// log has not grown since the last landmark.
    fn next_landmark(&self) -> Option<Landmark> {
        let previous_size = self.landmarks.last().map_or(0, |l| l.tree_size);
        (self.size() > previous_size).then_some(Landmark {
            tree_size: self.size(),
            expiry: self.expiry,
        })
    }

    /// Allocate a landmark at the current tree size, if the log has grown.
    /// `append` is as for [`Log::issue`].
    pub fn add_landmark(&mut self, append: impl FnOnce(&str) -> io::Result<()>) -> Result<()> {
        self.check_fresh()?;
        let Some(next) = self.next_landmark() else {
            return Ok(());
        };
        let line = next.line();
        self.landmarks.push(next);
        self.store(&line, append)
    }

    /// Each landmark with the interval of entries it adds.
    fn landmark_intervals(&self) -> impl Iterator<Item = (&Landmark, Range<u64>)> {
        let starts = std::iter::once(0).chain(self.landmarks.iter().map(|l| l.tree_size));
        (self.landmarks.iter().zip(starts)).map(|(l, start)| (l, start..l.tree_size))
    }

    /// The non-empty subtrees of the landmarks that have not expired at `now`.
    pub fn active_subtrees(&self, now: u64) -> Result<Vec<TrustedSubtree>> {
        self.check_fresh()?;
        self.landmark_intervals()
            .filter(|(landmark, _)| landmark.expiry >= now)
            .flat_map(|(_, interval)| covering_subtrees(interval))
            .filter(|range| !range.is_empty())
            .map(|range| {
                Ok(TrustedSubtree {
                    ca: self.ca.clone(),
                    log_number: self.number,
                    hash: tree_hash::<TreeHasher>(self.subtree_leaves(&range)?),
                    range,
                })
            })
            .collect()
    }

    /// The landmark-relative form of a certificate in this log (section 6.4.4).
    pub fn landmark_relative(&self, cert: &Certificate) -> Result<Certificate> {
        const NOT_IN_LOG: Error = Error::Mtc("certificate is not in this log");
        self.check_fresh()?;
        let original = cert.mtc_proof().ok_or(NOT_IN_LOG)?;
        let index = original.index;
        let tbs = cert.as_x509().tbs_certificate();
        let entry_hash = leaf_hash::<TreeHasher>(&log_entry(tbs, &original.entry_extensions)?);
        let logged = usize::try_from(index).ok().and_then(|i| self.leaves.get(i));
        if original.log_number != self.number || logged != Some(&entry_hash) {
            return Err(NOT_IN_LOG);
        }

        let subtree = (self.landmark_intervals())
            .find(|(_, interval)| interval.contains(&index))
            .and_then(|(_, interval)| {
                let mut subtrees = covering_subtrees(interval).into_iter();
                subtrees.find(|subtree| subtree.contains(&index))
            })
            .ok_or(Error::Mtc("no landmark covers this certificate yet"))?;
        let offset = usize::try_from(index.saturating_sub(subtree.start)).map_err(|_| CORRUPT)?;
        let proof = Proof {
            inclusion_proof: inclusion_proof::<TreeHasher>(self.subtree_leaves(&subtree)?, offset),
            subtree,
            cosignatures: Vec::new(),
            ..original.clone()
        };
        assemble(&tbs.to_der()?, &proof)
    }
}

fn ca_parameters(ca: &Certificate) -> Result<&MtcCa> {
    let extension = ca.extensions().mtc_ca.as_ref();
    let extension = extension.ok_or(Error::Mtc("certificate is not a Merkle Tree CA"))?;
    Ok(&extension.value)
}

fn ca_id(ca: &Certificate) -> Result<TrustAnchorId> {
    ca_parameters(ca)?;
    TrustAnchorId::from_name(ca.subject())
}

fn assemble(tbs: &[u8], proof: &Proof) -> Result<Certificate> {
    Certificate::from_der(&encode_envelope(tbs, PROOF_ALGORITHM, &proof.encode()?)?)
}
