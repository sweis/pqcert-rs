//! Properties of distinguished names and their text form.

use pqcert::der::asn1::ObjectIdentifier;
use pqcert::der::oid::db::{DB, rfc4519::DN_QUALIFIER};
use pqcert::parse_name;
use pqcert::x509_cert::name::Name;

use crate::require;

/// The sorted attributes of each RDN, ignoring string types.
fn attributes(name: &Name) -> Vec<Vec<(ObjectIdentifier, &[u8])>> {
    let rdns = name.iter_rdn().map(|rdn| {
        let mut attributes: Vec<_> = rdn.iter().map(|a| (a.oid, a.value.value())).collect();
        attributes.sort();
        attributes
    });
    rdns.collect()
}

/// What an operator reads must parse back to the same name.
pub fn require_unambiguous(name: &Name) {
    if name.is_empty() {
        return;
    }
    let again = parse_name(&name.to_string());
    let has = |property: fn(ObjectIdentifier) -> bool| name.iter().any(|a| property(a.oid));
    let rule = if has(|oid| ObjectIdentifier::from_arcs(oid.arcs()) != Ok(oid)) {
        "OIDs are displayed exactly"
    } else if has(|oid| oid == DN_QUALIFIER) {
        "a displayed dnQualifier parses"
    } else if has(|oid| (DB.find_names_for_oid(oid)).any(|n| DB.by_name(n) != Some(&oid))) {
        "OID names are unique"
    } else {
        "a displayed name parses to the same name"
    };
    require(
        again.is_ok_and(|again| attributes(&again) == attributes(name)),
        rule,
    );
}
