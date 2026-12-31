//! Index what the variants of the crate's enums own. Dropping a struct drops
//! what an enum field holds, so a struct with such a field needs the same
//! cleanup as one that holds the box or the vector itself.

use super::*;
use crate::languages::rust::standard_library::IndexedOwner;

#[derive(Default)]
pub(super) struct PayloadOwners {
    boxes: BTreeSet<a::TypeDeclId>,
    collections: BTreeMap<a::TypeDeclId, IndexedOwner>,
}

enum Payload {
    Box,
    Collection(IndexedOwner),
    /// A crate enum, or a crate struct embedded in a variant.
    Crate(a::TypeDeclId),
    Parameter,
}

impl Adapter<'_> {
    pub(super) fn payload_owners(&self) -> PayloadOwners {
        let mut boxes = BTreeMap::new();
        let mut collections = BTreeMap::new();
        // Reverse edges, so that all owners share one traversal.
        let mut owners = BTreeMap::<_, Vec<_>>::new();
        for (id, decl) in self.krate.type_decls.iter_indexed() {
            if !decl.item_meta.is_local {
                continue;
            }
            let mut record = |field: &a::Field| {
                self.visit_payloads(&field.ty, |payload| match payload {
                    Payload::Box => {
                        boxes.insert(id, ());
                    }
                    Payload::Collection(owner) => {
                        collections.entry(id).or_insert(owner);
                    }
                    Payload::Crate(held) => owners.entry(held).or_default().push(id),
                    // A use of this type names the argument.
                    Payload::Parameter => {}
                });
            };
            match &decl.kind {
                a::TypeDeclKind::Struct(fields) => fields.iter().for_each(record),
                a::TypeDeclKind::Enum(variants) => {
                    for variant in variants.iter() {
                        variant.fields.iter().for_each(&mut record);
                    }
                }
                _ => {}
            }
        }
        PayloadOwners {
            boxes: owned_through(boxes, &owners).into_keys().collect(),
            collections: owned_through(collections, &owners),
        }
    }

    /// Whether dropping a field of type `ty` frees a box: the field is one,
    /// or an enum with a variant that holds one.
    pub(super) fn holds_box(&self, ty: &a::Ty) -> bool {
        let mut found = false;
        self.visit_held(ty, |payload| {
            found |= match payload {
                Payload::Box => true,
                Payload::Crate(id) => self.payload_owners.boxes.contains(&id),
                Payload::Collection(_) | Payload::Parameter => false,
            }
        });
        found
    }

    /// The indexed owner that dropping a field of type `ty` cleans up, the
    /// field itself or what an enum's variant holds.
    pub(super) fn held_collection(&self, ty: &a::Ty) -> Option<IndexedOwner> {
        let mut found = None;
        self.visit_held(ty, |payload| {
            found = found.or(match payload {
                Payload::Collection(owner) => Some(owner),
                Payload::Crate(id) => self.payload_owners.collections.get(&id).copied(),
                Payload::Box | Payload::Parameter => None,
            });
        });
        found
    }

    /// Whether a field of type `ty` holds a value of a type parameter.
    pub(super) fn holds_parameter(&self, ty: &a::Ty) -> bool {
        let mut found = false;
        self.visit_held(ty, |payload| found |= matches!(payload, Payload::Parameter));
        found
    }

    /// A struct in a struct is a place of its own, with its own cleanup. Only
    /// an enum's payloads are part of the field's value.
    fn visit_held(&self, ty: &a::Ty, visit: impl FnMut(Payload)) {
        let record = matches!(ty.kind(), a::TyKind::Adt(r)
            if matches!(self.crate_type(r.id), Some(a::TypeDeclKind::Struct(_))));
        if !record {
            self.visit_payloads(ty, visit);
        }
    }

    fn crate_type(&self, id: a::TypeDeclId) -> Option<&a::TypeDeclKind> {
        let decl = self.krate.type_decls.get(id)?;
        decl.item_meta.is_local.then_some(&decl.kind)
    }

    /// What a value of type `ty` holds in place. Never look through an opaque
    /// owner: a box and a vector clean up their own contents.
    fn visit_payloads(&self, ty: &a::Ty, mut visit: impl FnMut(Payload)) {
        let mut pending = vec![ty];
        while let Some(ty) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let r = match ty.kind() {
                a::TyKind::Adt(r) => r,
                a::TyKind::TypeVar(_) => {
                    visit(Payload::Parameter);
                    continue;
                }
                _ => continue,
            };
            if r.builtin == Some(a::BuiltinAdt::Box) {
                visit(Payload::Box);
            } else if let Some((owner, _)) = self.indexed_type(ty) {
                visit(Payload::Collection(owner));
            } else if self.library_enum(ty) {
                pending.extend(r.generics.types.iter());
            } else if self.crate_type(r.id).is_some() {
                visit(Payload::Crate(r.id));
                pending.extend(r.generics.types.iter());
            }
        }
    }
}

/// Every type that holds a seed's value, itself or through the types it
/// holds in place. Each owning edge is followed once.
fn owned_through<T: Copy>(
    mut found: BTreeMap<a::TypeDeclId, T>,
    owners: &BTreeMap<a::TypeDeclId, Vec<a::TypeDeclId>>,
) -> BTreeMap<a::TypeDeclId, T> {
    let mut pending = found
        .iter()
        .map(|(id, value)| (*id, *value))
        .collect::<Vec<_>>();
    while let Some((id, value)) = pending.pop() {
        for owner in owners.get(&id).into_iter().flatten() {
            crate::instrumentation::record_deterministic_work(1);
            if let std::collections::btree_map::Entry::Vacant(entry) = found.entry(*owner) {
                entry.insert(value);
                pending.push((*owner, value));
            }
        }
    }
    found
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/languages/rust/charon/payload_owners.rs");
}
