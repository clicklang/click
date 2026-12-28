//! Index what can invoke a local Drop implementation. A type parameter
//! may swallow an owner's resources but cannot hide user code, including
//! code reached through the fields of an otherwise ordinary enum.

use super::*;

pub(super) struct DropTypes {
    pub(super) explicit: BTreeSet<a::TypeDeclId>,
    pub(super) through_fields: BTreeSet<a::TypeDeclId>,
}

impl DropTypes {
    pub(super) fn of(krate: &a::TranslatedCrate) -> Self {
        let explicit = krate
            .trait_impls
            .iter()
            .filter(|imp| {
                imp.item_meta.is_local
                    && krate
                        .trait_decls
                        .get(imp.impl_trait.id)
                        .is_some_and(|tr| tr.item_meta.lang_item == Some(LangItem::Drop))
            })
            .filter_map(|imp| match imp.impl_trait.generics.types.first()?.kind() {
                a::TyKind::Adt(r) => Some(r.id),
                _ => None,
            })
            .collect::<BTreeSet<_>>();
        if explicit.is_empty() {
            return Self {
                explicit,
                through_fields: BTreeSet::new(),
            };
        }
        // Reverse edges let all owners share one traversal, even
        // when a declaration occurs in multiple variants or a cycle.
        let mut owners = BTreeMap::<_, Vec<_>>::new();
        for (id, decl) in krate.type_decls.iter_indexed() {
            if !decl.item_meta.is_local {
                continue;
            }
            let mut record = |field: &a::Field| {
                let mut pending = vec![&field.ty];
                while let Some(ty) = pending.pop() {
                    crate::instrumentation::record_deterministic_work(1);
                    if let a::TyKind::Adt(r) = ty.kind() {
                        owners.entry(r.id).or_default().push(id);
                        pending.extend(r.generics.types.iter());
                    }
                }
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
        let through_fields = owning_types(&explicit, owners);
        Self {
            explicit,
            through_fields,
        }
    }
}

fn owning_types(
    explicit: &BTreeSet<a::TypeDeclId>,
    mut owners: BTreeMap<a::TypeDeclId, Vec<a::TypeDeclId>>,
) -> BTreeSet<a::TypeDeclId> {
    let mut through_fields = BTreeSet::new();
    let mut pending = explicit.iter().copied().collect::<Vec<_>>();
    while let Some(id) = pending.pop() {
        for owner in owners.remove(&id).into_iter().flatten() {
            crate::instrumentation::record_deterministic_work(1);
            if through_fields.insert(owner) {
                pending.push(owner);
            }
        }
    }
    through_fields
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/languages/rust/charon/drop_types.rs");
}
