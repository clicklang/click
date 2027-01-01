//! Select the operation for a record once, from its declaration. Rust
//! supplies the order (including a user method before field cleanup) in
//! the body of its generated glue. Contracts supply the effects.
//!
//! A structural enum is a value, so its active payload is part of the
//! enclosing field. A consuming operation takes care of its own contents.
//! Following its type arguments here would, for example, make a vector
//! of boxes require the same addressable glue as an inline box.

use super::*;
use crate::instrumentation::record_deterministic_work as work;

/// The strongest requirement among a declaration's fields. A source
/// method can have effects even when its receiver owns nothing.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
enum Fields {
    #[default]
    Empty,
    Parameter,
    Value,
    Place,
    RecordMethod,
}

/// How a field delegates to a checked user destructor. An enum's
/// consuming glue owns its payload. A record method needs a place.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Method {
    #[default]
    None,
    Record,
    Enum,
}

#[derive(Clone, Copy, Default)]
struct Declaration {
    method: Method,
    fields: Fields,
}

impl Declaration {
    fn record(self) -> RecordDrop {
        let has_drop = self.method == Method::Record;
        match (has_drop, self.fields) {
            (false, Fields::Empty) => RecordDrop::Nothing,
            (true, Fields::Empty) => RecordDrop::Method,
            (false, Fields::Parameter | Fields::Value) => RecordDrop::Value,
            _ => RecordDrop::Glue { has_drop },
        }
    }

    /// A parameter is supplied by the use, not by the declaration.
    /// In particular a field holding E<u32> does not drop an abstract T.
    fn embedded(self) -> Fields {
        match self.method {
            Method::Enum => Fields::Value,
            Method::Record => Fields::RecordMethod,
            Method::None if self.fields == Fields::Parameter => Fields::Empty,
            Method::None => self.fields,
        }
    }
}

#[derive(Default)]
pub(super) struct DropTypes(BTreeMap<a::TypeDeclId, Declaration>);

impl DropTypes {
    fn get(&self, id: a::TypeDeclId) -> Option<Declaration> {
        work(1);
        self.0.get(&id).copied()
    }

    pub(super) fn record(&self, id: a::TypeDeclId) -> Result<RecordDrop, String> {
        self.get(id)
            .filter(|decl| decl.method != Method::Enum)
            .map(Declaration::record)
            .ok_or_else(|| unsupported("missing record cleanup declaration"))
    }

    pub(super) fn has_value_glue(&self, id: a::TypeDeclId) -> bool {
        self.get(id).is_some_and(|decl| decl.method == Method::Enum)
    }

    pub(super) fn needs_record_method(&self, id: a::TypeDeclId) -> bool {
        self.get(id)
            .is_some_and(|decl| decl.embedded() == Fields::RecordMethod)
    }

    /// Each upgrade propagates along reverse field edges. A declaration
    /// can be upgraded only a constant number of times, even in a cycle.
    fn propagate(&mut self, owners: &BTreeMap<a::TypeDeclId, Vec<a::TypeDeclId>>) {
        work(self.0.len());
        let mut pending = self
            .0
            .iter()
            .filter_map(|(&id, entry)| (entry.embedded() != Fields::Empty).then_some(id))
            .collect::<Vec<_>>();
        while let Some(id) = pending.pop() {
            let effect = self.0[&id].embedded();
            for owner in owners.get(&id).into_iter().flatten() {
                work(1);
                let parent = self.0.entry(*owner).or_default();
                let old = parent.embedded();
                parent.fields = parent.fields.max(effect);
                if parent.embedded() != old {
                    pending.push(*owner);
                }
            }
        }
    }
}

/// An argument contributes to its parent's inline fields only if the
/// corresponding parameter occurs there. E.g. Handle<Box<T>> needs
/// different cleanup for Handle<A> containing A and one containing Vec<A>.
/// Register uses in either order, delivering each argument at most once.
type Slot = (a::TypeDeclId, a::TypeVarId);
type Field<'a> = (a::TypeDeclId, &'a a::Ty);

#[derive(Default)]
struct InlineFields<'a> {
    pending: Vec<Field<'a>>,
    visible: BTreeSet<Slot>,
    waiting: BTreeMap<Slot, Vec<Field<'a>>>,
}

impl<'a> InlineFields<'a> {
    fn supply(&mut self, slot: Slot, field: Field<'a>) {
        work(1);
        if self.visible.contains(&slot) {
            self.pending.push(field);
        } else {
            self.waiting.entry(slot).or_default().push(field);
        }
    }

    fn expose(&mut self, slot: Slot) {
        work(1);
        if self.visible.insert(slot)
            && let Some(fields) = self.waiting.remove(&slot)
        {
            work(fields.len());
            self.pending.extend(fields);
        }
    }
}

impl<'a> Adapter<'a> {
    pub(super) fn index_drop_types(&self) -> DropTypes {
        let mut declarations = DropTypes::default();
        for imp in self.krate.trait_impls.iter() {
            work(1);
            if imp.item_meta.is_local
                && self
                    .krate
                    .trait_decls
                    .get(imp.impl_trait.id)
                    .is_some_and(|tr| tr.item_meta.lang_item == Some(LangItem::Drop))
                && let Some(a::TyKind::Adt(r)) =
                    imp.impl_trait.generics.types.first().map(|t| t.kind())
            {
                declarations.0.entry(r.id).or_default().method =
                    match self.krate.type_decls.get(r.id).map(|decl| &decl.kind) {
                        Some(a::TypeDeclKind::Enum(_)) => Method::Enum,
                        _ => Method::Record,
                    };
            }
        }

        let mut fields = InlineFields::default();
        let mut copy = BTreeSet::new();
        for (id, decl) in self.krate.type_decls.iter_indexed() {
            if !decl.item_meta.is_local {
                continue;
            }
            let entry = declarations.0.entry(id).or_default();
            // A checked consuming function takes responsibility for
            // its own fields. None of its slots escape to its caller.
            if entry.method == Method::Enum {
                continue;
            }
            let bounded = self.copy_type_parameters(&decl.generics);
            for (slot, parameter) in decl.generics.types.iter_enumerated() {
                if bounded.contains(&parameter.name) {
                    copy.insert((id, slot));
                }
            }
            let mut add = |field: &'a a::Field| fields.pending.push((id, &field.ty));
            match &decl.kind {
                a::TypeDeclKind::Struct(members) => members.iter().for_each(add),
                a::TypeDeclKind::Enum(variants) => {
                    for variant in variants.iter() {
                        variant.fields.iter().for_each(&mut add);
                    }
                }
                _ => {}
            }
        }

        let mut owners = BTreeMap::<_, Vec<_>>::new();
        while let Some((id, ty)) = fields.pending.pop() {
            work(1);
            let effect = match ty.kind() {
                a::TyKind::TypeVar(a::DeBruijnVar::Bound(depth, slot)) if depth.index == 0 => {
                    if copy.contains(&(id, *slot)) {
                        continue;
                    }
                    fields.expose((id, *slot));
                    Fields::Parameter
                }
                a::TyKind::Adt(_) if let Some(owner) = self.owner_type(ty) => match owner {
                    Owner::Box(_) => Fields::Place,
                    Owner::Indexed(..) => Fields::Value,
                },
                a::TyKind::Adt(r) if self.library_enum(ty) => {
                    fields
                        .pending
                        .extend(r.generics.types.iter().map(|ty| (id, ty)));
                    continue;
                }
                a::TyKind::Adt(r) if declarations.0.contains_key(&r.id) => {
                    owners.entry(r.id).or_default().push(id);
                    for (slot, argument) in r.generics.types.iter_enumerated() {
                        fields.supply((r.id, slot), (id, argument));
                    }
                    continue;
                }
                _ => continue,
            };
            let entry = declarations.0.entry(id).or_default();
            entry.fields = entry.fields.max(effect);
        }
        declarations.propagate(&owners);
        declarations
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/languages/rust/charon/drop_types.rs");
}
