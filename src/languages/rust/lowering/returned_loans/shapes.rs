//! Index borrowed fields while a reference is still distinct from a box.
//! Keep the declarations shared. Building an index for a tower of nested
//! enums must not materialize every prefix of the innermost loan's path.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::kernel::ProjectionCase;
use crate::languages::rust::loans::{LoanEnum, LoanVariants};
use crate::languages::rust::{LoanCarrier, schema::Enum};
use std::{
    cell::{OnceCell, RefCell},
    sync::Arc,
};

/// An entry says that a value carries a reference. Its bit says whether
/// any such reference is exclusive. Propagate each bit at most once per
/// edge, independent of declaration order (including recursive inputs).
pub(super) fn carriers(export: &RustExport) -> BTreeMap<&str, bool> {
    let mut parents = BTreeMap::<&str, Vec<&str>>::new();
    let mut pending = Vec::new();
    for item in &export.enums {
        for field in item.variants.iter().flat_map(|v| &v.fields) {
            work(1);
            match field {
                Type::Reference { mutable, .. } if !field.is_wide_reference() => {
                    pending.push((item.name.as_str(), *mutable))
                }
                Type::Enum { name } => parents.entry(name).or_default().push(&item.name),
                _ => {}
            }
        }
    }
    let mut result = BTreeMap::new();
    while let Some((name, mutable)) = pending.pop() {
        work(1);
        match result.entry(name) {
            std::collections::btree_map::Entry::Vacant(entry) => {
                entry.insert(mutable);
            }
            std::collections::btree_map::Entry::Occupied(mut entry) if mutable && !*entry.get() => {
                entry.insert(true);
            }
            _ => continue,
        }
        if let Some(outer) = parents.get(name) {
            pending.extend(outer.iter().map(|&parent| (parent, mutable)));
        }
    }
    result
}

#[derive(Default)]
pub(super) struct Shapes<'a>(BTreeMap<&'a str, Shape<'a>>);

pub(super) struct Shape<'a> {
    pub declaration: &'a Enum,
    variants: Arc<[(String, usize)]>,
    /// One match arm per variant and one binder per field.
    match_size: usize,
    pub fields: BTreeMap<&'a str, Field<'a>>,
    reference: OnceCell<&'a Type>,
    // Specialization is local to this declaration and the original
    // carrier. Forwarding does not rebuild a match or copy all its arms.
    projections: RefCell<BTreeMap<Option<String>, Arc<LoanVariants>>>,
}

pub(super) struct Field<'a> {
    pub variant: usize,
    pub index: usize,
    pub ty: &'a Type,
}

impl Shape<'_> {
    fn datatype(&self) -> String {
        self.declaration
            .generic
            .as_ref()
            .unwrap_or(&self.declaration.name)
            .clone()
    }
}

impl<'a> Shapes<'a> {
    pub(super) fn new(export: &'a RustExport, carriers: &BTreeMap<&str, bool>) -> Self {
        let mut shapes = BTreeMap::new();
        'declaration: for decl in &export.enums {
            if !carriers.contains_key(decl.name.as_str()) || decl.has_drop {
                continue;
            }
            let mut layouts = Vec::new();
            let mut match_size = decl.variants.len();
            let mut fields = BTreeMap::new();
            for (selected, variant) in decl.variants.iter().enumerate() {
                work(1);
                match_size += variant.fields.len();
                layouts.push((variant.name.clone(), variant.fields.len()));
                for (index, ty) in variant.fields.iter().enumerate() {
                    work(1);
                    let borrowed = match ty {
                        Type::Reference { .. } => !ty.is_wide_reference(),
                        Type::Enum { name } => carriers.contains_key(name.as_str()),
                        _ => false,
                    };
                    // Alternatives are exclusive. Two fields in one
                    // constructor would need two simultaneous origins.
                    if borrowed
                        && fields
                            .insert(
                                variant.name.as_str(),
                                Field {
                                    variant: selected,
                                    index,
                                    ty,
                                },
                            )
                            .is_some()
                    {
                        continue 'declaration;
                    }
                }
            }
            if !fields.is_empty() {
                shapes.insert(
                    decl.name.as_str(),
                    Shape {
                        declaration: decl,
                        variants: layouts.into(),
                        match_size,
                        fields,
                        reference: OnceCell::new(),
                        projections: RefCell::default(),
                    },
                );
            }
        }
        Self(shapes)
    }

    pub(super) fn get(&self, ty: &Type) -> Result<&Shape<'a>, String> {
        let Type::Enum { name } = ty else {
            return Err(NO_ORIGIN.into());
        };
        self.0.get(name.as_str()).ok_or_else(|| NO_ORIGIN.into())
    }

    /// Select the candidate reference type. The exhaustive projection
    /// below checks every alternative against that same complete type.
    pub(super) fn reference<'b>(&'b self, ty: &'b Type) -> Result<&'b Type, String> {
        if matches!(ty, Type::Reference { .. }) && !ty.is_wide_reference() {
            return Ok(ty);
        }
        let mut current = self.get(ty)?;
        let mut pending = Vec::new();
        let reference = loop {
            work(1);
            if let Some(&known) = current.reference.get() {
                break known;
            }
            if pending.len() == self.0.len() {
                return Err(NO_ORIGIN.into());
            }
            pending.push(current);
            let field = current.fields.first_key_value().ok_or(NO_ORIGIN)?.1.ty;
            if matches!(field, Type::Reference { .. }) && !field.is_wide_reference() {
                break field;
            }
            current = self.get(field)?;
        };
        // A chain of forwarders needs each declaration's candidate
        // once, regardless of how often it appears in a result.
        for shape in pending {
            shape.reference.get_or_init(|| reference);
        }
        Ok(reference)
    }

    /// Compile one total match per occurrence in the output. A field
    /// carrying the entire original opening result passes through, even
    /// when its own tag is unknown. Never project an inactive field.
    pub(super) fn projection(
        &self,
        ty: &Type,
        carrier: LoanCarrier,
    ) -> Result<Option<Arc<LoanVariants>>, String> {
        let root = self.get(ty)?;
        // A shape has one reference type. Only a repacked result needs
        // the original sum's instance as a further specialization key.
        let key = match &carrier {
            LoanCarrier::Field => None,
            LoanCarrier::Repack { ty, .. } => Some(ty.instance.clone()),
        };
        if key.as_ref() == Some(&root.declaration.name) {
            return Ok(None);
        }
        let cached = root.projections.borrow().get(&key).cloned();
        if let Some(known) = cached {
            return Ok(Some(known));
        }
        let reference = self.reference(ty)?;
        let mut pending = vec![(root, 0usize)];
        // The first match on each declaration is bounded by the input.
        // Charge repeated expansions before scheduling them, so a small
        // graph that branches into the same enum cannot grow exponentially.
        use crate::languages::rust::loans::MAX_OPERATIONS;
        const TOO_LARGE: &str =
            "unsupported Rust construct: borrowed result exceeds the expanded match limit";
        let mut scheduled = BTreeSet::from([root.declaration.name.as_str()]);
        let mut remaining = MAX_OPERATIONS;
        let mut tree = Vec::new();
        while let Some(&(shape, depth)) = pending.get(tree.len()) {
            if depth >= self.0.len() {
                return Err(NO_ORIGIN.into());
            }
            if depth >= MAX_OPERATIONS {
                return Err(TOO_LARGE.into());
            }
            work(1 + shape.variants.len());
            let mut cases = vec![ProjectionCase::Empty; shape.variants.len()];
            for (name, _) in shape.variants.iter() {
                let Some(slot) = shape.fields.get(name.as_str()) else {
                    if key.is_none() {
                        // A bare reference has no absent constructor.
                        // Never invent a pointer for a data-only arm.
                        return Err(NO_ORIGIN.into());
                    }
                    continue;
                };
                let field = slot.index;
                cases[slot.variant] = match slot.ty {
                    ty if ty == reference => {
                        if key.is_some() {
                            ProjectionCase::Wrap(field)
                        } else {
                            ProjectionCase::Pass(field)
                        }
                    }
                    Type::Enum { name } if Some(name) == key.as_ref() => {
                        ProjectionCase::Pass(field)
                    }
                    nested @ Type::Enum { .. } => {
                        let child = self.get(nested)?;
                        if !scheduled.insert(child.declaration.name.as_str()) {
                            remaining = remaining.checked_sub(child.match_size).ok_or(TOO_LARGE)?;
                        }
                        let node = pending.len();
                        pending.push((child, depth + 1));
                        ProjectionCase::Nested { field, node }
                    }
                    _ => return Err(NO_ORIGIN.into()),
                };
            }
            tree.push(ProjectionNode {
                datatype: shape.datatype(),
                variants: shape.variants.clone(),
                cases: cases.into(),
            });
        }
        let projection = Arc::new(LoanVariants {
            nodes: tree.into(),
            carrier,
        });
        root.projections
            .borrow_mut()
            .insert(key, projection.clone());
        Ok(Some(projection))
    }

    /// Follow the carrying field of a constructor to the entire previous
    /// result. The projection checks all alternatives at the signature.
    pub(super) fn enclosed<'b>(
        &self,
        ty: &Type,
        mut value: &'b E,
    ) -> Result<(&'a Type, &'b MirLocalId), String> {
        let mut ty = ty;
        loop {
            work(1);
            let Type::Enum { name } = ty else {
                return Err(NO_ORIGIN.into());
            };
            let shape = self.0.get(name.as_str()).ok_or(NO_ORIGIN)?;
            let E::EnumConstruct {
                name: actual,
                variant,
                fields,
            } = value
            else {
                return Err(NO_ORIGIN.into());
            };
            let slot = shape.fields.get(variant.as_str()).ok_or(NO_ORIGIN)?;
            if name != actual {
                return Err(NO_ORIGIN.into());
            }
            value = fields.get(slot.index).ok_or(NO_ORIGIN)?;
            if let Some(local) = local(value) {
                return Ok((slot.ty, local));
            }
            ty = slot.ty;
        }
    }

    /// Recover the type that the original expiry accepts. A reference
    /// needs a total field projection. An enum also needs its presence
    /// tag, determined by one reference field and one empty alternative.
    pub(super) fn opening(
        &self,
        source: &Type,
        reference: &Type,
        extra: &mut BTreeMap<String, Enum>,
    ) -> Result<LoanCarrier, String> {
        if let Type::Reference { mutable, .. } = source {
            if source.is_wide_reference()
                || !matches!(reference, Type::Reference { mutable: m, .. } if m == mutable)
            {
                return Err(NO_ORIGIN.into());
            }
            return Ok(LoanCarrier::Field);
        }
        let shape = self.get(source)?;
        let decl = shape.declaration;
        let slot = shape.fields.first_key_value().ok_or(NO_ORIGIN)?.1;
        let selected = slot.variant;
        if decl.variants.len() != 2
            || decl.variants[selected].fields.len() != 1
            || !decl.variants[1 - selected].fields.is_empty()
            || !matches!(slot.ty, Type::Reference {mutable, ..}
                if matches!(reference, Type::Reference {mutable: m, ..} if m == mutable))
            || decl.arguments.as_slice() != std::slice::from_ref(slot.ty)
        {
            return Err(NO_ORIGIN.into());
        }
        // An instance used only via a wrapper has no source call that
        // would otherwise have imported the companion's argument type.
        let mut instance = names::split_type_arguments(&decl.name).0;
        names::push_type_argument(
            &mut instance,
            &reference.enum_argument_name().ok_or(NO_ORIGIN)?,
        );
        if !self.0.contains_key(instance.as_str()) {
            extra.entry(instance.clone()).or_insert_with(|| {
                let mut specialized = decl.clone();
                specialized.name.clone_from(&instance);
                specialized.arguments[0] = reference.clone();
                specialized.variants[selected].fields[0] = reference.clone();
                specialized
            });
        }
        Ok(LoanCarrier::Repack {
            ty: LoanEnum {
                instance,
                datatype: shape.datatype(),
            },
            present: decl.variants[selected].name.clone(),
            absent: decl.variants[1 - selected].name.clone(),
        })
    }
}
