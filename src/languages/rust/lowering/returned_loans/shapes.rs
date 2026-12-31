//! Index borrowed fields while a reference is still distinct from a box.
//! Keep the declarations shared. Building an index for a tower of nested
//! enums must not materialize every prefix of the innermost loan's path.
use super::*;
use crate::instrumentation::record_deterministic_work as work;
use crate::languages::rust::{LoanCarrier, LoanPath, LoanStep, schema::Enum};
use std::sync::Arc;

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
    selected: usize,
    pub index: usize,
    field: &'a Type,
}

impl Shape<'_> {
    pub(super) fn variant(&self) -> &str {
        &self.declaration.variants[self.selected].name
    }

    fn datatype(&self) -> String {
        self.declaration
            .generic
            .as_ref()
            .unwrap_or(&self.declaration.name)
            .clone()
    }

    fn step(&self) -> LoanStep {
        LoanStep::Variant {
            datatype: self.datatype(),
            variants: self.variants.clone(),
            selected: self.selected,
            index: self.index,
        }
    }
}

pub(super) struct Slot<'a> {
    pub steps: Vec<&'a Shape<'a>>,
    pub reference: &'a Type,
}

impl Slot<'_> {
    pub(super) fn project_into(mut self, path: &mut LoanPath, mut carrier: LoanCarrier) {
        // Stop at an intact opening result, including an unknown tag.
        if self
            .steps
            .last()
            .is_some_and(|shape| shape.declaration.name == carrier.instance)
        {
            self.steps.pop();
            carrier.present = None;
        }
        // Keep an enclosing tuple field when specializing an entire product.
        path.steps
            .retain(|step| matches!(step, LoanStep::Field { .. }));
        path.carrier = (!self.steps.is_empty()).then_some(carrier);
        path.steps.extend(self.steps.into_iter().map(Shape::step));
    }
}

impl<'a> Shapes<'a> {
    pub(super) fn new(export: &'a RustExport, carriers: &BTreeMap<&str, bool>) -> Self {
        let mut shapes = BTreeMap::new();
        for decl in &export.enums {
            if !carriers.contains_key(decl.name.as_str()) || decl.has_drop {
                continue;
            }
            let mut layouts = Vec::new();
            let mut fields = Vec::new();
            for (selected, variant) in decl.variants.iter().enumerate() {
                work(1);
                layouts.push((variant.name.clone(), variant.fields.len()));
                for (index, field) in variant.fields.iter().enumerate() {
                    work(1);
                    let borrowed = match field {
                        Type::Reference { .. } => !field.is_wide_reference(),
                        Type::Enum { name } => carriers.contains_key(name.as_str()),
                        _ => false,
                    };
                    if borrowed {
                        fields.push((selected, index, field));
                    }
                }
            }
            // A single originating slot supplies one reference. An enum
            // with multiple possible slots requires separate origins.
            if let [(selected, index, field)] = fields.as_slice() {
                shapes.insert(
                    decl.name.as_str(),
                    Shape {
                        declaration: decl,
                        variants: Arc::from(layouts),
                        selected: *selected,
                        index: *index,
                        field,
                    },
                );
            }
        }
        Self(shapes)
    }

    /// Walk only the requested result. Each field contributes one guarded
    /// projection, with the declared reference (including mutability) at
    /// the end. Repeated declarations cannot lead to a leaf.
    pub(super) fn path<'b>(&'b self, ty: &'b Type) -> Result<Slot<'b>, String> {
        let mut steps = Vec::new();
        let mut ty = ty;
        while let Type::Enum { name } = ty {
            work(1);
            if steps.len() >= self.0.len() {
                return Err(NO_ORIGIN.into());
            }
            let shape = self.0.get(name.as_str()).ok_or(NO_ORIGIN)?;
            steps.push(shape);
            ty = shape.field;
        }
        if !matches!(ty, Type::Reference { .. }) || ty.is_wide_reference() {
            return Err(NO_ORIGIN.into());
        }
        Ok(Slot {
            steps,
            reference: ty,
        })
    }

    /// A constructor can enclose the entire previous result without
    /// inspecting it, as in `Ok(v.get(i))`. Follow the typed field only
    /// if the inner result still carries its own presence tag.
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
            if name != actual
                || variant != shape.variant()
                || !matches!(shape.field, Type::Enum { .. })
            {
                return Err(NO_ORIGIN.into());
            }
            value = fields.get(shape.index).ok_or(NO_ORIGIN)?;
            if let Some(local) = local(value) {
                return Ok((shape.field, local));
            }
            ty = shape.field;
        }
    }

    /// An expiry accepting an enum expects the original value, including
    /// its discriminant. It can be recovered from a different carrier if
    /// it has exactly one reference field and one empty alternative.
    pub(super) fn opening(
        &self,
        source: &str,
        reference: &Type,
        extra: &mut BTreeMap<String, Enum>,
    ) -> Result<LoanCarrier, String> {
        let shape = self.0.get(source).ok_or(NO_ORIGIN)?;
        let decl = shape.declaration;
        let selected = shape.selected;
        if decl.variants.len() != 2
            || decl.variants[selected].fields.len() != 1
            || !decl.variants[1 - selected].fields.is_empty()
            || !matches!(shape.field, Type::Reference {mutable, ..}
                if matches!(reference, Type::Reference {mutable: m, ..} if m == mutable))
            || decl.arguments.as_slice() != std::slice::from_ref(shape.field)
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
        Ok(LoanCarrier {
            instance,
            datatype: shape.datatype(),
            present: Some(decl.variants[selected].name.clone()),
            absent: decl.variants[1 - selected].name.clone(),
        })
    }
}
