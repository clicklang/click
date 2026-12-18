//! How diagnostics print the C++ standard-library model accessors a prepared
//! program's layouts support.

use super::*;

type ModelAccessors = Vec<(&'static str, &'static [&'static str])>;

thread_local! {
    /// The C++ model accessors bound for the program being verified or
    /// expanded, each with its field path. Set for the lifetime of a prepared
    /// program's source context, so a printed accessor is one its parse binds.
    static MODEL_ACCESSORS: std::cell::RefCell<Option<std::sync::Arc<ModelAccessors>>> =
        const { std::cell::RefCell::new(None) };
}

/// Shared printing metadata retained by an error after its prepared source
/// context has unwound. Capturing it does not walk layouts or proof state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::surface) struct CapturedModelAccessors(std::sync::Arc<ModelAccessors>);

impl CapturedModelAccessors {
    pub(in crate::surface) fn capture() -> Option<Self> {
        MODEL_ACCESSORS.with(|bound| bound.borrow().clone().map(Self))
    }

    pub(in crate::surface) fn enter(&self) -> ModelAccessorScope {
        ModelAccessorScope::bind(self.0.clone())
    }
}

/// Binds the model accessors a prepared program's layouts support for
/// printing, restoring the previous binding when dropped.
pub(in crate::surface) struct ModelAccessorScope {
    previous: Option<std::sync::Arc<ModelAccessors>>,
}

impl ModelAccessorScope {
    pub(in crate::surface) fn enter(
        layouts: &BTreeMap<String, crate::languages::interface::RecordLayout>,
    ) -> Option<Self> {
        let accessors = crate::languages::cpp::standard_library::model_accessors(layouts);
        if accessors.is_empty() {
            return None;
        }
        Some(Self::bind(std::sync::Arc::new(
            accessors.into_iter().collect(),
        )))
    }

    fn bind(accessors: std::sync::Arc<ModelAccessors>) -> Self {
        let previous = MODEL_ACCESSORS.with(|bound| bound.replace(Some(accessors)));
        Self { previous }
    }
}

impl Drop for ModelAccessorScope {
    fn drop(&mut self) {
        MODEL_ACCESSORS.with(|bound| *bound.borrow_mut() = std::mem::take(&mut self.previous));
    }
}

/// `std_array_data(a)` for the field place `a._M_elems`, when `field` (a
/// dotted path such as `_M_extent._M_extent_value`) is a bound accessor's
/// path: a place a typed read names is printed as the sidecar writes it.
pub(super) fn describe_model_field_place(base: &str, field: &str) -> Option<String> {
    MODEL_ACCESSORS.with(|bound| {
        let bound = bound.borrow();
        let bound = bound.as_ref()?;
        let path = field.split('.').collect::<Vec<_>>();
        let (accessor, _) = bound
            .iter()
            .find(|(_, bound_path)| *bound_path == path.as_slice())?;
        Some(format!("{accessor}({base})"))
    })
}

/// Names a read address through a bound model accessor only when the
/// receiver's own layout identifies the exact scalar field at that address.
pub(super) fn describe_model_field_at(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
) -> Option<(String, ProgramType)> {
    MODEL_ACCESSORS.with(|bound| {
        let bound = bound.borrow();
        let bound = bound.as_ref()?;
        if bound.is_empty() {
            return None;
        }
        for (parameter, argument) in parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
        {
            let source = parameter
                .struct_name()
                .is_none()
                .then(|| {
                    crate::surface::proof_diagnostics::render::ambient_source_parameter(
                        parameter.name(),
                    )
                })
                .flatten();
            let parameter = source.as_ref().unwrap_or(parameter);
            if !parameter
                .struct_name()
                .is_some_and(|name| name.starts_with("span__"))
            {
                continue;
            }
            let Some(base) = argument.pointer_literal() else {
                continue;
            };
            let Some(layout) = parameter
                .pointee_struct_layout()
                .or_else(|| parameter.struct_layout())
            else {
                continue;
            };
            let fields = layout.to_kernel_aggregate_layout();
            for (accessor, path) in bound.iter() {
                let field_path = path.join(".");
                let Some(field) = fields
                    .fields()
                    .iter()
                    .find(|field| field.name() == field_path)
                else {
                    continue;
                };
                let expected = base.address().offset_by_bytes(field.offset_bytes());
                if expected.base != pointer.base
                    || !crate::kernel::offsets_have_same_canonical_form(
                        &expected.offset,
                        &pointer.offset,
                    )
                {
                    continue;
                }
                let receiver = object_at_address(parameter.name()).unwrap_or(parameter.name());
                return Some((format!("{accessor}({receiver})"), field.program_type()));
            }
        }
        None
    })
}

/// `std_span_size(span)` for the field chain `span._M_extent._M_extent_value`
/// when that chain is a bound accessor's path: a written proof names the
/// standard type's model, and the parse rewrites it back to the same path.
pub(super) fn describe_model_accessor(expression: &SyntaxTerm) -> Option<String> {
    describe_model_path(expression, None)
}

/// A resource segment stores its final field separately from its base.
pub(super) fn describe_model_segment_field(base: &SyntaxTerm, field: &str) -> Option<String> {
    describe_model_path(base, Some(field))
}

fn describe_model_path(mut root: &SyntaxTerm, final_field: Option<&str>) -> Option<String> {
    MODEL_ACCESSORS.with(|bound| {
        let bound = bound.borrow();
        let bound = bound.as_ref()?;
        if bound.is_empty() {
            return None;
        }
        let mut path: Vec<_> = final_field
            .into_iter()
            .flat_map(|field| field.rsplit('.'))
            .collect();
        while let SyntaxTerm::Field { base, field, .. } = root {
            // A raised layout leaf can carry the entire dotted path.
            path.extend(field.rsplit('.'));
            root = base;
        }
        path.reverse();
        let (accessor, _) = bound
            .iter()
            .find(|(_, bound_path)| *bound_path == path.as_slice())?;
        // A reference parameter's carrier prints as `&span`; the accessor
        // takes the referent, as a written field access does.
        let root = describe_contract_expression(root);
        let root = object_at_address(&root).map_or(root.clone(), str::to_string);
        Some(format!("{accessor}({root})"))
    })
}
