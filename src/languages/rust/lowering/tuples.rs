//! Rust tuple program values (`design/tuples.md`, step T2): a value of a
//! tuple type is the value of Click's built-in tuple datatype of that arity
//! at its components' types, so a tuple a body builds, copies and projects
//! is the same value a contract's `(a, b)` and `t.0` name. Construction is
//! the datatype's one constructor and a component read its field.
use super::*;

/// The kernel type of component `component` of a tuple: a scalar, or a
/// shared slice, one wide value.
fn component_type(component: &Type) -> Result<ProgramType, String> {
    if let Some(slice) = shared_slice_type(component)? {
        return Ok(slice);
    }
    let interface_type = scalar_type(component)?;
    if interface_type == InterfaceType::Void
        || interface_type.is_pointer()
        || matches!(
            component,
            Type::Tuple { .. } | Type::Enum { .. } | Type::Vec { .. }
        )
    {
        return Err(
            "unsupported Rust construct: a tuple component other than an integer, a `bool` \
             or a shared slice"
                .into(),
        );
    }
    Ok(interface_type.to_kernel_type())
}

/// The type a value of the tuple of `components` has.
pub(super) fn tuple_type(components: &[Type]) -> Result<TypeParameterName, String> {
    let components = components
        .iter()
        .map(component_type)
        .collect::<Result<Vec<_>, _>>()?;
    Ok(TypeParameterName::of(
        &crate::surface::tuples::program_kernel_type(&components),
    ))
}

impl Context<'_> {
    /// The tuple `(fields...)` of `components`, with the checks reading its
    /// fields owes. A slice component is the one wide value it reads.
    pub(super) fn prepared_tuple(
        &mut self,
        components: &[Type],
        fields: &[E],
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        if components.len() != fields.len() {
            return Err("Rust tuple arity disagrees with its type".into());
        }
        let tuple_type = tuple_type(components)?;
        let mut checks = program_skip();
        let mut values = Vec::with_capacity(fields.len());
        for (component, field) in components.iter().zip(fields) {
            let (field_checks, value) = if slice_program_type(component)?.is_some() {
                self.slice_operand(field, component)?
            } else {
                let (field_checks, value) = self.prepared_expr(field)?;
                (
                    field_checks,
                    crate::kernel::program_expression::cast(value, component_type(component)?),
                )
            };
            checks = program_seq(checks, field_checks);
            values.push(value);
        }
        Ok((checks, tuple_value(tuple_type, components.len(), values)))
    }

    /// Component `index` of the tuple `base`.
    pub(super) fn tuple_field(
        &mut self,
        base: &E,
        components: &[Type],
        index: usize,
    ) -> Result<ProgramExpression, String> {
        if index >= components.len() {
            return Err("Rust tuple component out of range".into());
        }
        Ok(ProgramExpression::EnumField {
            value: Box::new(self.expr(base)?),
            variant: crate::surface::tuples::type_name(components.len()),
            index,
        })
    }
}

/// The value of `tuple_type` holding `values`, its constructor applied.
pub(super) fn tuple_value(
    tuple_type: TypeParameterName,
    arity: usize,
    values: Vec<ProgramExpression>,
) -> ProgramExpression {
    ProgramExpression::EnumConstruct {
        enum_type: tuple_type,
        variant: crate::surface::tuples::type_name(arity),
        fields: values,
    }
}

/// Whether `e` is a component of a tuple that is a shared slice, which a
/// read takes apart in place.
pub(super) fn shared_slice_component(e: &E) -> bool {
    matches!(e, E::TupleField { components, index, .. }
        if matches!(components.get(*index), Some(Type::ByteSlice { mutable: false })))
}
