//! Rust tuple program values (`design/tuples.md`, step T2): a value of a
//! tuple type is the value of Click's built-in tuple datatype of that arity
//! at its components' types, so a tuple a body builds, copies and projects
//! is the same value a contract's `(a, b)` and `t.0` name. Construction is
//! the datatype's one constructor and a component read its field.
use super::*;

/// The kernel type of component `component` of a tuple: a scalar, a
/// slice of scalars, shared or mutable, one wide value, or a shared
/// reference to an integer, a plain address that owns nothing. A mutable
/// slice is the address and length of the range it borrows, as a mutable
/// slice local is; a write through it uses the `owns` its holder has.
fn component_type(component: &Type) -> Result<ProgramType, String> {
    if matches!(component, Type::StrSlice) {
        return Ok(ProgramType::SlicePointer(crate::kernel::SliceElement::Str));
    }
    if let Some(slice) = shared_slice_type(component)? {
        return Ok(slice);
    }
    if matches!(
        component,
        Type::ByteSlice { mutable: true } | Type::ScalarSlice { mutable: true, .. }
    ) && let Some(slice) = slice_program_type(component)?
    {
        return Ok(slice);
    }
    if let Type::Reference {
        mutable: false,
        pointee,
    } = component
        && pointee.is_integer()
    {
        return Ok(scalar_type(component)?.to_kernel_type());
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
            "unsupported Rust construct: a tuple component other than an integer, a `bool`, \
             a slice or a shared reference to an integer"
                .into(),
        );
    }
    Ok(interface_type.to_kernel_type())
}

/// The type a value of the tuple of `components` has.
pub(super) fn tuple_type(components: &[Type]) -> Result<TypeParameterName, String> {
    Ok(program_tuple_type(&component_types(components)?))
}

fn component_types(components: &[Type]) -> Result<Vec<ProgramType>, String> {
    components.iter().map(component_type).collect()
}

/// The type of the tuple of values of the kernel types `components`.
pub(super) fn program_tuple_type(components: &[ProgramType]) -> TypeParameterName {
    TypeParameterName::of(&crate::program_types::tuples::program_kernel_type(
        components,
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
        let types = component_types(components)?;
        let tuple_type = program_tuple_type(&types);
        let mut checks = program_skip();
        let mut values = Vec::with_capacity(fields.len());
        for ((component, field), ty) in components.iter().zip(fields).zip(types) {
            let (field_checks, value) = if slice_program_type(component)?.is_some() {
                self.slice_operand(field, component)?
            } else if matches!(component, Type::Reference { .. }) {
                // A reference is the address it holds, already of its type.
                self.prepared_expr(field)?
            } else {
                let (field_checks, value) = self.prepared_expr(field)?;
                (
                    field_checks,
                    crate::kernel::program_expression::cast(value, ty),
                )
            };
            checks = program_seq(checks, field_checks);
            values.push(value);
        }
        Ok((checks, tuple_value(tuple_type, components.len(), values)))
    }
}

/// Component `index` of `base`, a tuple of `components`.
pub(super) fn tuple_field(
    base: ProgramExpression,
    components: &[Type],
    index: usize,
) -> Result<ProgramExpression, String> {
    if index >= components.len() {
        return Err("Rust tuple component out of range".into());
    }
    Ok(ProgramExpression::EnumField {
        value: Box::new(base),
        variant: crate::program_types::tuples::type_name(components.len()),
        index,
    })
}

/// The value of `tuple_type` holding `values`, its constructor applied.
pub(super) fn tuple_value(
    tuple_type: TypeParameterName,
    arity: usize,
    values: Vec<ProgramExpression>,
) -> ProgramExpression {
    ProgramExpression::EnumConstruct {
        enum_type: tuple_type,
        variant: crate::program_types::tuples::type_name(arity),
        fields: values,
    }
}

/// Whether `e` is a component of a tuple that is a shared byte slice,
/// which a read takes apart in place.
pub(super) fn shared_slice_component(e: &E) -> bool {
    matches!(e, E::TupleField { components, index, .. }
        if matches!(components.get(*index), Some(Type::ByteSlice { mutable: false } | Type::StrSlice)))
}

/// Whether `e` is a component of a tuple that is a byte slice, shared or
/// mutable, which a read takes apart in place.
pub(super) fn slice_component(e: &E) -> bool {
    matches!(e, E::TupleField { components, index, .. }
        if matches!(components.get(*index), Some(Type::ByteSlice { .. } | Type::StrSlice)))
}

/// The element of `e` when it is a component of a tuple that is a slice,
/// shared or mutable, of an integer other than `u8`, which a read takes
/// apart in place at that element.
pub(super) fn scalar_slice_component(e: &E) -> Option<&Type> {
    match e {
        E::TupleField {
            components, index, ..
        } => match components.get(*index) {
            Some(Type::ScalarSlice { element, .. }) => Some(element),
            _ => None,
        },
        _ => None,
    }
}
