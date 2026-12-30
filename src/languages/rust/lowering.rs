use super::schema::{Expression as E, Function, MirCallee, MirLocalId, Record, RustExport, Type};
mod arrays;
mod chunks;
mod enumerate;
#[cfg(test)]
mod move_regressions;
mod moves;
mod ranges;
#[cfg(test)]
mod return_call_tests;
mod returned_loans;
mod shared_arrays;
mod tuples;
use crate::kernel::*;
use crate::languages::c::syntax::LongRank;
use crate::languages::interface::{
    CallbackInterface, CallbackParameter, ImportedFunction, ImportedParameter, InterfaceType,
    RecordLayout,
};
use std::collections::{BTreeMap, BTreeSet};

// Rust reference lowering changes the access type without introducing C's
// authored character/void cast escape. Preserve the complete pointer domain.
fn reference_view(
    expression: ProgramExpression,
    target_type: ProgramType,
    pointee_volatile: bool,
    pointee_constant: bool,
) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(expression),
        target_type,
        // A wide reborrow changes qualifications on the whole value. The
        // thin pointer coercion cannot carry the length.
        integer_mode: if target_type.is_slice_pointer() {
            IntegerCastMode::Standard
        } else {
            IntegerCastMode::PointerCoercion
        },
        pointee_struct_size: None,
        pointee_volatile,
        pointee_constant,
        explicit_qualification: false,
    }
}

/// The kernel type of a Rust `&[u8]` or `&mut [u8]`.
pub(super) fn byte_slice() -> ProgramType {
    ProgramType::UInt8.slice().ptr()
}

/// The slice whose data pointer is `pointer`, viewed at `thin_type`, and
/// whose element count is `length`: one wide value built from its parts
/// (`design/rust-slice-values.md`, step 3b).
fn slice_value(
    pointer: ProgramExpression,
    thin_type: ProgramType,
    length: ProgramExpression,
    constant: bool,
) -> ProgramExpression {
    ProgramExpression::SliceFromRawParts {
        data: Box::new(reference_view(pointer, thin_type, false, constant)),
        count: Box::new(length),
    }
}

/// Keep an existing slice as one operand. A fixed array place acquires
/// its length as metadata only when it is coerced to a slice.
enum IndexedSource {
    Slice(ProgramExpression, ProgramType),
    Array {
        pointer: ProgramExpression,
        length: u64,
        element: ProgramType,
    },
}

/// The data pointer and element count of the slice `slice` holds:
/// `slice.as_ptr()` and `slice.len()`, read in place.
fn slice_components(slice: ProgramExpression) -> (ProgramExpression, ProgramExpression) {
    (
        ProgramExpression::SliceData(Box::new(slice.clone())),
        ProgramExpression::SliceLength(Box::new(slice)),
    )
}

pub type LoweredRust = (
    Vec<ImportedFunction>,
    std::sync::Arc<BTreeMap<String, RecordLayout>>,
);

thread_local! {
    /// The kernel types of the imported values, by their Rust names. One
    /// lowering runs on one thread and sets them for its duration
    /// ([`ImportedTypes::enter`]), so a type is found from its name alone.
    static VALUE_TYPES: std::cell::RefCell<BTreeMap<String, TypeParameterName>> =
        const { std::cell::RefCell::new(BTreeMap::new()) };
}

/// The imported datatypes for the duration of one lowering.
struct ImportedTypes;

impl ImportedTypes {
    fn enter(export: &RustExport) -> Result<Self, String> {
        // Each enum is known as soon as it is declared, and the guard clears
        // them all if a later one is refused.
        VALUE_TYPES.with(|known| known.borrow_mut().clear());
        let guard = Self;
        // A local and a library enum can each hold the other. The
        // importer supplies the dependencies of either kind first.
        for declared in &export.enums {
            // A library instance keeps the same logical application in a
            // field and in its type arguments. An enum contributes its
            // constructors, an opaque value just its declared identity.
            let mut nested = Vec::new();
            let value_type = |ty: &Type| match ty {
                Type::Record { name } => Self::get(name).map(InterfaceType::Parameter),
                _ => scalar_type(ty),
            };
            let mut payload_type = |ty: InterfaceType| {
                if let InterfaceType::Parameter(carrier) = ty
                    && !carrier.is_type_parameter()
                {
                    let schema = carrier.algebraic_type();
                    let application = schema.value_type();
                    nested.push(schema);
                    return application;
                }
                ty.algebraic_value_type()
            };
            let variants: std::sync::Arc<[AlgebraicVariantType]> = declared
                .variants
                .iter()
                .map(|variant| {
                    Ok(AlgebraicVariantType {
                        name: variant.name.clone(),
                        fields: variant
                            .fields
                            .iter()
                            .map(|field| {
                                // The library's `Option` of a borrowed slice,
                                // which a chunk iterator's `next()` returns,
                                // holds that slice, one wide pointer
                                // (`design/rust-slice-values.md`).
                                if declared.generic.as_deref() == Some("Option")
                                    && let Some(slice) = shared_slice_type(field)?
                                {
                                    return Ok(AlgebraicValueType::Program(slice));
                                }
                                let interface_type = value_type(field)?;
                                // The library's `Option` of a borrowed
                                // reference, which a slice iterator's
                                // `next()` returns, holds that reference.
                                let reference_payload = matches!(field, Type::Box { .. })
                                    || (declared.generic.as_deref() == Some("Option")
                                        && matches!(field, Type::Reference { .. }));
                                if interface_type == InterfaceType::Void
                                    || (interface_type.is_thin_pointer() && !reference_payload)
                                {
                                    return Err(
                                        "Rust enum fields must be integers or booleans".to_string()
                                    );
                                }
                                Ok(payload_type(interface_type))
                            })
                            .collect::<Result<_, String>>()?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?
                .into();
            // An instance of a library enum is that `spec enum` at its
            // arguments: `Option<u32>` is `Option` at `u32`.
            let spec_name = declared.generic.as_ref().unwrap_or(&declared.name);
            let arguments = declared
                .arguments
                .iter()
                .map(|argument| {
                    if let Some(slice) = shared_slice_type(argument)? {
                        return Ok(AlgebraicValueType::Program(slice));
                    }
                    Ok(payload_type(value_type(argument)?))
                })
                .collect::<Result<Vec<_>, String>>()?;
            let algebraic_type =
                AlgebraicType::with_imports(spec_name.clone(), arguments, variants, nested)?;
            let duplicate = VALUE_TYPES.with(|known| {
                known
                    .borrow_mut()
                    .insert(
                        declared.name.clone(),
                        TypeParameterName::of(&algebraic_type),
                    )
                    .is_some()
            });
            if duplicate {
                return Err("duplicate Rust enum".into());
            }
        }
        Ok(guard)
    }

    // Keep the source instance when lowering an opaque type. The carrier
    // alone cannot tell a borrowed pointer from a box. Register local and
    // nested instances here as well as those in top-level signatures.
    fn primitive(
        ty: &Type,
        constructor: &str,
        element: &Type,
    ) -> Result<TypeParameterName, String> {
        let name = ty.resource_type_name().ok_or("unnamed Rust library type")?;
        crate::instrumentation::record_deterministic_work(1);
        if let Some(carrier) = VALUE_TYPES.with(|known| known.borrow().get(&name).copied()) {
            return Ok(carrier);
        }
        let argument = match scalar_type(element)? {
            InterfaceType::Parameter(ty) if !ty.is_type_parameter() => {
                ty.algebraic_type().value_type()
            }
            other => other.algebraic_value_type(),
        };
        let carrier = TypeParameterName::of(&crate::program_types::primitive_instance_type(
            constructor,
            &[argument],
        ));
        VALUE_TYPES.with(|known| known.borrow_mut().insert(name, carrier));
        Ok(carrier)
    }

    fn into_carriers(self) -> BTreeMap<String, TypeParameterName> {
        VALUE_TYPES.with(|known| known.take())
    }

    fn get(name: &str) -> Result<TypeParameterName, String> {
        VALUE_TYPES
            .with(|known| known.borrow().get(name).copied())
            .ok_or_else(|| format!("unknown Rust enum `{name}`"))
    }
}

impl Drop for ImportedTypes {
    fn drop(&mut self) {
        VALUE_TYPES.with(|known| known.borrow_mut().clear());
    }
}

/// The C type of field `index` of variant `variant` of enum `name`, when
/// that field is itself an enum: `Result<u32, ParseError>`'s `Err` field.
fn nested_enum_field_type(
    name: &str,
    variant: &str,
    index: usize,
) -> Result<Option<InterfaceType>, String> {
    let enum_type = ImportedTypes::get(name)?.algebraic_type();
    let Some(field @ AlgebraicValueType::Application(_)) = enum_type
        .variant(variant)
        .and_then(|declared| declared.fields.get(index))
    else {
        return Ok(None);
    };
    let ty = enum_type
        .resolve_nested_type(field)
        .ok_or_else(|| format!("unknown Rust payload type {field:?}"))?;
    Ok(Some(InterfaceType::Parameter(TypeParameterName::of(&ty))))
}

fn enum_construct(
    name: &str,
    variant: &str,
    fields: impl IntoIterator<Item = Result<ProgramExpression, String>>,
) -> Result<ProgramExpression, String> {
    let enum_type = ImportedTypes::get(name)?;
    let schema = enum_type.algebraic_type();
    let declared = schema
        .variant(variant)
        .ok_or_else(|| format!("unknown variant `{variant}` of a Rust enum"))?;
    // A field is converted to its declared type as an assignment is.
    let fields = fields
        .into_iter()
        .zip(&declared.fields)
        .map(|(field, declared)| {
            let value = field?;
            Ok(match declared {
                AlgebraicValueType::Program(interface_type)
                | AlgebraicValueType::ObjectPointer(interface_type, _) => {
                    crate::kernel::program_expression::cast(value, *interface_type)
                }
                _ => value,
            })
        })
        .collect::<Result<_, String>>()?;
    Ok(ProgramExpression::EnumConstruct {
        enum_type,
        variant: variant.into(),
        fields,
    })
}

/// Lower the Rust panic checks for already prepared binary operands.
fn binary_checks(
    prefix: ProgramStatement,
    operator: &str,
    left_type: &Type,
    right_type: &Type,
    left: &ProgramExpression,
    right: &ProgramExpression,
) -> ProgramStatement {
    use crate::kernel::program_expression as expr;

    let Some(width) = left_type.integer_bits() else {
        return prefix;
    };
    let wide_unsigned = matches!(left_type, Type::Usize | Type::U64);
    // Compare the unsigned count with the original width, before promotion.
    // A negative count becomes a large unsigned value.
    let shift_check = || {
        if wide_unsigned || right_type.integer_bits() == Some(64) {
            expr::less_than(
                expr::cast(right.clone(), ProgramType::UInt64),
                expr::uint64_literal(width.into()),
            )
        } else {
            expr::less_than(
                expr::cast(right.clone(), ProgramType::UInt32),
                expr::uint32_literal(width),
            )
        }
    };
    let obligation = match (left_type.is_signed_integer(), operator) {
        (true, "shl" | "shr") => shift_check(),
        (true, "add" | "sub" | "mul") => {
            // Narrow signed arithmetic must fit back into its original type.
            let (minimum, maximum) = match left_type {
                Type::I8 => (i8::MIN as i64, i8::MAX as i64),
                Type::I16 => (i16::MIN as i64, i16::MAX as i64),
                _ => return prefix,
            };
            let wide =
                |value| expr::cast(expr::cast(value, ProgramType::Int32), ProgramType::Int64);
            let (l, r) = (wide(left.clone()), wide(right.clone()));
            let value = match operator {
                "add" => expr::add(l, r),
                "sub" => expr::subtract(l, r),
                _ => expr::multiply(l, r),
            };
            expr::and(
                expr::greater_equal(value.clone(), expr::int64_literal(minimum)),
                expr::less_equal(value, expr::int64_literal(maximum)),
            )
        }
        (true, _) => return prefix,
        (false, _) => {
            // Keep the original literal allocation order for stable kernel term IDs.
            // Full-width operands stay unsigned. Smaller operands use unsigned words.
            let (l, r, max) = if wide_unsigned {
                (left.clone(), right.clone(), expr::uint64_literal(u64::MAX))
            } else {
                (
                    expr::cast(left.clone(), ProgramType::UInt32),
                    expr::cast(right.clone(), ProgramType::UInt32),
                    expr::uint32_literal(u32::MAX >> (u32::BITS - width)),
                )
            };
            match operator {
                "add" => expr::less_equal(l, expr::subtract(max, r)),
                "sub" => expr::greater_equal(l, r),
                "mul" => {
                    let zero = if wide_unsigned {
                        expr::uint64_literal(0)
                    } else {
                        expr::uint32_literal(0)
                    };
                    expr::or(
                        expr::equal(r.clone(), zero),
                        expr::less_equal(l, expr::divide(max, r)),
                    )
                }
                "shl" | "shr" => shift_check(),
                _ => return prefix,
            }
        }
    };
    program_seq(
        prefix,
        program_labeled_assert(obligation, format!("Rust {operator} panic check")),
    )
}

fn binary_value(
    operator: &str,
    left_type: &Type,
    right_type: &Type,
    mut l: ProgramExpression,
    r: ProgramExpression,
) -> Result<ProgramExpression, String> {
    // A Rust comparison of two 8- or 16-bit values is native
    // at their type (`design/machine-integers.md`, Decisions
    // 2026-11-01): its operands keep their width, and the `bool`
    // value below reads the comparison at it.
    let narrow = matches!(left_type, Type::U8 | Type::U16 | Type::I8 | Type::I16);
    let narrow_comparison = narrow && matches!(operator, "eq" | "ne" | "lt" | "le" | "gt" | "ge");
    // Rust `+ - * & | ^ <<` on 8- or 16-bit values are the
    // operators of that type (decision G4): native nodes over the
    // operands as written. A checked operator's overflow panic is
    // its own assertion (`prepared_expr`). A native shift's count
    // is a 32-bit word; a count of another width keeps the
    // promoted shift.
    let narrow_signed_division =
        matches!(left_type, Type::I8 | Type::I16) && matches!(operator, "div" | "rem");
    let narrow_operator = narrow_signed_division
        || narrow
            && (matches!(
                operator,
                "add" | "sub" | "mul" | "bit_and" | "bit_or" | "bit_xor"
            ) || (operator == "shl" && right_type.integer_bits() == Some(32)));
    // Keep the RHS at its source width. The shared shift evaluator
    // checks signed/nonnegative and full-width upper bounds before
    // forming its word-sized shift term. Narrowing here would lose
    // the exact relation to Rust's already checked count.
    if narrow_signed_division || (narrow && !narrow_comparison && !narrow_operator) {
        // Signed division/remainder and the remaining promoted narrow
        // operators use a 32-bit operation and a cast back (decision G4).
        crate::kernel::machine_integer::format_audit::record(
            crate::kernel::machine_integer::format_audit::WordIdentity::PromotedNarrowArithmetic,
            std::panic::Location::caller(),
        );
    }
    if narrow_comparison || narrow_operator {
    } else if matches!(left_type, Type::U8 | Type::U16) {
        // Narrow unsigned remainder fits in signed int, matching
        // the promotion used by its contract expression. Other
        // operations keep unsigned words (notably u16 multiply).
        l = crate::kernel::program_expression::cast(
            l,
            if operator == "rem" {
                ProgramType::Int32
            } else {
                ProgramType::UInt32
            },
        );
    } else if left_type.is_signed_integer() && operator == "shl" {
        // A signed left shift wraps in Rust and may be undefined
        // in C: shift the bits as an unsigned word of at least
        // the operand's width, then reinterpret them at the
        // operand's width below.
        l = crate::kernel::program_expression::cast(
            l,
            if left_type.integer_bits() == Some(64) {
                ProgramType::UInt64
            } else {
                ProgramType::UInt32
            },
        );
    } else if matches!(left_type, Type::I8 | Type::I16) {
        l = crate::kernel::program_expression::cast(l, ProgramType::Int32);
    }
    let result = match operator {
        "add" => crate::kernel::program_expression::add(l, r),
        "sub" => crate::kernel::program_expression::subtract(l, r),
        "mul" => crate::kernel::program_expression::multiply(l, r),
        "div" => crate::kernel::program_expression::divide(l, r),
        "rem" => crate::kernel::program_expression::remainder(l, r),
        "shl" => crate::kernel::program_expression::shift_left(l, r),
        "shr" => crate::kernel::program_expression::shift_right(l, r),
        "bit_and" => crate::kernel::program_expression::bitwise_and(l, r),
        "bit_or" => crate::kernel::program_expression::bitwise_or(l, r),
        "bit_xor" => crate::kernel::program_expression::bitwise_xor(l, r),
        "eq" => crate::kernel::program_expression::equal(l, r),
        "ne" => crate::kernel::program_expression::not_equal(l, r),
        "lt" => crate::kernel::program_expression::less_than(l, r),
        "le" => crate::kernel::program_expression::less_equal(l, r),
        "gt" => crate::kernel::program_expression::greater_than(l, r),
        "ge" => crate::kernel::program_expression::greater_equal(l, r),
        "and" => crate::kernel::program_expression::and(l, r),
        "or" => crate::kernel::program_expression::or(l, r),
        _ => return Err("unsupported Rust operator in artifact".into()),
    };
    if matches!(
        operator,
        "eq" | "ne" | "lt" | "le" | "gt" | "ge" | "and" | "or"
    ) {
        // A Rust comparison or connective is a `bool` value: the
        // condition itself, with no path split (Stage 5, D5).
        Ok(crate::kernel::program_expression::bool_value(result))
    } else if narrow_operator {
        Ok(crate::kernel::program_expression::narrow_arithmetic(
            result,
            scalar_type(left_type)?.to_kernel_type(),
        ))
    } else if narrow && matches!(operator, "div" | "rem") {
        // This path is the existing unsigned result conversion.
        Ok(crate::kernel::program_expression::cast(
            result,
            scalar_type(left_type)?.to_kernel_type(),
        ))
    } else {
        Ok(rust_scalar_cast(
            result,
            scalar_type(left_type)?.to_kernel_type(),
        ))
    }
}

/// Read an operand before its last use.
fn observe_operand(mut value: ProgramExpression) -> ProgramExpression {
    if let ProgramExpression::StepResult { ends, .. } = &mut value {
        *ends = false;
    }
    value
}

fn typed_value_step(
    steps: Vec<u32>,
    expression: ProgramExpression,
    value_type: ProgramType,
    pointee_constant: bool,
) -> ProgramStatement {
    ProgramStatement::StepValue {
        aggregate_layout: None,
        steps,
        expression,
        value_type: Some(value_type),
        pointee_constant,
    }
}

/// Whether `value` is a local or a literal, possibly converted: a read with
/// no work of its own that names itself.
fn direct_operand(value: &ProgramExpression) -> bool {
    match value {
        ProgramExpression::Variable(_) | ProgramExpression::Value(_) => true,
        ProgramExpression::Cast { expression, .. } => direct_operand(expression),
        _ => false,
    }
}

/// Whether `value` is a local's address or a reference a local holds.
fn borrowed_local(value: &ProgramExpression) -> bool {
    match value {
        ProgramExpression::Variable(_) => true,
        ProgramExpression::AddressOf(target) => {
            matches!(target.as_ref(), ProgramExpression::Variable(_))
        }
        ProgramExpression::Cast { expression, .. } => borrowed_local(expression),
        _ => false,
    }
}

/// Whether running `statement` changes nothing: it is empty.
fn no_effect(statement: &ProgramStatement) -> bool {
    match statement {
        ProgramStatement::Skip => true,
        ProgramStatement::Seq(statements) => statements.iter().all(|s| no_effect(s)),
        _ => false,
    }
}

/// The slice local `slice` reads: the local itself, or a shared borrow of it,
/// `&bytes`, which has the same pointer and length.
pub(super) fn shared_slice_local(slice: &E) -> Option<&MirLocalId> {
    match slice {
        E::Local { name } => Some(name),
        E::Borrow { place, value_type }
            if value_type.as_slice_ref() == Some((&Type::U8, false)) =>
        {
            match place.as_ref() {
                E::Local { name } => Some(name),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The slice type of `&str` or a shared slice `&[T]` of a scalar `T`, a wide pointer
/// (`design/rust-slice-values.md`); `None` for any other type.
fn shared_slice_type(t: &Type) -> Result<Option<ProgramType>, String> {
    if !t.is_shared_slice() && !t.is_str_ref() {
        return Ok(None);
    }
    slice_program_type(t)
}

/// The kernel type of a Rust value: a slice's wide pointer type, or a
/// scalar's type.
fn value_program_type(t: &Type) -> Result<ProgramType, String> {
    Ok(scalar_type(t)?.to_kernel_type())
}

/// The slice type of a slice-typed Rust local or parameter: `&[T]` and
/// `&mut [T]` of a scalar `T`, one wide pointer
/// (`design/rust-slice-values.md`, step 3b).
fn slice_interface_type(t: &Type) -> Result<Option<InterfaceType>, String> {
    t.is_wide_reference().then(|| scalar_type(t)).transpose()
}

fn slice_program_type(t: &Type) -> Result<Option<ProgramType>, String> {
    Ok(slice_interface_type(t)?.map(InterfaceType::to_kernel_type))
}

/// Gives a scalar or slice declaration its type. A proof may have to name the
/// declaration by its selector, which is read back at this type.
fn initialize_declared_type(id: &LocalBindingId, declared: &Type) {
    if let Ok(Some(slice)) = slice_program_type(declared) {
        id.initialize_program_type(slice);
    } else if let Ok(value_type) = scalar_type(declared) {
        id.initialize_program_type(value_type.to_kernel_type());
    }
}

fn scalar_type(t: &Type) -> Result<InterfaceType, String> {
    match t {
        Type::Enum { name } => Ok(InterfaceType::Parameter(ImportedTypes::get(name)?)),
        Type::I8 => Ok(InterfaceType::Int8),
        Type::I16 => Ok(InterfaceType::Int16),
        Type::I32 => Ok(InterfaceType::Int32),
        Type::I64 | Type::Isize => Ok(InterfaceType::Int64(LongRank::Long)),
        Type::U8 => Ok(InterfaceType::UInt8),
        Type::U16 => Ok(InterfaceType::UInt16),
        Type::U32 => Ok(InterfaceType::UInt32),
        Type::U64 | Type::Usize => Ok(InterfaceType::UInt64(LongRank::Long)),
        Type::Bool => Ok(InterfaceType::Bool),
        Type::Unit => Ok(InterfaceType::Void),
        Type::Parameter { name } => Ok(InterfaceType::Parameter(
            crate::kernel::TypeParameterName::intern(name),
        )),
        Type::Borrowed {
            constructor,
            element,
        } => Ok(InterfaceType::Parameter(ImportedTypes::primitive(
            t,
            constructor,
            element,
        )?)),
        Type::Collection {
            constructor,
            element,
        } => Ok(InterfaceType::Parameter(ImportedTypes::primitive(
            t,
            constructor,
            element,
        )?)),
        Type::Box { pointee } | Type::Reference { pointee, .. } => {
            let target = match pointee.as_ref() {
                Type::Record { name } => InterfaceType::struct_type(name),
                Type::TraitObject => InterfaceType::Opaque,
                array @ Type::Array { .. } => record_field_type(array)?,
                Type::Slice { element } if element.is_integer() => scalar_type(element)?.slice(),
                Type::Slice { .. } => {
                    return Err("scalar slice parameters require integer elements".into());
                }
                Type::Str if t.is_str_ref() => InterfaceType::Str,
                other => scalar_type(other)?,
            };
            Ok(target.ptr())
        }
        Type::Array { .. } => Err("Rust array values require whole-array lowering".into()),
        Type::Pointer { .. } => Ok(fn_pointer_signature(t)?.pointer_type()),
        Type::Tuple { components } => Ok(InterfaceType::Parameter(tuples::tuple_type(components)?)),
        _ => Err("Rust value type outside direct scalar/reference lowering".into()),
    }
}
/// Closure captures precede the parameters visible to the caller.
fn matches_signature(
    function: &Function,
    captures: usize,
    parameters: &[Type],
    result: &Type,
) -> bool {
    &function.return_type == result
        && function
            .parameters
            .get(captures..)
            .is_some_and(|inputs| inputs.iter().map(|p| &p.value_type).eq(parameters))
}

/// A function-pointer type's signature, as a sidecar's `fn(i32) -> i32`
/// parameter type spells it.
fn fn_pointer_signature(t: &Type) -> Result<CallbackInterface, String> {
    let Some((parameters, result)) = t.callback() else {
        return Err("Rust function-pointer signature requires a function-pointer type".into());
    };
    let parameters = parameters
        .iter()
        .map(|parameter| {
            let interface_type = scalar_type(parameter)?;
            if interface_type == InterfaceType::Void || interface_type.is_thin_pointer() {
                return Err("Rust function-pointer parameters must be scalars".to_string());
            }
            Ok(CallbackParameter::new(interface_type, false))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = scalar_type(result)?;
    if result.is_thin_pointer() {
        return Err("Rust function-pointer results must be scalars or unit".into());
    }
    Ok(CallbackInterface::new(result, parameters, false))
}
// Embedded arrays retain one ABI field and their concrete length. Never
// flatten a field into one layout entry per element.
fn record_field_type(t: &Type) -> Result<InterfaceType, String> {
    let Type::Array { element, length } = t else {
        return scalar_type(t);
    };
    let element = scalar_type(element)?;
    Ok(element.array(arrays::array_length(element.to_kernel_type(), *length)?))
}
// Rust integer `as` uses the same explicit modulo policy as C++20.
/// The Rust integer type a slice or array element of C type `element` is.
fn indexed_element_type(element: ProgramType) -> Option<Type> {
    Some(match element {
        ProgramType::UInt8 => Type::U8,
        ProgramType::UInt16 => Type::U16,
        ProgramType::UInt32 => Type::U32,
        ProgramType::UInt64 => Type::U64,
        ProgramType::Int8 => Type::I8,
        ProgramType::Int16 => Type::I16,
        ProgramType::Int32 => Type::I32,
        ProgramType::Int64 => Type::I64,
        _ => return None,
    })
}
/// A branch's or loop's condition: a `bool` value written as a condition is
/// the comparison it tests, which the branch splits on (Stage 5, D5).
fn branch_condition(condition: ProgramExpression) -> ProgramExpression {
    match condition {
        ProgramExpression::Cast {
            expression,
            integer_mode: IntegerCastMode::BoolValue,
            ..
        } => *expression,
        condition => condition,
    }
}

fn rust_scalar_cast(value: ProgramExpression, target: ProgramType) -> ProgramExpression {
    if crate::kernel::MachineIntegerType::from_program_type(target).is_some() {
        crate::kernel::program_expression::integer_cast_modulo(value, target)
    } else if target.is_thin_pointer() {
        reference_view(value, target, false, false)
    } else {
        crate::kernel::program_expression::cast(value, target)
    }
}
/// Rust `!value` on an integer of type `target`: at 8 or 16 bits the native
/// complement of that type (decision G4), otherwise the complement of the
/// value's word converted modularly to `target`.
fn rust_bitwise_not(value: ProgramExpression, target: ProgramType) -> ProgramExpression {
    if matches!(
        target,
        ProgramType::Int8 | ProgramType::UInt8 | ProgramType::Int16 | ProgramType::UInt16
    ) {
        crate::kernel::program_expression::narrow_arithmetic(
            crate::kernel::program_expression::bitwise_not(value),
            target,
        )
    } else {
        rust_scalar_cast(
            crate::kernel::program_expression::bitwise_not(value),
            target,
        )
    }
}
fn integer_from(
    value: ProgramExpression,
    source: &Type,
    target: &Type,
) -> Result<ProgramExpression, String> {
    if !source.converts_losslessly_to(target) {
        return Err("integer From requires a supported lossless conversion".into());
    }
    Ok(crate::kernel::program_expression::cast(
        value,
        scalar_type(target)?.to_kernel_type(),
    ))
}
/// The sizes the compiler gave the datatype values the program holds.
pub(super) fn value_layouts(export: &RustExport) -> Result<crate::kernel::ValueLayouts, String> {
    let _imported = ImportedTypes::enter(export)?;
    let layouts = export
        .value_layouts
        .iter()
        .map(|layout| match scalar_type(&layout.value_type)? {
            InterfaceType::Parameter(ty) => Ok((
                ty.algebraic_type(),
                crate::kernel::ValueLayout {
                    size: layout.size,
                    alignment: layout.alignment,
                },
            )),
            _ => Err("layout of a Rust value that is not a datatype".to_string()),
        })
        .collect::<Result<Vec<_>, _>>()?;
    crate::kernel::ValueLayouts::new(layouts)
}
pub(crate) fn lower(export: &RustExport) -> Result<LoweredRust, String> {
    lower_with_identity(export, None)
}
pub(crate) fn lower_with_identity(
    export: &RustExport,
    identity: Option<&str>,
) -> Result<LoweredRust, String> {
    lower_with_types(export, identity).map(|(lowered, _)| lowered)
}

pub(super) fn lower_with_types(
    export: &RustExport,
    identity: Option<&str>,
) -> Result<(LoweredRust, super::ValueTypes), String> {
    let _value_layouts = value_layouts(export)?.enter();
    let imported = ImportedTypes::enter(export)?;
    let mut layouts = BTreeMap::new();
    let mut fields = BTreeMap::new();
    for record in &export.records {
        let mut layout_fields = record
            .fields
            .iter()
            .map(|f| {
                let ty = record_field_type(&f.value_type)?;
                Ok((
                    f.name.clone(),
                    ty,
                    f.offset,
                    ty.to_kernel_type().byte_width(),
                ))
            })
            .collect::<Result<Vec<_>, String>>()?;
        let layout = if record.symbolic {
            // An abstract instance's offsets are terms, in declaration order.
            RecordLayout::symbolic(
                &record.name,
                layout_fields
                    .into_iter()
                    .map(|(name, field_type, _, _)| (name, field_type))
                    .collect(),
                record.alignment,
            )?
        } else {
            // Rust may reorder fields; declaration order still selects
            // constructor operands, while layout validation consumes
            // physical offset order.
            layout_fields.sort_by_key(|f| f.2);
            // Pointer fields keep their nominal pointee for chained field
            // reads. They do not embed its layout, so recursive records
            // need no traversal.
            RecordLayout::from_explicit_fields_with_structs(
                layout_fields,
                record.size,
                record.alignment,
                &BTreeMap::new(),
            )?
        };
        // Retain the source type independently of the field's storage type.
        let mut layout = layout.named(&record.name);
        layout.rust_drop_glue =
            matches!(record.destructor, Some(super::schema::Destructor::Implicit));
        for field in &record.fields {
            if matches!(
                field.value_type,
                Type::Enum { .. }
                    | Type::Box { .. }
                    | Type::Parameter { .. }
                    | Type::Collection { .. }
            ) && let Some(name) = field.value_type.resource_type_name()
            {
                layout = layout.with_rust_field_type(&field.name, name);
            }
        }
        for f in &record.fields {
            if fields
                .insert(
                    (record.name.as_str(), f.name.as_str()),
                    (
                        layout.field(&f.name).ok_or("unknown Rust field")?.offset(),
                        record_field_type(&f.value_type)?.to_kernel_type(),
                    ),
                )
                .is_some()
            {
                return Err("duplicate Rust field".into());
            }
        }
        if layouts.insert(record.name.clone(), layout).is_some() {
            return Err("duplicate Rust record".into());
        }
    }
    let record_index = export
        .records
        .iter()
        .map(|r| (r.name.as_str(), r))
        .collect::<BTreeMap<_, _>>();
    let destructors = export
        .records
        .iter()
        .filter(|record| matches!(record.destructor, Some(super::schema::Destructor::Implicit)))
        .map(|record| super::names::RustDestructor::Glue(record.name.clone()))
        .chain(
            export
                .enums
                .iter()
                .filter(|decl| decl.has_drop)
                .flat_map(|decl| {
                    [
                        super::names::RustDestructor::Drop(decl.name.clone()),
                        super::names::RustDestructor::Glue(decl.name.clone()),
                    ]
                }),
        )
        .map(|target| (target.contract_name(), target))
        .collect::<BTreeMap<_, _>>();
    let function_index = returned_loans::FunctionIndex::new(export)?;
    let layouts = std::sync::Arc::new(layouts);
    let mut functions = Vec::new();
    for f in export
        .functions
        .iter()
        .chain(function_index.companions.values())
    {
        let mut function = lower_function(
            export,
            identity,
            f,
            &fields,
            &layouts,
            &record_index,
            &function_index,
        )
        .map_err(|error| located(&export.logical_source, f, error))?;
        function.prepared_record_layouts = layouts.clone();
        function.rust_destructor = destructors.get(&f.name).cloned();
        functions.push(function);
    }
    // Move the same descriptions used by call lowering into the parser.
    // Library methods and monomorphizations have no local opening block.
    let mut types = super::ValueTypes {
        destructors: std::sync::Arc::new(super::Destructors {
            records: export
                .records
                .iter()
                .filter(|r| r.destructor.is_some())
                .map(|r| r.name.clone())
                .collect(),
            contract_methods: export.contract_methods.clone(),
        }),
        returned_loans: std::sync::Arc::new(
            function_index
                .returns
                .into_iter()
                .filter(|(_, resolution)| resolution.result.members()[0].block.is_some())
                .map(|(name, resolution)| (name, resolution.result.map(|origin| origin.loan)))
                .collect(),
        ),
        loan_companions: function_index.companions.into_keys().collect(),
        ..Default::default()
    };
    for declaration in &export.enums {
        let value_type = ImportedTypes::get(&declaration.name)?;
        types.enums.insert(
            declaration.name.clone(),
            super::EnumInstance {
                value_type,
                declaration: declaration.clone(),
            },
        );
    }
    types.carriers = imported.into_carriers();
    // A record contributes its product only inside variants. Elsewhere
    // its type name denotes the usual addressable aggregate.
    types
        .carriers
        .retain(|name, _| !record_index.contains_key(name.as_str()));
    Ok(((functions, layouts), types))
}
/// `error`, refusing to lower `f`, with the function's source location
/// unless it already names one.
fn located(source: &str, f: &Function, error: String) -> String {
    if error.starts_with(&format!("{source}:")) {
        return error;
    }
    let name = super::names::display_rust_names(&f.name);
    format!("{source}:{} in {name}: {error}", f.span.line)
}

fn lower_function(
    export: &RustExport,
    identity: Option<&str>,
    f: &Function,
    fields: &BTreeMap<(&str, &str), (crate::kernel::LayoutOffset, ProgramType)>,
    layouts: &BTreeMap<String, RecordLayout>,
    records: &BTreeMap<&str, &Record>,
    index: &returned_loans::FunctionIndex<'_>,
) -> Result<ImportedFunction, String> {
    if !(f.return_type.is_scalar()
        || f.return_type.is_wide_reference()
        || index.returns.contains_key(&f.name)
        || matches!(
            f.return_type,
            Type::Unit
                | Type::Record { .. }
                | Type::Enum { .. }
                | Type::Parameter { .. }
                | Type::Collection { .. }
                | Type::Borrowed { .. }
                | Type::Box { .. }
                | Type::Tuple { .. }
        ))
    {
        return Err("Rust reference/aggregate returns are not supported".into());
    }
    let return_layout = match &f.return_type {
        Type::Record { name } => Some((
            name,
            layouts.get(name).ok_or("missing return record layout")?,
        )),
        _ => None,
    };
    // A slice result is one wide value, as a slice parameter is
    // (`design/rust-slice-values.md`, step 3c).
    let return_type = if let Some((name, _)) = return_layout {
        InterfaceType::struct_type(name)
    } else if let Some(slice) = slice_interface_type(&f.return_type)? {
        slice
    } else {
        scalar_type(&f.return_type)?
    };
    // Instances retain the names of their generic contract. Other bodyless
    // declarations can take their parameter names from the sidecar head.
    let instance_of = if f.external {
        f.instance_of
            .clone()
            .or_else(|| super::standard_library::library_generic(f))
    } else {
        None
    };
    let owner = LocalFunctionId::new(Some(export.logical_source.clone()), f.name.clone());
    let mut parameters = Vec::new();
    let mut kernel_parameters = Vec::new();
    let mut locals = BTreeSet::new();
    let mut places = BTreeMap::new();
    // A parameter whose spelling a `let` takes over is a declaration, as in C,
    // so that the `let` hides it: a proof's `x` is then the live local, while
    // the MIR's own reads of the parameter keep naming the parameter.
    let mut parameter_bindings = BTreeMap::new();
    let local_spellings = f
        .mir
        .iter()
        .flat_map(|mir| mir.spellings.values())
        .collect::<BTreeSet<_>>();
    for (position, p) in f.parameters.iter().enumerate() {
        let binding = match &p.name {
            MirLocalId::Source(name) if local_spellings.contains(name) => {
                let ordinal = u32::try_from(position).map_err(|_| "too many Rust parameters")?;
                owner.record_declaration_spelling(name, true);
                let id = LocalBindingId::new(owner.clone(), true, ordinal, Some(name.clone()));
                initialize_declared_type(&id, &p.value_type);
                parameter_bindings.insert(p.name.clone(), BindingName::from(id.clone()));
                BindingName::from(id)
            }
            MirLocalId::Source(name) => BindingName::from(name.clone()),
            MirLocalId::PositionalParameter { position: slot }
                if f.external && instance_of.is_none() && *slot == position =>
            {
                let ordinal = u32::try_from(position).map_err(|_| "too many Rust parameters")?;
                BindingName::from(LocalBindingId::new(owner.clone(), true, ordinal, None))
            }
            _ => return Err("unnamed Rust parameter".into()),
        };
        crate::instrumentation::record_deterministic_work(1);
        if matches!(p.value_type, Type::Array { .. }) {
            return Err("by-value Rust arrays as parameters are not supported".into());
        }
        if !locals.insert(p.name.clone()) {
            return Err("duplicate Rust parameter".into());
        }
        if let Type::Record { name } = &p.value_type {
            // A generic function's instance takes the record as the
            // generic function, whose MIR is checked, does; a library
            // function takes it as its contract says.
            if f.mir.is_none() && f.instance_of.is_none() && f.core_method.is_none() {
                return Err("owned record parameters require compiler MIR".into());
            }
            let layout = layouts.get(name).ok_or("missing parameter record layout")?;
            let parameter =
                ImportedParameter::from_binding(InterfaceType::struct_type(name), binding)
                    .with_struct_value(layout.clone());
            kernel_parameters.push(parameter.to_kernel_parameter());
            parameters.push(parameter);
            continue;
        }
        // A slice parameter is one wide pointer, its data pointer and
        // element count (`design/rust-slice-values.md`, step 3b).
        if p.value_type.is_function_pointer() {
            let signature = fn_pointer_signature(&p.value_type)?;
            kernel_parameters.push(program_parameter(
                binding.clone(),
                signature.pointer_type().to_kernel_type(),
            ));
            parameters.push(ImportedParameter::function_pointer(binding, signature));
            continue;
        }
        let interface_type = scalar_type(&p.value_type)?;
        if let Type::Reference { mutable, .. } = &p.value_type {
            places.insert(p.name.clone(), (interface_type.to_kernel_type(), !mutable));
        }
        if interface_type == InterfaceType::Void {
            return Err("unit parameters outside Rust slice".into());
        }
        let constant = matches!(p.value_type, Type::Reference { mutable: false, .. });
        let mut parameter = ImportedParameter::from_binding(interface_type, binding.clone())
            .with_pointee_constant(constant);
        // The record's layout is what seeds a whole-record `owns *x` at its
        // fields' widths, so a 64-bit field reads as one cell.
        let mut kernel_parameter = program_parameter(binding, interface_type.to_kernel_type())
            .with_pointee_constant(constant);
        if let Some(layout) = interface_type
            .pointee()
            .and_then(InterfaceType::struct_name)
            .and_then(|name| layouts.get(name))
        {
            parameter = parameter.with_pointee_struct_layout(layout.clone());
            // A reference or box to a symbolic struct designates its whole
            // object, `sizeof(S)` bytes, inside which each field lies.
            if matches!(p.value_type, Type::Reference { .. } | Type::Box { .. })
                && let size @ crate::kernel::LayoutSize::Of(_) = layout.size()
            {
                parameter = parameter.with_fixed_reference_bounds(size);
                kernel_parameter = kernel_parameter.with_fixed_reference_bounds(size);
            }
        }
        if let Some(array @ ProgramType::Array(..)) = interface_type.to_kernel_type().pointee() {
            let bytes = array.byte_width();
            parameter = parameter.with_fixed_reference_bounds(bytes);
            kernel_parameter = kernel_parameter.with_fixed_reference_bounds(bytes);
        }
        parameters.push(parameter);
        kernel_parameters.push(kernel_parameter);
    }
    // A declaration in an `extern` block has no body to execute: its calls
    // are checked against the sidecar's `extern fn` contract.
    if f.external {
        if f.mir.is_some() || !f.body.is_empty() {
            return Err("Rust extern function must not carry a body".into());
        }
        let generic = instance_of.is_some();
        let mut declaration = ImportedFunction::external(return_type, f.name.clone(), parameters)
            .with_generic_instance(instance_of)
            .with_trait_interface(f.implements.clone());
        if let Some((name, layout)) = return_layout {
            declaration = declaration.with_struct_return(name.clone(), layout.clone());
        }
        // A generic function's instance names its parameters as the generic
        // function does.
        return Ok(if generic {
            declaration
        } else {
            declaration.with_positional_parameters()
        });
    }
    if !f.body.is_empty() {
        return Err("Rust function must select exactly one body representation".into());
    }
    let mir = f.mir.as_ref().ok_or("missing Rust MIR body")?;
    // Reserve explicit MIR call IDs before allocating additional results.
    let next_result_step = mir
        .blocks
        .iter()
        .filter_map(|block| match &block.terminator {
            super::schema::MirTerminator::Call { result, .. } => *result,
            _ => None,
        })
        .max()
        .map(|last| last.checked_add(1).ok_or("too many calls in one function"))
        .transpose()?
        .unwrap_or(0);
    // A source name bound more than once is one declaration per binding,
    // spelled as the source spells it; MIR's local order is the
    // declaration order, so a proof's `word` is the innermost live one.
    let bindings = mir
        .locals
        .iter()
        .enumerate()
        .filter_map(|(ordinal, local)| {
            let id = if local.name == mir.return_place {
                let id = LocalBindingId::return_place(owner.clone());
                initialize_declared_type(&id, &local.value_type);
                id
            } else if let Some(&ordinal) = mir.compound_literals.get(&local.name) {
                let id = LocalBindingId::compound_literal(owner.clone(), ordinal);
                match &local.value_type {
                    Type::Array { element, length } => {
                        let length = u32::try_from(*length).ok()?;
                        let array_type = scalar_type(element).ok()?.to_kernel_type().array(length);
                        id.initialize_program_type(array_type);
                    }
                    Type::Record { name } => {
                        id.initialize_program_type(ProgramType::struct_type(name))
                    }
                    Type::Enum { .. } => initialize_declared_type(&id, &local.value_type),
                    _ => return None,
                }
                id
            } else if let Some(&ordinal) = mir.borrowed_scalars.get(&local.name) {
                LocalBindingId::temporary(owner.clone(), ordinal)
            } else if matches!(local.name, MirLocalId::Compiler(_))
                && (matches!(local.value_type, Type::Tuple { .. } | Type::Borrowed { .. })
                    || local.value_type.is_algebraic_value()
                    || local.value_type.is_wide_reference())
                && !mir.spellings.contains_key(&local.name)
            {
                // Keep one anonymous binding for a result used by several
                // projections, variant tests or compiler-generated drops.
                // Its value raises as the source call's result, `R.result`.
                let ordinal = u32::try_from(ordinal).ok()?;
                LocalBindingId::tuple_temporary(owner.clone(), ordinal)
            } else {
                let spelling = mir.spellings.get(&local.name).cloned();
                // A compiler flag can be assigned and tested in
                // different MIR blocks without a source name.
                let compiler_flag = matches!(local.name, MirLocalId::Compiler(_))
                    && matches!(local.value_type, Type::Bool);
                if spelling.is_none() && !compiler_flag {
                    return None;
                }
                let ordinal = u32::try_from(ordinal).ok()?;
                LocalBindingId::new(owner.clone(), false, ordinal, spelling)
            };
            if id.program_type().is_none() {
                match &local.value_type {
                    Type::Array { element, length } => {
                        if let Ok(length) = u32::try_from(*length)
                            && let Ok(element) = scalar_type(element)
                        {
                            id.initialize_program_type(element.to_kernel_type().array(length));
                        }
                    }
                    Type::Record { name } => {
                        id.initialize_program_type(ProgramType::struct_type(name))
                    }
                    other => initialize_declared_type(&id, other),
                }
            }
            Some((local.name.clone(), BindingName::from(id)))
        })
        .chain(parameter_bindings)
        .collect();
    let mut cx = Context {
        literals: BTreeMap::new(),
        bindings,
        scalar_operands: BTreeMap::new(),
        declaration_sites: Vec::new(),
        shared_array_iterators: BTreeMap::new(),
        ranges: BTreeMap::new(),
        enumerate_fields: BTreeMap::new(),
        shared_array_options: BTreeMap::new(),
        mir_chunk_iterators: BTreeMap::new(),
        chunk_options: BTreeMap::new(),
        owned_locals: BTreeSet::new(),
        addressable_locals: BTreeSet::new(),
        memory_values: BTreeMap::new(),
        places,
        source: &export.logical_source,
        function: &f.name,
        fields,
        next_load: 0,
        import_identity: identity.map(std::sync::Arc::from),
        mir_point: None,
        mir_nodes: BTreeMap::new(),
        next_result_step: std::cell::Cell::new(next_result_step),
        loop_iterators: Vec::new(),
        locals,
        layouts,
        records,
        functions: &index.functions,
        returned_loans: &index.returns,
        loan_carriers: &index.carriers,
    };
    let lowered = moves::lower(&mut cx, f, mir, &owner)?;
    let regions = lowered
        .binding_calls
        .into_iter()
        .collect::<BTreeMap<_, _>>();
    let mut object_bindings = Vec::new();
    for binding in &mir.object_bindings {
        let Some(&call) = regions.get(&binding.call) else {
            continue;
        };
        let region = |block| {
            regions
                .get(&block)
                .copied()
                .ok_or("Rust object binding lost its call region")
        };
        let super::schema::MirTerminator::Call {
            function: MirCallee::Binding { binding: contract },
            ..
        } = &mir.blocks[binding.acquire].terminator
        else {
            return Err("Rust object binding lost its acquisition".into());
        };
        object_bindings.push(crate::languages::interface::ObjectBindingRegions {
            argument: binding.argument,
            binding: contract.clone(),
            call,
            acquire: region(binding.acquire)?,
            release: region(binding.release)?,
        });
    }
    let body = lowered.statement;
    let regions = lowered.sites;
    let loop_iterators = std::mem::take(&mut cx.loop_iterators);
    let mut kernel = program_function(
        return_type.kernel_result_type(),
        &f.name,
        kernel_parameters,
        body,
    )
    .with_string_literals(std::mem::take(&mut cx.literals).into_values().collect());
    if let Some((_, layout)) = return_layout {
        kernel = kernel.with_return_aggregate_layout(layout.to_kernel_aggregate_layout());
    }
    let mut lowered = ImportedFunction::external(return_type, f.name.clone(), parameters)
        .with_prelowered_kernel_function(kernel)
        .with_closure_captures(f.captures)
        .with_trait_interface(f.implements.clone())
        .with_loop_iterators(loop_iterators)
        .with_source_sites(crate::languages::interface::SourceSites {
            paths: f.sites.clone(),
            regions,
            object_bindings,
            declarations: std::mem::take(&mut cx.declaration_sites),
        });
    if let Some((name, layout)) = return_layout {
        lowered = lowered.with_struct_return(name.clone(), layout.clone());
    }
    Ok(lowered)
}

struct Context<'a> {
    literals: BTreeMap<u32, crate::kernel::StringLiteral>,
    /// The binding of each local whose source name is bound more than
    /// once, by its MIR key; every other local is bound by its name.
    bindings: BTreeMap<MirLocalId, BindingName>,
    /// Expression values retained until their last read, if any reads them.
    scalar_operands: BTreeMap<
        MirLocalId,
        (
            u32,
            Option<crate::languages::rust::borrow_frontiers::MirPoint>,
            ProgramType,
        ),
    >,
    /// Where each of those is declared: its binding and source statement
    /// (`Function::sites`), so `statement(i).local(word)` names it.
    declaration_sites: Vec<(BindingName, u32)>,
    shared_array_iterators: BTreeMap<MirLocalId, crate::languages::interface::SliceIteratorFields>,
    /// The range locals, with their element type.
    ranges: BTreeMap<MirLocalId, ranges::RangeStorage>,
    /// The count of each enumerated slice iterator and the index of each yielded Option.
    enumerate_fields: BTreeMap<MirLocalId, BindingName>,
    shared_array_options: BTreeMap<MirLocalId, shared_arrays::SliceIteratorOptionStorage>,
    mir_chunk_iterators: BTreeMap<MirLocalId, crate::languages::interface::ChunkIteratorFields>,
    chunk_options: BTreeMap<MirLocalId, chunks::ChunkOptionFields>,
    owned_locals: BTreeSet<MirLocalId>,
    /// Integer and `bool` locals, which a borrow takes the address of.
    addressable_locals: BTreeSet<MirLocalId>,
    /// The enum and type-parameter locals the body borrows, with the C type
    /// of their value. Such a value otherwise lives in its local's binding;
    /// these live in their object's memory, so a write through the borrow
    /// is the value later reads see.
    memory_values: BTreeMap<MirLocalId, ProgramType>,
    /// The declared types and read-only qualifiers of references and
    /// addressable arrays. A fixed bound belongs to the array node, including
    /// when that array is behind a reference.
    places: BTreeMap<MirLocalId, (ProgramType, bool)>,
    source: &'a str,
    function: &'a str,
    fields: &'a BTreeMap<(&'a str, &'a str), (crate::kernel::LayoutOffset, ProgramType)>,
    next_load: u32,
    import_identity: Option<std::sync::Arc<str>>,
    mir_point: Option<super::borrow_frontiers::MirPoint>,
    mir_nodes: BTreeMap<usize, usize>,
    next_result_step: std::cell::Cell<u32>,
    /// The iterator each loop advances, by loop index in preorder.
    loop_iterators: Vec<Option<crate::languages::interface::RustLoopIterator>>,
    locals: BTreeSet<MirLocalId>,
    layouts: &'a BTreeMap<String, RecordLayout>,
    records: &'a BTreeMap<&'a str, &'a Record>,
    functions: &'a BTreeMap<&'a str, &'a Function>,
    loan_carriers: &'a BTreeSet<&'a str>,
    returned_loans: &'a BTreeMap<String, returned_loans::Resolution<'a>>,
}
impl<'ctx> Context<'ctx> {
    fn slice_reference(&self, name: &MirLocalId) -> Option<(ProgramType, bool)> {
        self.places
            .get(name)
            .copied()
            .filter(|(ty, _)| ty.is_slice_pointer())
    }

    fn is_local_array(&self, name: &MirLocalId) -> bool {
        matches!(self.places.get(name), Some((ProgramType::Array(..), _)))
    }

    fn array_parts(&self, name: &MirLocalId) -> Option<(u64, ProgramType, bool)> {
        let &(ty, constant) = self.places.get(name)?;
        let (element, length) = ty.pointee().unwrap_or(ty).array_parts()?;
        Some((length.into(), element, constant))
    }

    /// The kernel binding of the local `name`.
    fn binding(&self, name: &MirLocalId) -> Result<BindingName, String> {
        self.bindings
            .get(name)
            .cloned()
            .or_else(|| name.source_name().map(BindingName::from))
            .ok_or_else(|| {
                "unsupported Rust construct: compiler local has no storage binding".into()
            })
    }

    fn result_step(&self) -> u32 {
        let id = self.next_result_step.get();
        self.next_result_step.set(
            id.checked_add(1)
                .expect("too many result steps in one function"),
        );
        crate::instrumentation::record_deterministic_work(1);
        id
    }

    fn call_value(
        &self,
        function: impl Into<String>,
        arguments: Vec<ProgramExpression>,
    ) -> (ProgramStatement, ProgramExpression) {
        crate::kernel::program_call_value(self.result_step(), function, arguments)
    }

    fn call_then_assign(
        &mut self,
        target: &MirLocalId,
        function: impl Into<String>,
        arguments: Vec<ProgramExpression>,
    ) -> Result<ProgramStatement, String> {
        let (call, value) = self.call_value(function, arguments);
        let store = if let Some(&ty) = self.memory_values.get(target) {
            let address = self.address(&E::Local {
                name: target.clone(),
            })?;
            program_typed_store(address, value, ty)
        } else {
            program_assign(self.binding(target)?, value)
        };
        Ok(program_seq(call, store))
    }

    fn load_with_source(
        &mut self,
        pointer: ProgramExpression,
        value_type: impl FnOnce(&mut Self) -> Result<ProgramType, String>,
        reference_access: Option<ReferenceAccessSourceId>,
    ) -> Result<ProgramExpression, String> {
        let occurrence = self.next_load;
        self.next_load = self
            .next_load
            .checked_add(1)
            .ok_or("Rust load identity exhausted")?;
        Ok(crate::kernel::program_expression::typed_load_with_source(
            pointer,
            value_type(self)?,
            Some(LoadSourceId {
                owner: LoadSourceOwnerId {
                    source_unit: self.source.into(),
                    function: self.function.into(),
                },
                occurrence,
                reference_access: reference_access.map(std::sync::Arc::new),
            }),
        ))
    }

    fn reference_source(
        &self,
        expr: &E,
        kind: ReferenceAccessKind,
    ) -> Option<ReferenceAccessSourceId> {
        let point = self.mir_point?;
        let import_identity = self.import_identity.clone()?;
        let E::Deref { reference, .. } = expr else {
            return None;
        };
        let E::Local { name } = reference.as_ref() else {
            return None;
        };
        let node = *self.mir_nodes.get(&(expr as *const E as usize))?;
        Some(ReferenceAccessSourceId {
            import_identity,
            function: self.function.into(),
            block: point.block,
            statement: point.statement,
            node,
            reference_local: name.source_name()?.into(),
            kind,
        })
    }
    fn assign_place(&mut self, target: &E, value: &E) -> Result<ProgramStatement, String> {
        // A slice in memory is a data pointer and a count. No store writes both,
        // and reading such a field is refused too.
        if self.place_type(target)?.is_slice_pointer() {
            return Err("storing a slice or string reference in memory is unsupported".into());
        }
        let (mut checks, mut value) = self.prepared_expr(value)?;
        if matches!(target, E::Index { .. }) {
            // Rust evaluates the RHS before the destination index,
            // which may call a function that changes the RHS storage.
            let value_type = indexed_element_type(self.place_type(target)?)
                .ok_or("unsupported Rust indexed assignment type")?;
            let (capture, result) = self.capture_operand(value, &value_type)?;
            checks = program_seq(checks, capture);
            value = result;
        }
        let (target_checks, address) = self.prepared_address(target)?;
        let mut statement = program_typed_store(address, value, self.place_type(target)?);
        if let ProgramStatement::TypedStore { source, .. } = &mut statement
            && let Some(id) = self.reference_source(target, ReferenceAccessKind::Write)
        {
            *source = StatementStoreSource::new(id);
        }
        Ok(program_seq(program_seq(checks, target_checks), statement))
    }
    /// Declares the slice local `place`, one wide value of type
    /// `slice_type`.
    pub(super) fn declare_slice(
        &self,
        place: &MirLocalId,
        slice_type: ProgramType,
        constant: bool,
    ) -> Result<ProgramStatement, String> {
        Ok(program_declare_with_all_qualifiers(
            self.binding(place)?,
            slice_type,
            false,
            false,
            false,
            constant,
        ))
    }

    fn assign(&mut self, name: &MirLocalId, e: &E) -> Result<ProgramStatement, String> {
        if !self.locals.contains(name) {
            return Err(format!("unknown Rust local `{name}`"));
        }
        if let Some(&value_type) = self.memory_values.get(name) {
            let (prefix, value) = self.prepared_expr(e)?;
            let address = self.address(&E::Local { name: name.clone() })?;
            return Ok(program_seq(
                prefix,
                program_typed_store(address, value, value_type),
            ));
        }
        if let Some((ty, constant)) = self.slice_reference(name) {
            let (checks, value) = self.wide_operand(e, ty, constant)?;
            return Ok(program_seq(
                checks,
                program_assign(self.binding(name)?, value),
            ));
        }
        if self.is_local_array(name) {
            let (length, element, _) = self.array_parts(name).expect("array local");
            return self.assign_array(self.array_pointer(name)?, element, length, e);
        }
        if let Some((length, element, constant)) = self.array_parts(name) {
            let (pointer, source_length, source_element) = self.indexed_parts(e)?;
            if source_length != crate::kernel::program_expression::uint64_literal(length)
                || source_element != element
            {
                return Err("fixed array assignment disagrees with destination".into());
            }
            let pointer_type = self.places[name].0;
            return Ok(program_assign(
                self.binding(name)?,
                reference_view(pointer, pointer_type, false, constant),
            ));
        }
        match e {
            E::Call {
                function,
                arguments,
            } => {
                let (checks, arguments) =
                    self.prepared_arguments(self.callee(function)?, arguments)?;
                Ok(program_seq(
                    checks,
                    self.call_then_assign(name, function, arguments)?,
                ))
            }
            _ => {
                let (checks, value) = self.prepared_expr(e)?;
                let mut assignment = program_assign(self.binding(name)?, value);
                if let (
                    Some(import_identity),
                    Some(point),
                    E::Borrow {
                        place,
                        value_type:
                            Type::Reference {
                                mutable: true,
                                pointee,
                            },
                    },
                ) = (&self.import_identity, self.mir_point, e)
                    && matches!(
                        pointee.as_ref(),
                        Type::I32 | Type::U8 | Type::U16 | Type::U32
                    )
                    && let E::Deref { reference, .. } = place.as_ref()
                    && let E::Local { name: parent } = reference.as_ref()
                    && let (Some(parent), Some(child)) = (parent.source_name(), name.source_name())
                    && let ProgramStatement::Assign { source, .. } = &mut assignment
                {
                    *source = StatementAssignSource::new(ReferenceBorrowSourceId {
                        import_identity: import_identity.clone(),
                        function: self.function.into(),
                        block: point.block,
                        statement: point.statement,
                        parent: parent.into(),
                        child: child.into(),
                    });
                }
                Ok(program_seq(checks, assignment))
            }
        }
    }

    fn callee(&self, name: &str) -> Result<&'ctx Function, String> {
        self.functions
            .get(name)
            .copied()
            .ok_or_else(|| "missing Rust call definition".into())
    }

    fn prepared_arguments(
        &mut self,
        callee: &Function,
        args: &[E],
    ) -> Result<(ProgramStatement, Vec<ProgramExpression>), String> {
        self.typed_arguments(callee.parameters.iter().map(|p| &p.value_type), args)
    }

    /// Arguments checked against the parameter types they are passed for.
    fn typed_arguments<'a>(
        &mut self,
        types: impl ExactSizeIterator<Item = &'a Type>,
        args: &[E],
    ) -> Result<(ProgramStatement, Vec<ProgramExpression>), String> {
        if types.len() != args.len() {
            return Err("Rust call argument count disagrees with callee".into());
        }
        // Each argument's own work, and the values it passes, or the scalar
        // value it still has to pass once every argument's work is known.
        // Every argument occupies one slot, including a wide reference.
        // Its data and count are captured at the same evaluation point.
        let mut pieces = Vec::with_capacity(types.len());
        for (argument, ty) in args.iter().zip(types) {
            let (prefix, value) = match &ty {
                Type::Record { .. } => (
                    program_skip(),
                    match argument {
                        E::Local { name } if self.owned_locals.contains(name) => {
                            crate::kernel::program_expression::variable(self.binding(name)?)
                        }
                        E::CallResult { keeps: false, .. } => self.expr(argument)?,
                        _ => return Err("owned call operand has no supported value".into()),
                    },
                ),
                _ if ty.is_wide_reference() => self.slice_operand(argument, ty)?,
                _ => self.prepared_expr(argument)?,
            };
            pieces.push((prefix, value, ty));
        }
        // The call reads its arguments after all of their work, so a local or
        // a literal is passed as itself only when no later work could change
        // it; any other value is captured where its own work ends.
        let last_effect = pieces.iter().rposition(|(prefix, _, _)| !no_effect(prefix));
        let mut checks = program_skip();
        let mut values = Vec::new();
        for (index, (prefix, value, value_type)) in pieces.into_iter().enumerate() {
            let stable = last_effect.is_none_or(|last| index > last);
            checks = program_seq(checks, prefix);
            if matches!(value_type, Type::Record { .. })
                || (value_type.is_wide_reference()
                    && (stable || matches!(value, ProgramExpression::StepResult { .. })))
            {
                values.push(value);
                continue;
            }
            let reference = matches!(value_type, Type::Reference { .. });
            let (capture, value) =
                if !reference && matches!(value, ProgramExpression::StepResult { .. }) {
                    (program_skip(), value)
                } else if stable && !reference && direct_operand(&value) {
                    let interface_type = scalar_type(value_type)?.to_kernel_type();
                    (
                        program_skip(),
                        crate::kernel::program_expression::cast(value, interface_type),
                    )
                } else if stable && reference && borrowed_local(&value) {
                    // A borrow of a local, or a reference a local holds, is
                    // read once, by the call, so its view is formed there.
                    let interface_type = scalar_type(value_type)?.to_kernel_type();
                    let constant = matches!(value_type, Type::Reference { mutable: false, .. });
                    (
                        program_skip(),
                        reference_view(value, interface_type, false, constant),
                    )
                } else {
                    self.capture_operand(value, value_type)?
                };
            checks = program_seq(checks, capture);
            values.push(value);
        }
        Ok((checks, values))
    }

    /// Stage an operand if a later expression could change it or reading it
    /// involves work. A guard observes the result and its final use ends it.
    fn read_operand(
        &self,
        value: ProgramExpression,
        value_type: &Type,
        stable: bool,
    ) -> Result<(ProgramStatement, ProgramExpression, ProgramExpression), String> {
        if !matches!(value_type, Type::Reference { .. })
            && matches!(value, ProgramExpression::StepResult { .. })
        {
            return Ok((program_skip(), observe_operand(value.clone()), value));
        }
        if stable && !matches!(value_type, Type::Reference { .. }) && direct_operand(&value) {
            let interface_type = scalar_type(value_type)?.to_kernel_type();
            let guard = crate::kernel::program_expression::cast(value.clone(), interface_type);
            return Ok((program_skip(), guard, value));
        }
        let (capture, result) = self.capture_operand(value, value_type)?;
        Ok((capture, observe_operand(result.clone()), result))
    }

    fn capture_operand(
        &self,
        value: ProgramExpression,
        value_type: &Type,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        self.capture_operand_at(self.result_step(), value, value_type)
    }

    fn capture_operand_at(
        &self,
        step: u32,
        value: ProgramExpression,
        value_type: &Type,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        let interface_type = scalar_type(value_type)?.to_kernel_type();
        let constant = matches!(value_type, Type::Reference { mutable: false, .. });
        let expression = if matches!(value_type, Type::Reference { .. }) {
            reference_view(value, interface_type, false, constant)
        } else {
            crate::kernel::program_expression::cast(value, interface_type)
        };
        Ok((
            typed_value_step(vec![step], expression, interface_type, constant),
            ProgramExpression::StepResult {
                step,
                origin: crate::kernel::StepOrigin::Value("Rust operand"),
                ends: true,
            },
        ))
    }

    fn prepared_closure(
        &mut self,
        function: &str,
        site: &crate::kernel::ClosureSite,
        captures: &[E],
        value_type: &Type,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        let closure = self
            .functions
            .get(function)
            .ok_or("Rust closure instance of an unknown closure")?;
        let Some((parameters, result)) = value_type.callback() else {
            return Err("Rust closure instance requires a callable type".into());
        };
        if closure.captures != captures.len()
            || closure.return_type != *result
            || closure.parameters.len() != closure.captures + parameters.len()
            || closure.parameters[closure.captures..]
                .iter()
                .zip(parameters)
                .any(|(parameter, expected)| parameter.value_type != *expected)
        {
            return Err(format!(
                "Rust closure instance of `{function}` does not have the closure's type"
            ));
        }
        let mut checks = program_skip();
        let mut values = Vec::new();
        for capture in captures {
            let (capture_checks, value) = self.prepared_expr(capture)?;
            checks = program_seq(checks, capture_checks);
            values.push(value);
        }
        let (call, result) = crate::kernel::program_create_closure(
            self.result_step(),
            function.to_owned(),
            values,
            Some(site.clone()),
        );
        Ok((program_seq(checks, call), result))
    }

    // Read operands once, in source order. Generated asserts are checked
    // execution obligations. The operator uses the same retained operands.
    fn prepared_expr(&mut self, e: &E) -> Result<(ProgramStatement, ProgramExpression), String> {
        match e {
            E::SharedArrayOptionElement { option } => self.shared_array_option_element(option),
            // A component of a tuple read in place, as an enumeration's
            // `(option as Some).0.1`, owes the checks its tuple's read owes.
            E::TupleField {
                base,
                components,
                index,
            } => {
                let (checks, base) = self.prepared_expr(base)?;
                Ok((checks, tuples::tuple_field(base, components, *index)?))
            }
            E::ClosureInstance {
                function,
                site,
                captures,
                value_type,
            } => self.prepared_closure(function, site, captures, value_type),
            E::EnumConstruct {
                name,
                variant,
                fields,
            } if *name == super::names::option_type_name("&str") && variant == "Some" => {
                let [field] = fields.as_slice() else {
                    return Err("Some requires one string slice".into());
                };
                let (checks, value) = self.slice_operand(field, &Type::str_ref())?;
                Ok((checks, enum_construct(name, variant, [Ok(value)])?))
            }
            E::TupleConstruct { components, fields } => self.prepared_tuple(components, fields),
            E::Call {
                function,
                arguments,
            } => {
                let callee = self.callee(function)?;
                let (prefix, arguments) = self.prepared_arguments(callee, arguments)?;
                let (mut call, result) = self.call_value(function, arguments);
                let value_type = value_program_type(&callee.return_type)?;
                let ProgramStatement::CallResult {
                    result_type,
                    result_pointee_constant,
                    ..
                } = &mut call
                else {
                    unreachable!("a value-producing call");
                };
                *result_type = Some(value_type);
                *result_pointee_constant =
                    matches!(callee.return_type, Type::Reference { mutable: false, .. });
                Ok((program_seq(prefix, call), result))
            }
            E::Index { .. } => {
                let (checks, pointer) = self.prepared_address(e)?;
                // Reserve the load identity before resolving the indexed place type.
                Ok((
                    checks,
                    self.load_with_source(pointer, |cx| cx.place_type(e), None)?,
                ))
            }
            E::Borrow { place, value_type } if matches!(place.as_ref(), E::Index { .. }) => {
                let (checks, pointer) = self.prepared_address(place)?;
                Ok((
                    checks,
                    reference_view(
                        pointer,
                        scalar_type(value_type)?.to_kernel_type(),
                        false,
                        false,
                    ),
                ))
            }
            E::Binary {
                operator,
                left_type,
                right_type,
                left,
                right,
            } => {
                let (left_prefix, left_value) = self.prepared_expr(left)?;
                if operator == "and" || operator == "or" {
                    if *left_type != Type::Bool || *right_type != Type::Bool {
                        return Err("Rust logical operators require bool operands".into());
                    }
                    let step = self.result_step();
                    let (right_prefix, right_value) = self.prepared_expr(right)?;
                    let right = program_seq(
                        right_prefix,
                        typed_value_step(vec![step], right_value, ProgramType::Bool, false),
                    );
                    let skipped_value = ProgramExpression::value(crate::kernel::bool_value(
                        u32::from(operator == "or"),
                    ));
                    let skipped =
                        typed_value_step(vec![step], skipped_value, ProgramType::Bool, false);
                    let (kind, yes, no) = if operator == "and" {
                        (OperatorKind::And, right, skipped)
                    } else {
                        (OperatorKind::Or, skipped, right)
                    };
                    return Ok((
                        program_seq(
                            left_prefix,
                            program_if(branch_condition(left_value), yes, no),
                        ),
                        ProgramExpression::StepResult {
                            step,
                            origin: StepOrigin::Operator(kind),
                            ends: true,
                        },
                    ));
                }
                let (right_prefix, right_value) = self.prepared_expr(right)?;
                let right_is_pure = no_effect(&right_prefix);
                // The left operand is read before the right one's own work,
                // so it is used where it is read only when that work has no
                // effect that could change it.
                let (left_capture, left_operand, left_read) = self.read_operand(
                    left_value,
                    left_type,
                    no_effect(&left_prefix) && right_is_pure,
                )?;
                let (right_capture, right_operand, right_read) =
                    self.read_operand(right_value, right_type, right_is_pure)?;
                let prefix = program_seq(
                    program_seq(left_prefix, left_capture),
                    program_seq(right_prefix, right_capture),
                );
                // Append checks to the existing sequence so a check-free
                // expression does not acquire a new execution region.
                let prefix = binary_checks(
                    prefix,
                    operator,
                    left_type,
                    right_type,
                    &left_operand,
                    &right_operand,
                );
                Ok((
                    prefix,
                    binary_value(operator, left_type, right_type, left_read, right_read)?,
                ))
            }
            E::Not { value }
            | E::BitwiseNot { value, .. }
            | E::Cast { value, .. }
            | E::IntegerFrom { value, .. } => {
                let (prefix, value) = self.prepared_expr(value)?;
                let value = match e {
                    E::Not { .. } => crate::kernel::program_expression::bool_value(
                        crate::kernel::program_expression::not(value),
                    ),
                    E::BitwiseNot { value_type, .. } => {
                        rust_bitwise_not(value, scalar_type(value_type)?.to_kernel_type())
                    }
                    E::Cast { value_type, .. } => {
                        rust_scalar_cast(value, scalar_type(value_type)?.to_kernel_type())
                    }
                    E::IntegerFrom {
                        source_type,
                        value_type,
                        ..
                    } => integer_from(value, source_type, value_type)?,
                    _ => unreachable!(),
                };
                Ok((prefix, value))
            }
            _ => Ok((program_skip(), self.expr(e)?)),
        }
    }
    /// Whether `slice` is a shared byte slice whose parts never change while
    /// it is read: a shared slice local, a shared borrow of one, or a shared
    /// slice of an array.
    pub(super) fn shared_byte_slice(&self, slice: &E) -> bool {
        match slice {
            E::StringLiteral { .. } | E::ArrayToSlice { mutable: false, .. } => true,
            slice
                if tuples::slice_component(slice).is_some_and(|ty| {
                    ty.is_str_ref() || matches!(ty.as_slice_ref(), Some((Type::U8, false)))
                }) =>
            {
                true
            }
            slice => shared_slice_local(slice)
                .is_some_and(|name| self.slice_reference(name) == Some((byte_slice(), true))),
        }
    }

    /// Preserve the wide value while moving, reborrowing and passing it.
    /// A conversion of a fixed array introduces a count; indexing and
    /// selecting a subrange are the operations that need the parts.
    fn wide_operand(
        &mut self,
        e: &E,
        ty: ProgramType,
        constant: bool,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        use crate::kernel::program_expression::variable;
        let (value, actual, shared) = match e {
            E::StringLiteral { .. } => (self.expr(e)?, ProgramType::Str.ptr(), true),
            E::Local { name } => {
                let (actual, shared) = self
                    .slice_reference(name)
                    .ok_or("unknown Rust slice reference")?;
                (variable(self.binding(name)?), actual, shared)
            }
            E::Borrow { place, value_type } if value_type.is_wide_reference() => {
                let shared = matches!(value_type, Type::Reference { mutable: false, .. });
                if scalar_type(value_type)?.to_kernel_type() != ty || (shared && !constant) {
                    return Err("Rust slice reborrow type mismatch".into());
                }
                return self.wide_operand(place, ty, shared);
            }
            E::TupleField { .. } if let Some(ty) = tuples::slice_component(e) => {
                let actual = scalar_type(ty)?.to_kernel_type();
                (
                    self.expr(e)?,
                    actual,
                    ty.is_str_ref() || ty.is_shared_slice(),
                )
            }
            E::EnumField {
                name,
                variant,
                index,
                ..
            } => {
                // A shared wide reference stored in an enum keeps its
                // declared view, including the distinction between &str and &[u8].
                let schema = ImportedTypes::get(name)?.algebraic_type();
                match schema
                    .variant(variant)
                    .and_then(|declared| declared.fields.get(*index))
                {
                    Some(AlgebraicValueType::Program(actual)) if actual.is_slice_pointer() => {
                        (self.expr(e)?, *actual, true)
                    }
                    _ => return Err("expected a Rust slice value".into()),
                }
            }
            E::ChunkOptionSlice { option } => (
                variable(&self.chunk_option(option)?.slice),
                byte_slice(),
                true,
            ),
            E::ChunkRemainder { iterator } => (
                variable(&self.chunk_iterator(iterator)?.remainder),
                byte_slice(),
                true,
            ),
            E::ArrayToSlice { array, mutable } => {
                let (pointer, length, element) = self.indexed_parts(array)?;
                if *mutable && self.array_source_is_constant(array)? {
                    return Err("mutable array coercion requires a mutable source".into());
                }
                (
                    slice_value(pointer, element.ptr(), length, !mutable),
                    element.slice().ptr(),
                    !mutable,
                )
            }
            E::CallResult { .. } => return Ok((program_skip(), self.expr(e)?)),
            _ => return Err("expected a Rust slice value".into()),
        };
        if ty != actual {
            return Err("Rust slice element mismatch".into());
        }
        if shared && !constant {
            return Err("mutable slice reborrow requires a mutable source".into());
        }
        let value = if constant && !shared {
            reference_view(value, ty, false, true)
        } else {
            value
        };
        Ok((self.chunk_slice_checks(e)?, value))
    }

    pub(super) fn slice_operand(
        &mut self,
        e: &E,
        value_type: &Type,
    ) -> Result<(ProgramStatement, ProgramExpression), String> {
        let ty = slice_program_type(value_type)?.ok_or("a slice operand has a slice type")?;
        let constant = matches!(value_type, Type::Reference { mutable: false, .. });
        self.wide_operand(e, ty, constant)
    }

    fn array_source_is_constant(&self, e: &E) -> Result<bool, String> {
        match e {
            E::Local { name } => self
                .array_parts(name)
                .map(|a| a.2)
                .ok_or("unknown array source".into()),
            E::Deref { reference, .. } => self.array_source_is_constant(reference),
            E::Field { base, .. } => match base.as_ref() {
                E::Local { name } if self.owned_locals.contains(name) => Ok(false),
                E::Deref { reference, .. } => match reference.as_ref() {
                    E::Local { name } => self
                        .places
                        .get(name)
                        .map(|(_, constant)| *constant)
                        .ok_or("unknown record reference".into()),
                    _ => Err("array field requires a record reference local".into()),
                },
                _ => Err("array field requires a borrowed record".into()),
            },
            E::Borrow {
                value_type: Type::Reference { mutable, .. },
                ..
            } => Ok(!mutable),
            _ => Err("array coercion requires a fixed array place".into()),
        }
    }
    fn indexed_parts(
        &mut self,
        e: &E,
    ) -> Result<(ProgramExpression, ProgramExpression, ProgramType), String> {
        match self.indexed_source(e)? {
            IndexedSource::Slice(value, ty) => {
                let (data, length) = slice_components(value);
                Ok((data, length, ty.slice_element().expect("wide reference")))
            }
            IndexedSource::Array {
                pointer,
                length,
                element,
            } => Ok((
                pointer,
                crate::kernel::program_expression::uint64_literal(length),
                element,
            )),
        }
    }

    fn indexed_source(&mut self, e: &E) -> Result<IndexedSource, String> {
        use crate::kernel::program_expression::variable;
        match e {
            E::StringLiteral { .. } => {
                Ok(IndexedSource::Slice(self.expr(e)?, ProgramType::Str.ptr()))
            }
            E::Borrow { place, value_type } => {
                if value_type.is_wide_reference() {
                    let ty = scalar_type(value_type)?.to_kernel_type();
                    let constant = matches!(value_type, Type::Reference { mutable: false, .. });
                    let (checks, value) = self.wide_operand(place, ty, constant)?;
                    if !no_effect(&checks) {
                        return Err("a guarded slice must be bound before indexing".into());
                    }
                    return Ok(IndexedSource::Slice(value, ty));
                }
                if matches!(value_type, Type::Reference { mutable: true, .. })
                    && self.array_source_is_constant(place)?
                {
                    return Err(
                        "mutable array field borrow requires a mutable record reference".into(),
                    );
                }
                self.indexed_source(place)
            }
            E::Deref { reference, .. } => self.indexed_source(reference),
            E::TupleField { .. } if let Some(ty) = tuples::slice_component(e) => Ok(
                IndexedSource::Slice(self.expr(e)?, scalar_type(ty)?.to_kernel_type()),
            ),
            E::Local { name } if let Some((ty, _)) = self.slice_reference(name) => {
                Ok(IndexedSource::Slice(variable(self.binding(name)?), ty))
            }
            E::ArrayToSlice {
                array,
                mutable: false,
            } => self.indexed_source(array),
            E::Local { name } if let Some((length, element, _)) = self.array_parts(name) => {
                Ok(IndexedSource::Array {
                    pointer: self.array_pointer(name)?,
                    length,
                    element,
                })
            }
            E::Field { record, field, .. } => {
                let (_, ty) = *self
                    .fields
                    .get(&(record.as_str(), field.as_str()))
                    .ok_or("unknown Rust array field")?;
                let (element, length) = ty
                    .array_parts()
                    .ok_or("indexed Rust field is not a scalar array")?;
                let constant = self.array_source_is_constant(e)?;
                let pointer = reference_view(self.address(e)?, element.ptr(), false, constant);
                Ok(IndexedSource::Array {
                    pointer,
                    length: u64::from(length),
                    element,
                })
            }
            E::ChunkRemainder { iterator } => Ok(IndexedSource::Slice(
                variable(&self.chunk_iterator(iterator)?.remainder),
                byte_slice(),
            )),
            E::ChunkOptionSlice { option } => Ok(IndexedSource::Slice(
                variable(&self.chunk_option(option)?.slice),
                byte_slice(),
            )),
            _ => Err("expected an array or a slice to index".into()),
        }
    }
    fn array_pointer(&self, name: &MirLocalId) -> Result<ProgramExpression, String> {
        let (_, element, constant) = self.array_parts(name).ok_or("unknown fixed array")?;
        let pointer_type = element.ptr();
        Ok(reference_view(
            crate::kernel::program_expression::variable(self.binding(name)?),
            pointer_type,
            false,
            constant,
        ))
    }
    fn prepared_address(&mut self, e: &E) -> Result<(ProgramStatement, ProgramExpression), String> {
        if let E::Index { slice, index } = e {
            let (pointer, length, _) = self.indexed_parts(slice)?;
            let (checks, value) = self.prepared_expr(index)?;
            let (capture, index) = self.capture_operand(value, &Type::Usize)?;
            // The index keeps its own type, as the contract's place does.
            let offset = index.clone();
            return Ok((
                program_seq(
                    checks,
                    program_seq(
                        capture,
                        program_labeled_assert(
                            crate::kernel::program_expression::less_than(
                                observe_operand(index.clone()),
                                length,
                            ),
                            if tuples::slice_component(slice).is_some()
                                || matches!(slice.as_ref(), E::Local { name } if self.slice_reference(name).is_some())
                            {
                                "Rust slice index panic check"
                            } else {
                                "Rust array index panic check"
                            },
                        ),
                    ),
                ),
                crate::kernel::program_expression::add(pointer, offset),
            ));
        }
        Ok((program_skip(), self.address(e)?))
    }
    /// The offset of `record`'s `field` in its layout: a number, or for a
    /// symbolic layout its `offsetof` term. The export's own `offset` is
    /// read only through the layout.
    pub(super) fn field_offset(
        &self,
        record: &str,
        field: &str,
    ) -> Result<crate::kernel::LayoutOffset, String> {
        self.fields
            .get(&(record, field))
            .map(|(offset, _)| *offset)
            .ok_or_else(|| "unknown Rust field".into())
    }
    fn address(&mut self, e: &E) -> Result<ProgramExpression, String> {
        match e {
            E::Local { name } if self.is_local_array(name) => self.array_pointer(name),
            E::Deref { reference, .. } => self.expr(reference),
            E::Field {
                base,
                record,
                field,
            } => {
                let offset = self.field_offset(record, field)?;
                // Field bases are either record references or local stack objects.
                let pointer = match base.as_ref() {
                    E::Deref { reference, .. } => self.expr(reference)?,
                    _ => self.expr(base)?,
                };
                Ok(crate::kernel::program_expression::pointer_offset_bytes(
                    pointer, offset,
                ))
            }
            E::Local { name } if self.owned_locals.contains(name) => Ok(
                crate::kernel::program_expression::variable(self.binding(name)?),
            ),
            E::Local { name } if self.addressable_locals.contains(name) => {
                Ok(ProgramExpression::AddressOf(Box::new(
                    crate::kernel::program_expression::variable(self.binding(name)?),
                )))
            }
            E::Local { name } if self.memory_values.contains_key(name) => {
                let ProgramType::Parameter(value_type) = self.memory_values[name] else {
                    return Err(
                        "a memory-backed Rust local holds an enum or type-parameter value".into(),
                    );
                };
                Ok(crate::kernel::program_expression::cast(
                    crate::kernel::program_expression::variable(self.binding(name)?),
                    ProgramType::Parameter(value_type).ptr(),
                ))
            }
            _ => Err("only reference-backed Rust places can be borrowed or stored".into()),
        }
    }
    fn place_type(&mut self, e: &E) -> Result<ProgramType, String> {
        match e {
            E::Index { slice, .. } => Ok(self.indexed_parts(slice)?.2),
            E::Field { record, field, .. } => self
                .fields
                .get(&(record.as_str(), field.as_str()))
                .map(|(_, t)| *t)
                .ok_or("unknown Rust field type".into()),
            E::Deref { value_type, .. } => Ok(scalar_type(value_type)?.to_kernel_type()),
            _ => Err("unsupported Rust memory place type".into()),
        }
    }
    /// `e` as a branch's or loop's condition ([`branch_condition`]).
    fn condition(&mut self, e: &E) -> Result<ProgramExpression, String> {
        self.expr(e).map(branch_condition)
    }

    fn expr(&mut self, e: &E) -> Result<ProgramExpression, String> {
        match e {
            E::CallResult {
                call,
                function,
                keeps,
            } => Ok(ProgramExpression::StepResult {
                step: *call,
                origin: crate::kernel::StepOrigin::Call(
                    function
                        .source_name()
                        .ok_or("unsupported Rust construct: unnamed function pointer result")?
                        .to_owned(),
                ),
                ends: !*keeps,
            }),
            E::SharedArrayHasNext { iterator } => self.shared_array_has_next(iterator),
            E::RangeBound { range, end } => {
                let storage = self.ranges.get(range).ok_or("missing Rust index range")?;
                Ok(crate::kernel::program_expression::variable(
                    &storage.bounds[usize::from(*end)],
                ))
            }
            E::RangeHasNext { iterator } => self.range_has_next(iterator),
            E::SharedArrayOptionTag { option } => Ok(crate::kernel::program_expression::variable(
                &self.shared_array_option(option)?.tag,
            )),
            E::SharedArrayOptionElement { .. } => {
                Err("shared Option payload requires checked preparation".into())
            }
            E::ChunkHasNext { iterator } => self.chunk_has_next(iterator),
            E::ChunkOptionTag { option } => Ok(crate::kernel::program_expression::variable(
                &self.chunk_option(option)?.tag,
            )),
            E::VariantIs { value, variant } => Ok(ProgramExpression::EnumIs {
                value: Box::new(self.expr(value)?),
                variant: variant.clone(),
            }),
            E::ChunkOptionSlice { .. } | E::ChunkRemainder { .. } | E::ArrayToSlice { .. } => {
                Err("Rust slices require pointer-plus-length preparation".into())
            }
            E::Array { .. } | E::Repeat { .. } => {
                Err("array values require whole-array assignment".into())
            }
            E::Integer { value } => Ok(crate::kernel::program_expression::int32_literal(
                *value as u32,
            )),
            E::UsizeInteger { value } => {
                Ok(crate::kernel::program_expression::uint64_literal(*value))
            }
            E::EnumConstruct {
                name,
                variant,
                fields,
            } => enum_construct(name, variant, fields.iter().map(|field| self.expr(field))),
            E::EnumField {
                base,
                variant,
                index,
                ..
            } => Ok(ProgramExpression::EnumField {
                value: Box::new(self.expr(base)?),
                variant: variant.clone(),
                index: *index,
            }),
            E::TupleConstruct { .. } => Err("Rust tuple values require checked preparation".into()),
            E::TupleField {
                base,
                components,
                index,
            } => tuples::tuple_field(self.expr(base)?, components, *index),
            E::SliceLength { slice } => Ok(self.indexed_parts(slice)?.1),
            E::Index { .. } => Err("indexed Rust places require checked preparation".into()),
            E::UnsignedInteger { value, value_type } => match value_type {
                Type::U8 => Ok(crate::kernel::program_expression::uint8_literal(
                    u8::try_from(*value).map_err(|_| "Rust u8 literal out of range")?,
                )),
                Type::U16 => Ok(crate::kernel::program_expression::cast(
                    crate::kernel::program_expression::int32_literal(
                        u16::try_from(*value).map_err(|_| "Rust u16 literal out of range")? as u32,
                    ),
                    ProgramType::UInt16,
                )),
                Type::U32 => Ok(crate::kernel::program_expression::uint32_literal(
                    u32::try_from(*value).map_err(|_| "Rust u32 literal out of range")?,
                )),
                Type::U64 | Type::Usize => {
                    Ok(crate::kernel::program_expression::uint64_literal(*value))
                }
                _ => Err("unsigned literal needs an unsigned Rust type".into()),
            },
            E::SignedInteger { value, value_type } => match value_type {
                Type::I8 => Ok(crate::kernel::program_expression::cast(
                    crate::kernel::program_expression::int32_literal(
                        i8::try_from(*value).map_err(|_| "Rust i8 literal out of range")? as i32
                            as u32,
                    ),
                    ProgramType::Int8,
                )),
                Type::I16 => Ok(crate::kernel::program_expression::cast(
                    crate::kernel::program_expression::int32_literal(
                        i16::try_from(*value).map_err(|_| "Rust i16 literal out of range")? as i32
                            as u32,
                    ),
                    ProgramType::Int16,
                )),
                Type::I32 => Ok(crate::kernel::program_expression::int32_literal(
                    i32::try_from(*value).map_err(|_| "Rust i32 literal out of range")? as u32,
                )),
                Type::I64 | Type::Isize => {
                    Ok(crate::kernel::program_expression::int64_literal(*value))
                }
                _ => Err("signed literal needs a signed Rust type".into()),
            },
            E::StringLiteral { ordinal, text } => {
                let literal = self.literals.entry(*ordinal).or_insert_with(|| {
                    let id = crate::kernel::StringLiteralId::new(self.function, *ordinal)
                        .with_source(self.source);
                    crate::kernel::StringLiteral::from_bytes(id, text.as_bytes().to_vec())
                });
                // A literal carries the UTF-8 guarantee. Build its byte range
                // once and retain both parts when giving it its `&str` type.
                let bytes = slice_value(
                    ProgramExpression::StringLiteral(literal.identity().clone()),
                    ProgramType::UInt8.ptr(),
                    program_expression::uint64_literal(text.len() as u64),
                    true,
                );
                Ok(reference_view(bytes, ProgramType::Str.ptr(), false, true))
            }
            E::Boolean { value } => Ok(crate::kernel::program_expression::int32_literal(
                u32::from(*value),
            )),
            E::IntegerFrom {
                value,
                source_type,
                value_type,
            } => {
                let value = self.expr(value)?;
                integer_from(value, source_type, value_type)
            }
            E::Local { name } if self.scalar_operands.contains_key(name) => {
                let (step, last_use, _) = self.scalar_operands[name];
                Ok(ProgramExpression::StepResult {
                    step,
                    origin: crate::kernel::StepOrigin::Value("Rust operand"),
                    ends: last_use.is_some() && self.mir_point == last_use,
                })
            }
            E::Local { name } if self.memory_values.contains_key(name) => {
                let value_type = self.memory_values[name];
                Ok(crate::kernel::program_expression::typed_load(
                    self.address(e)?,
                    value_type,
                ))
            }
            E::Local { name } => {
                if !self.locals.contains(name) {
                    return Err(format!("unknown Rust local `{name}`"));
                }
                Ok(crate::kernel::program_expression::variable(
                    self.binding(name)?,
                ))
            }
            E::Not { value } => Ok(crate::kernel::program_expression::bool_value(
                crate::kernel::program_expression::not(self.expr(value)?),
            )),
            E::Borrow { place, value_type } => {
                if let E::Field { record, field, .. } = place.as_ref()
                    && self
                        .fields
                        .get(&(record.as_str(), field.as_str()))
                        .is_some_and(|(_, ty)| ty.array_parts().is_some())
                    && matches!(value_type, Type::Reference { mutable: true, .. })
                    && self.array_source_is_constant(place)?
                {
                    return Err(
                        "mutable array field borrow requires a mutable record reference".into(),
                    );
                }
                Ok(reference_view(
                    self.address(place)?,
                    scalar_type(value_type)?.to_kernel_type(),
                    false,
                    false,
                ))
            }
            E::Cast { value, value_type } => Ok(rust_scalar_cast(
                self.expr(value)?,
                scalar_type(value_type)?.to_kernel_type(),
            )),
            E::BitwiseNot { value, value_type } => Ok(rust_bitwise_not(
                self.expr(value)?,
                scalar_type(value_type)?.to_kernel_type(),
            )),
            E::Deref { .. } | E::Field { .. } => {
                let value_type = self.place_type(e)?;
                if value_type.array_parts().is_some() {
                    return Err("array fields must be borrowed or indexed; owned field copies are unsupported".into());
                }
                let pointer = self.address(e)?;
                let access = self.reference_source(e, ReferenceAccessKind::Read);
                self.load_with_source(pointer, |_| Ok(value_type), access)
            }
            E::Binary {
                operator,
                left_type,
                right_type,
                left,
                right,
            } => {
                let left = self.expr(left)?;
                let right = self.expr(right)?;
                binary_value(operator, left_type, right_type, left, right)
            }
            E::Call { .. } => Err("nested Rust calls outside statement lowering".into()),
            E::ClosureInstance { .. } => {
                Err("Rust closure instance requires prepared evaluation".into())
            }
            E::FunctionAddress {
                function,
                value_type,
            } => {
                let target = self
                    .functions
                    .get(function.as_str())
                    .ok_or("Rust function pointer to an unknown function")?;
                let Some((parameters, result)) = value_type.callback() else {
                    return Err("Rust function address requires a function-pointer type".into());
                };
                if !matches_signature(target, 0, parameters, result) {
                    return Err(format!(
                        "Rust function address `{function}` does not have its function's type"
                    ));
                }
                Ok(crate::kernel::program_expression::function_address(
                    function,
                ))
            }
        }
    }
}

#[cfg(test)]
fn check_iterator_field_collisions<const N: usize>(
    mut export: RustExport,
    function: &str,
    is_iterator: impl Fn(&Type) -> bool,
    fields: [&str; N],
    value_type: Type,
) {
    let function = export
        .functions
        .iter_mut()
        .find(|f| f.name == function)
        .unwrap();
    let mir = function.mir.as_mut().unwrap();
    let iterator = mir
        .locals
        .iter()
        .find(|local| is_iterator(&local.value_type))
        .unwrap();
    let colliding = fields.map(|field| super::schema::Place {
        name: format!("{}_{field}", iterator.name).into(),
        value_type: value_type.clone(),
        span: iterator.span.clone(),
    });
    mir.locals.extend(colliding);
    lower(&export).unwrap();
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/languages/rust/lowering/tests.rs");
}
