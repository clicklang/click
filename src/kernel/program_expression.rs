//! Constructors and traversal for the shared executable program-expression model.

use super::*;

/// Resolve a chain of field selections from its operand's declaration.
/// The parser, contract checker and evaluator have different sources for
/// the type of a local or call result. They use the same field rules.
pub fn projected_value_type(
    expression: &ProgramExpression,
    declared: impl FnOnce(&ProgramExpression) -> Option<ProgramType>,
) -> Option<ProgramType> {
    use ProgramExpression::*;
    crate::instrumentation::record_deterministic_work(1);
    match expression {
        Value(value) => Some(value.program_type()),
        EnumConstruct { enum_type, .. } => Some(ProgramType::Parameter(*enum_type)),
        EnumField {
            value,
            variant,
            index,
        } => {
            let ProgramType::Parameter(ty) = projected_value_type(value, declared)? else {
                return None;
            };
            ty.algebraic_type().program_field_type(variant, *index)
        }
        EnumProject { value, projection } => {
            projection.result_type(projected_value_type(value, declared)?)
        }
        other => declared(other),
    }
}

/// Visit direct children in source order. Callers decide whether to descend
/// further, e.g. to change how variables are collected under an address.
pub fn for_each_child<'a>(
    expression: &'a ProgramExpression,
    mut visit: impl FnMut(&'a ProgramExpression),
) {
    any_child(expression, |child| {
        visit(child);
        false
    });
}

/// Search direct children in source order, stopping at the first match.
pub fn any_child<'a>(
    expression: &'a ProgramExpression,
    mut matches: impl FnMut(&'a ProgramExpression) -> bool,
) -> bool {
    try_for_each_child(
        expression,
        |child| {
            if matches(child) { Err(()) } else { Ok(()) }
        },
    )
    .is_err()
}

// Match ergonomics give each visitor the same children in the same order,
// with the borrow type of its parent.
macro_rules! child_visitor {
    ($vis:vis $name:ident, $borrow:ty) => {
        /// Visit direct children in source order up to and including the first error.
        $vis fn $name<'a, E>(
            expression: $borrow,
            mut inner: impl FnMut($borrow) -> Result<(), E>,
        ) -> Result<(), E> {
            use ProgramExpression::*;
            match expression {
                StringLiteral(_)
                | Value(_)
                | Variable(_)
                | FunctionAddress(_)
                | StepResult { .. } => Ok(()),
                Cast { expression, .. } => inner(expression),
                Negate(expression)
                | FloatNegate(expression)
                | FloatClassification { expression, .. }
                | Pack { value: expression, .. }
                | EnumProject { value: expression, .. }
                | EnumField {
                    value: expression, ..
                }
                | EnumIs {
                    value: expression, ..
                }
                | SliceLength(expression)
                | SliceData(expression) => inner(expression),
                EnumConstruct { fields, .. } => {
                    for field in fields {
                        inner(field)?;
                    }
                    Ok(())
                }
                Ternary {
                    condition,
                    then_branch,
                    else_branch,
                } => {
                    inner(condition)?;
                    inner(then_branch)?;
                    inner(else_branch)
                }
                AddressOf(body) | CheckedObjectAddress(_, body) => inner(body),
                PointerOffsetBytes { pointer, .. }
                | Subobject { pointer, .. }
                | TypedLoad { pointer, .. } => inner(pointer),
                Not(body) | BitwiseNot(body) | Load(body) => inner(body),
                crate::kernel::binary_c_expression!(left, right)
                | SliceFromRawParts {
                    data: left,
                    count: right,
                } => {
                    inner(left)?;
                    inner(right)
                }
            }
        }
    };
}

child_visitor!(pub try_for_each_child, &'a ProgramExpression);
child_visitor!(pub(crate) try_for_each_child_mut, &'a mut ProgramExpression);

/// Visit direct children mutably in source order.
pub fn for_each_child_mut(
    expression: &mut ProgramExpression,
    mut visit: impl FnMut(&mut ProgramExpression),
) {
    let Ok(()) = try_for_each_child_mut(expression, |child| {
        visit(child);
        Ok::<_, std::convert::Infallible>(())
    });
}

pub(super) fn collect_variables(
    expression: &ProgramExpression,
    names: &mut std::collections::BTreeSet<BindingName>,
) {
    if let ProgramExpression::Variable(name) = expression {
        names.insert(name.clone());
    } else {
        for_each_child(expression, |child| collect_variables(child, names));
    }
}

pub fn variable(name: impl Into<BindingName>) -> ProgramExpression {
    ProgramExpression::Variable(name.into())
}

pub fn function_address(name: impl Into<String>) -> ProgramExpression {
    ProgramExpression::FunctionAddress(name.into())
}

pub fn cast(expression: ProgramExpression, target_type: ProgramType) -> ProgramExpression {
    cast_with_pointee_volatile(expression, target_type, false)
}

/// Project an array address onto its elements without changing its bounds.
pub fn array_data(expression: ProgramExpression, element: ProgramType) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(expression),
        target_type: element.ptr(),
        integer_mode: IntegerCastMode::PointerCoercion,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    }
}

pub fn cast_with_pointee_volatile(
    expression: ProgramExpression,
    target_type: ProgramType,
    pointee_volatile: bool,
) -> ProgramExpression {
    cast_with_pointee_qualifiers(expression, target_type, pointee_volatile, false)
}

pub fn cast_with_pointee_qualifiers(
    expression: ProgramExpression,
    target_type: ProgramType,
    pointee_volatile: bool,
    pointee_constant: bool,
) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(expression),
        target_type,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile,
        pointee_constant,
        explicit_qualification: false,
    }
}

/// A cast the C source wrote. Its result has exactly the destination's
/// pointee `const` qualification, so unlike the lowering-inserted casts
/// above it can drop the source pointer's `const`.
pub fn c_source_cast_with_pointee_qualifiers(
    expression: ProgramExpression,
    target_type: ProgramType,
    pointee_volatile: bool,
    pointee_constant: bool,
) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(expression),
        target_type,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile,
        pointee_constant,
        explicit_qualification: true,
    }
}

/// Marks a cast lowered from C source as C's integer conversion
/// (`IntegerCastMode::CConversion`). Any other cast is returned unchanged.
pub fn c_source_integer_conversion(mut expression: ProgramExpression) -> ProgramExpression {
    if let ProgramExpression::Cast { integer_mode, .. } = &mut expression
        && *integer_mode == IntegerCastMode::Standard
    {
        *integer_mode = IntegerCastMode::CConversion;
    }
    expression
}

/// Explicit modulo conversion between admitted machine integer types.
/// The evaluator checks both runtime types. This policy is shared by Rust and
/// C++20; C source conversions use `c_source_integer_conversion`, and a
/// specification's casts keep `cast` and its checked policy.
pub fn integer_cast_modulo(
    expression: ProgramExpression,
    target_type: ProgramType,
) -> ProgramExpression {
    let mut result = cast(expression, target_type);
    if let ProgramExpression::Cast { integer_mode, .. } = &mut result {
        *integer_mode = IntegerCastMode::Modulo;
    }
    result
}

/// The `Bool` value of a Rust comparison, `!` or connective (decision D5):
/// the condition itself, with no path split.
pub fn bool_value(expression: ProgramExpression) -> ProgramExpression {
    let mut result = cast(expression, ProgramType::Bool);
    if let ProgramExpression::Cast { integer_mode, .. } = &mut result {
        *integer_mode = IntegerCastMode::BoolValue;
    }
    result
}

/// A Rust operator on 8- or 16-bit operands at their type `target_type`
/// (decision G4): `operation` retains the operands as written. Most operators
/// produce a native node. Signed division and remainder produce the promoted
/// term converted back under the narrow type's overflow check.
pub fn narrow_arithmetic(
    operation: ProgramExpression,
    target_type: ProgramType,
) -> ProgramExpression {
    let mut result = cast(operation, target_type);
    if let ProgramExpression::Cast { integer_mode, .. } = &mut result {
        *integer_mode = IntegerCastMode::NarrowArithmetic;
    }
    result
}

/// The C++20 uint64-to-int64 rule, distinct from an ordinary C cast.
pub fn uint64_bits_to_int64(expression: ProgramExpression) -> ProgramExpression {
    let mut result = cast(expression, ProgramType::Int64);
    if let ProgramExpression::Cast { integer_mode, .. } = &mut result {
        *integer_mode = IntegerCastMode::UInt64BitsToInt64;
    }
    result
}

pub fn conditional(
    condition: ProgramExpression,
    then_branch: ProgramExpression,
    else_branch: ProgramExpression,
) -> ProgramExpression {
    ProgramExpression::Ternary {
        condition: Box::new(condition),
        then_branch: Box::new(then_branch),
        else_branch: Box::new(else_branch),
    }
}

pub fn float_classification(
    expression: ProgramExpression,
    classification: FloatClassification,
) -> ProgramExpression {
    ProgramExpression::FloatClassification {
        expression: Box::new(expression),
        classification,
    }
}

pub fn float_negate(expression: ProgramExpression) -> ProgramExpression {
    ProgramExpression::FloatNegate(Box::new(expression))
}

pub fn addr_of(name: impl Into<BindingName>) -> ProgramExpression {
    ProgramExpression::AddressOf(Box::new(variable(name)))
}

/// A non-reading check of the storage denoted by an lvalue.
pub fn checked_object_address(lvalue: ProgramExpression) -> ProgramExpression {
    ProgramExpression::CheckedObjectAddress(ObjectExtent::FromType, Box::new(lvalue))
}

/// Bind a reference to a whole record without a read or a change to the
/// source pointer's designation. Its complete extent must be live.
pub fn checked_record_address(
    pointer: ProgramExpression,
    record_type: ProgramType,
    bytes: u32,
) -> ProgramExpression {
    ProgramExpression::CheckedObjectAddress(
        ObjectExtent::Record(bytes),
        Box::new(typed_load(pointer, record_type)),
    )
}

pub fn pointer_offset_bytes(
    pointer: ProgramExpression,
    bytes: impl Into<crate::kernel::LayoutOffset>,
) -> ProgramExpression {
    let bytes = bytes.into();
    if bytes == crate::kernel::LayoutOffset::Bytes(0) {
        pointer
    } else {
        ProgramExpression::PointerOffsetBytes {
            pointer: Box::new(pointer),
            bytes,
        }
    }
}

pub fn checked_integer_literal(value: MachineIntegerConstant) -> ProgramExpression {
    ProgramExpression::value(ExecutionValue::Shared(KernelMachineLiteral::constant_term(
        value,
    )))
}

pub(in crate::kernel) fn layout_query_root(name: String) -> KernelTerm {
    KernelTerm::machine_word_call(MachineIntegerType::UInt64, name, Vec::new())
}

fn machine_literal(format: MachineIntegerType, bits: u128) -> ProgramExpression {
    ProgramExpression::value(ExecutionValue::Shared(KernelTerm::machine_word(
        format, bits,
    )))
}

pub fn int32_literal(value: u32) -> ProgramExpression {
    machine_literal(MachineIntegerType::Int32, u128::from(value))
}

/// A layout's size or offset in bytes. One of 2 GiB or more has C's own type
/// for a size, `size_t`: an `int32` literal would read it as negative.
pub fn layout_bytes_literal(bytes: u32) -> ProgramExpression {
    if i32::try_from(bytes).is_ok() {
        int32_literal(bytes)
    } else {
        uint64_literal(u64::from(bytes))
    }
}

/// An array's stride in cells, which a signed index multiplies. One of 2^31
/// or more is an `int64`: an `int32` literal would read it as negative.
pub fn stride_literal(cells: u32) -> ProgramExpression {
    if i32::try_from(cells).is_ok() {
        int32_literal(cells)
    } else {
        int64_literal(i64::from(cells))
    }
}

pub fn uint8_literal(value: u8) -> ProgramExpression {
    machine_literal(MachineIntegerType::UInt8, u128::from(value))
}

pub fn uint32_literal(value: u32) -> ProgramExpression {
    machine_literal(MachineIntegerType::UInt32, u128::from(value))
}

pub fn int128_literal(value: i128) -> ProgramExpression {
    machine_literal(MachineIntegerType::Int128, value as u128)
}

pub fn uint128_literal(value: u128) -> ProgramExpression {
    machine_literal(MachineIntegerType::UInt128, value)
}

pub fn int64_literal(value: i64) -> ProgramExpression {
    machine_literal(MachineIntegerType::Int64, u128::from(value as u64))
}

pub fn uint64_literal(value: u64) -> ProgramExpression {
    machine_literal(MachineIntegerType::UInt64, u128::from(value))
}

pub fn float32_literal(bits: u32) -> ProgramExpression {
    ProgramExpression::value(float32(crate::kernel::FloatWord::int32_bits(bits)))
}

pub fn float64_literal(bits: u64) -> ProgramExpression {
    ProgramExpression::value(float64(crate::kernel::FloatWord::uint64_bits(bits)))
}

pub fn pointer_value(pointer: Address) -> ProgramExpression {
    ProgramExpression::value(ProgramValue::pointer(pointer))
}

pub fn typed_pointer_value(pointer: Address, program_type: ProgramType) -> ProgramExpression {
    ProgramExpression::value(ProgramValue::typed_pointer(pointer, program_type))
}

pub fn less_than(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::LessThan(Box::new(left), Box::new(right))
}

pub fn less_equal(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::LessEqual(Box::new(left), Box::new(right))
}

pub fn greater_than(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::GreaterThan(Box::new(left), Box::new(right))
}

pub fn greater_equal(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::GreaterEqual(Box::new(left), Box::new(right))
}

pub fn equal(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Equal(Box::new(left), Box::new(right))
}

pub fn not_equal(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::NotEqual(Box::new(left), Box::new(right))
}

pub fn not(expression: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Not(Box::new(expression))
}

pub fn and(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::And(Box::new(left), Box::new(right))
}

pub fn or(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Or(Box::new(left), Box::new(right))
}

pub fn add(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Add(Box::new(left), Box::new(right))
}

pub fn subtract(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Subtract(Box::new(left), Box::new(right))
}

pub fn multiply(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Multiply(Box::new(left), Box::new(right))
}

pub fn divide(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Divide(Box::new(left), Box::new(right))
}

pub fn remainder(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Remainder(Box::new(left), Box::new(right))
}

pub fn shift_left(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::ShiftLeft(Box::new(left), Box::new(right))
}

pub fn shift_right(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::ShiftRight(Box::new(left), Box::new(right))
}

pub fn bitwise_and(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::BitwiseAnd(Box::new(left), Box::new(right))
}

pub fn bitwise_or(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::BitwiseOr(Box::new(left), Box::new(right))
}

pub fn bitwise_xor(left: ProgramExpression, right: ProgramExpression) -> ProgramExpression {
    ProgramExpression::BitwiseXor(Box::new(left), Box::new(right))
}

pub fn bitwise_not(expression: ProgramExpression) -> ProgramExpression {
    ProgramExpression::BitwiseNot(Box::new(expression))
}

pub fn load(pointer: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Load(Box::new(pointer))
}

pub fn typed_load(pointer: ProgramExpression, value_type: ProgramType) -> ProgramExpression {
    typed_load_with_source(pointer, value_type, None)
}

pub fn typed_load_with_source(
    pointer: ProgramExpression,
    value_type: ProgramType,
    source: Option<crate::kernel::LoadSourceId>,
) -> ProgramExpression {
    qualified_typed_load_with_source(pointer, value_type, false, None, source)
}

pub fn qualified_typed_load_with_source(
    pointer: ProgramExpression,
    value_type: ProgramType,
    pointee_constant: bool,
    access_class: Option<crate::kernel::effective_type::CAccessClass>,
    source: Option<crate::kernel::LoadSourceId>,
) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile: false,
        pointee_constant,
        access_class,
        source: source
            .map(crate::kernel::ExpressionLoadSource::new)
            .unwrap_or_default(),
    }
}

/// A load of a `value_type` lvalue whose access class the kernel type cannot
/// give (`design/effective-types.md`).
/// A C access of `value_type` through `pointer`, with the access class and
/// volatility its lvalue's type gives (C11 6.5p7, 6.7.3p7).
pub fn classed_load(
    pointer: ProgramExpression,
    value_type: ProgramType,
    access_class: Option<crate::kernel::effective_type::CAccessClass>,
    volatile: bool,
) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile,
        pointee_constant: false,
        access_class,
        source: crate::kernel::ExpressionLoadSource::none(),
    }
}

pub fn qualified_volatile_typed_load(
    pointer: ProgramExpression,
    value_type: ProgramType,
    pointee_constant: bool,
) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile: true,
        pointee_constant,
        access_class: None,
        source: crate::kernel::ExpressionLoadSource::none(),
    }
}

pub fn index(base: ProgramExpression, index: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Index(Box::new(base), Box::new(index))
}

#[test]
fn fallible_child_walk_stops_at_the_first_error_in_source_order() {
    let expression = ProgramExpression::Ternary {
        condition: Box::new(variable("condition")),
        then_branch: Box::new(variable("then")),
        else_branch: Box::new(variable("else")),
    };
    let mut seen = Vec::new();
    let result = try_for_each_child(&expression, |child| {
        seen.push(child.clone());
        if child == &variable("condition") {
            Ok(())
        } else {
            Err(child.clone())
        }
    });
    assert_eq!(result, Err(variable("then")));
    assert_eq!(seen, [variable("condition"), variable("then")]);
}
