//! Integer type decisions shared by bindings, generic calls and observations.
//! The caller resolves names in its lexical scope. No proof facts, evaluation
//! or expected result of a call participate in the choice.

use super::*;
use crate::kernel::MachineIntegerType;
use SyntaxTerm as T;

pub(super) fn is_machine_integer(ty: InterfaceType) -> bool {
    MachineIntegerType::from_program_type(ty.to_kernel_type()).is_some()
}

/// The item type of a `.all`/`.any` range: the type C compares the two
/// endpoints at, and an `int32` where neither is wider than one. An item of
/// a narrower type than an endpoint would leave part of the range out.
pub(super) fn range_item_type(
    start: Option<InterfaceType>,
    end: Option<InterfaceType>,
) -> InterfaceType {
    let format = |ty: Option<InterfaceType>| {
        ty.and_then(|ty| MachineIntegerType::from_program_type(ty.to_kernel_type()))
    };
    let [start, end] = [start, end].map(format);
    // An endpoint of the item's type or a type C converts to it.
    for (item, ty) in [
        (MachineIntegerType::UInt128, InterfaceType::UInt128),
        (MachineIntegerType::Int128, InterfaceType::Int128),
        (
            MachineIntegerType::UInt64,
            InterfaceType::UInt64(LongRank::Long),
        ),
        (
            MachineIntegerType::Int64,
            InterfaceType::Int64(LongRank::Long),
        ),
        (MachineIntegerType::UInt32, InterfaceType::UInt32),
    ] {
        if start == Some(item) || end == Some(item) {
            return ty;
        }
    }
    InterfaceType::Int32
}

/// The types in the body of a valid fold. Mathematical bounds make
/// both names exact. A wide index also requires an exact accumulator,
/// whereas int32 bounds allow either kind. Validation checks the
/// endpoints, the initial value and the body independently.
pub(super) fn fold_binders(
    start: Option<ClickType>,
    end: Option<ClickType>,
    integer_accumulator: bool,
) -> (ClickType, ClickType) {
    if start == Some(ClickType::Integer) || end == Some(ClickType::Integer) {
        return (ClickType::Integer, ClickType::Integer);
    }
    // Validation admits int32 and uint64 bounds only.
    let uint64 = [start, end]
        .into_iter()
        .flatten()
        .any(|ty| matches!(ty.interface_type(), Some(InterfaceType::UInt64(_))));
    let item = if uint64 {
        InterfaceType::UInt64(LongRank::Long)
    } else {
        InterfaceType::Int32
    };
    let accumulator = if integer_accumulator || item != InterfaceType::Int32 {
        ClickType::Integer
    } else {
        ClickType::Program(InterfaceType::Int32)
    };
    (accumulator, ClickType::Program(item))
}

/// Independent operands in source order, followed by each operation that
/// combines them. A scoped result has its own annotation inside the scope.
pub(super) enum Part<'a> {
    Operand(&'a T),
    Binary(&'a T),
}

pub(super) fn calculation(
    expression: &T,
    context: Option<InterfaceType>,
) -> impl Iterator<Item = Part<'_>> {
    let word = matches!(
        context,
        Some(InterfaceType::Parameter(_) | InterfaceType::UInt128)
    );
    let bitwise = word || context.is_some_and(machine_context::is_narrow);
    let mut pending = vec![Part::Operand(expression)];
    std::iter::from_fn(move || {
        loop {
            let part = pending.pop()?;
            let Part::Operand(term) = part else {
                return Some(part);
            };
            instrumentation::record_deterministic_work(1);
            let (a, b) = match term {
                T::Add(a, b) | T::Subtract(a, b) | T::Multiply(a, b) => (a, b),
                T::Divide(a, b) | T::Remainder(a, b) | T::ShiftLeft(a, b) | T::ShiftRight(a, b)
                    if word =>
                {
                    (a, b)
                }
                T::BitwiseAnd(a, b) | T::BitwiseOr(a, b) | T::BitwiseXor(a, b) if bitwise => (a, b),
                T::BitwiseNot(a) if bitwise => {
                    pending.push(Part::Operand(a));
                    continue;
                }
                leaf => return Some(Part::Operand(leaf)),
            };
            pending.extend([Part::Binary(term), Part::Operand(b), Part::Operand(a)]);
        }
    })
}

/// Evidence from a result position, before a generic parameter or the
/// consumer of a standalone expression has supplied a calculation type.
/// A machine operand fixes its own type, never the type of a sum using it.
#[derive(Clone, Debug)]
pub(super) enum Evidence {
    Known(ClickType),
    /// An address or tagged address word has only a native operation.
    Native(Option<InterfaceType>),
    Literals,
    Choice(Option<InterfaceType>),
    Unknown,
}

impl Evidence {
    pub(super) fn independent(&self) -> Option<ClickType> {
        match self {
            Self::Known(ty) => Some(ty.clone()),
            Self::Native(ty) => ty.map(ClickType::Program),
            _ => None,
        }
    }

    fn program_type(&self) -> Option<InterfaceType> {
        match self {
            Self::Known(ClickType::Program(ty)) | Self::Choice(Some(ty)) => Some(*ty),
            Self::Literals => Some(InterfaceType::Int32),
            Self::Native(ty) => *ty,
            _ => None,
        }
    }

    /// Only integer operators need a choice. A pointer offset or distance
    /// is a native operation even if its index contains a calculation.
    pub(super) fn operation(
        self,
        expression: &T,
        other: Self,
        is_unsigned: impl Fn(&str) -> bool,
    ) -> Self {
        use Evidence::*;
        if matches!((&self, &other), (Literals, Literals)) {
            return Literals;
        }
        let a = self.program_type();
        let b = other.program_type();
        let native = validation::binary_result_type(expression, a, b);
        if matches!(self, Native(_)) || matches!(other, Native(_)) {
            return Native(native);
        }
        if [a, b].into_iter().flatten().any(|ty| {
            ty.is_thin_pointer() || matches!(ty, InterfaceType::Float32 | InterfaceType::Float64)
        }) {
            return native.map_or(Unknown, |ty| Known(ClickType::Program(ty)));
        }
        if matches!(self, Known(ClickType::Integer)) || matches!(other, Known(ClickType::Integer)) {
            return Known(ClickType::Integer);
        }
        // Preserve an arbitrary unsigned parameter for a useful annotation
        // in the diagnostic. It gives no independent evidence of a domain.
        for operand in [&self, &other] {
            match operand {
                Known(ClickType::Parameter(name)) if is_unsigned(name) => {
                    return Choice(Some(InterfaceType::Parameter(
                        crate::kernel::TypeParameterName::intern(name),
                    )));
                }
                Choice(Some(ty @ InterfaceType::Parameter(_))) => return Choice(Some(*ty)),
                _ => {}
            }
        }
        // The promoted format is useful in a migration diagnostic only.
        // Never feed it back into the substitution.
        Choice(native.or(a).or(b))
    }

    pub(super) fn branch(self, other: Self) -> Self {
        use Evidence::*;
        match (self, other) {
            (Known(ClickType::Integer), _) | (_, Known(ClickType::Integer)) => {
                Known(ClickType::Integer)
            }
            (c @ Choice(_), _) | (_, c @ Choice(_)) => c,
            (Literals, other) | (other, Literals) => other,
            (Known(a), Known(b)) if a == b => Known(a),
            (Native(a), Native(b)) if a == b => Native(a),
            _ => Unknown,
        }
    }

    pub(super) fn ambiguity(&self, expression: &T, position: &str) -> ClickError {
        let machine = self
            .program_type()
            .map(|ty| diagnostics::describe_let_type(&ClickType::Program(ty)))
            .unwrap_or_else(|| "machine type".to_owned());
        let written = diagnostics::describe_contract_expression(expression);
        let value = written
            .strip_prefix('(')
            .and_then(|s| s.strip_suffix(')'))
            .unwrap_or(&written);
        ClickError::new(format!(
            "ambiguous arithmetic in {position}: write `({value} : Integer)` for exact arithmetic or `({value} : {machine})` for machine arithmetic, converting operands explicitly when their types differ"
        ))
    }
}

/// A written type argument supplies the domain in the result positions
/// of its operand. Source-selected predicates get this same context once
/// their nominal receiver has been resolved.
pub(super) fn explicit_argument_context(ty: &ClickType, argument: &T) -> bool {
    (ty == &ClickType::Integer
        || matches!(ty, ClickType::Program(t) if integer_conversions::machine_integer_source_type(*t)))
        && (is_bare_numeral(argument)
            || parser::has_narrow_arithmetic_spine(argument)
            || matches!(
                argument,
                SyntaxTerm::If { .. }
                    | SyntaxTerm::AlgebraicMatch { .. }
                    | SyntaxTerm::Let { .. }
                    | SyntaxTerm::Old(_)
                    | SyntaxTerm::At { .. }
            ))
}

/// Only the result can receive an expected type. Stop at an inner context,
/// a cast, a call, or a native operator such as division or a shift.
pub(super) fn contextual(expression: &T) -> bool {
    match expression {
        T::Add(..) | T::Subtract(..) | T::Multiply(..) | T::Negate(_) | T::IntegerLiteral(_) => {
            true
        }
        T::Old(body)
        | T::At {
            expression: body, ..
        }
        | T::Let { body, .. } => contextual(body),
        T::If {
            then_branch,
            else_branch,
            ..
        } => contextual(then_branch) || contextual(else_branch),
        T::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| contextual(&arm.body)),
        _ => false,
    }
}

/// Types retained in syntax before or after declaration expansion.
/// The caller handles names, indexed operands and signatures in its scope.
pub(super) fn native_leaf_type(operand: &T) -> Option<InterfaceType> {
    match operand {
        SyntaxTerm::CUnary {
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: value_type,
                    ..
                })
                | CUnaryOp::TypedLoad(TypedLoadShape { value_type, .. }),
            ..
        } => Some(InterfaceType::from(*value_type)),
        SyntaxTerm::CUnary { .. } => None,
        SyntaxTerm::ProgramExpression(lowered) => {
            match lowered {
                ProgramExpression::Variable(name) if name.named().is_none() => {
                    name.program_type().map(InterfaceType::from)
                }
                ProgramExpression::Value(value) => Some(InterfaceType::from(value.program_type())),
                // A Rust slice's length is a `usize`.
                ProgramExpression::SliceLength(_) => Some(InterfaceType::UInt64(
                    crate::languages::c::syntax::LongRank::Long,
                )),
                ProgramExpression::TypedLoad { value_type, .. }
                | ProgramExpression::Cast {
                    target_type: value_type,
                    ..
                } => Some(InterfaceType::from(*value_type)),
                _ => None,
            }
        }
        SyntaxTerm::Field {
            lowered: ProgramExpression::TypedLoad { value_type, .. },
            ..
        }
        | SyntaxTerm::MemoryLoad { value_type, .. } => Some(InterfaceType::from(*value_type)),
        _ => None,
    }
}

pub(super) enum Context<'a> {
    /// An initializer without a declared type. Machine arithmetic needs a choice.
    Binding,
    /// A parameter may leave a numeral for another occurrence of the same T.
    Argument(&'a ClickType),
    /// Read an already elaborated value or an operand of a native operation.
    /// Standalone observations select their domain during declaration expansion.
    Value,
}

pub(super) fn is_bare_numeral(term: &SyntaxTerm) -> bool {
    matches!(term, SyntaxTerm::IntegerLiteral(_))
        || matches!(term, SyntaxTerm::Negate(inner) if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)))
}

/// Only a direct occurrence of T can defer a bare numeral. A suffix, cast
/// or explicit calculation supplies its own type.
pub(super) fn deferred_numeral<'a>(expected: &'a ClickType, term: &SyntaxTerm) -> Option<&'a str> {
    match expected {
        ClickType::Parameter(binder) if is_bare_numeral(term) => Some(binder),
        _ => None,
    }
}

/// A native operation such as division still needs the machine type
/// of an unsuffixed operand. Its width never chooses a generic instance.
pub(super) fn native_numeral_type(expression: &SyntaxTerm) -> Option<ClickType> {
    // A negative numeral has the default width of its magnitude after
    // the int32 minimum. Keep the same default as native lowering.
    if let SyntaxTerm::Negate(inner) = expression
        && let SyntaxTerm::IntegerLiteral(text) = inner.as_ref()
        && text.parse::<u64>().is_ok_and(|n| n > i32::MAX as u64 + 1)
    {
        return native_numeral_type(inner);
    }
    let ProgramExpression::Value(value) = contract_expression_as_program_expression(expression)?
    else {
        return None;
    };
    Some(generics::click_type_from_stored_value(value.retained()))
}

pub(super) fn is_literal_expression(expression: &SyntaxTerm) -> bool {
    literals_only(expression, false)
}

/// A state selection around a numeral is transparent when comparing
/// lowered operands or inferring a match result from its other arms.
pub(super) fn literal_across_states(expression: &SyntaxTerm) -> bool {
    literals_only(expression, true)
}

fn literals_only(expression: &SyntaxTerm, through_states: bool) -> bool {
    match expression {
        SyntaxTerm::IntegerLiteral(_) => true,
        SyntaxTerm::Negate(inner) => literals_only(inner, through_states),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } if through_states => literals_only(inner, through_states),
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => {
            literals_only(left, through_states) && literals_only(right, through_states)
        }
        _ => false,
    }
}

/// Decide what the position fixes before asking the caller for a type.
/// Argument validation still checks the whole operand, even inside casts.
/// For standalone arithmetic only the leaves need lexical resolution.
pub(super) fn infer<E>(
    expression: &SyntaxTerm,
    context: Context<'_>,
    resolve: &dyn Fn(&SyntaxTerm) -> Result<Option<ClickType>, E>,
) -> Result<Option<ClickType>, E> {
    use validation::arithmetic_result_type;
    crate::instrumentation::record_deterministic_work(1);
    if let Context::Argument(expected) = context {
        return if deferred_numeral(expected, expression).is_some() {
            Ok(None)
        } else if is_bare_numeral(expression) {
            Ok(native_numeral_type(expression))
        } else {
            resolve(expression)
        };
    }
    match expression {
        SyntaxTerm::MachineContext(ty, _) => return Ok(Some(machine_context::lexical_type(*ty))),
        SyntaxTerm::IntegerContext(_) => return Ok(Some(ClickType::Integer)),
        _ => {}
    }
    if matches!(context, Context::Binding) {
        // The initializer has no expected domain. Later uses cannot
        // specialize it, even when it is a single numeral.
        if literal_across_states(expression) {
            return Ok(Some(ClickType::Integer));
        }
        return resolve(expression);
    }
    let (left, right) = match expression {
        SyntaxTerm::IntegerLiteral(_) => return Ok(native_numeral_type(expression)),
        SyntaxTerm::Call { name, .. }
            if name == "to_integer" || integer_truncation::is_integer_truncation(name) =>
        {
            return Ok(Some(ClickType::Integer));
        }
        SyntaxTerm::Call { name, .. }
            if let Some(ty) = integer_conversions::integer_conversion_target(name) =>
        {
            return Ok(Some(ClickType::Program(ty)));
        }
        SyntaxTerm::Negate(inner) | SyntaxTerm::BitwiseNot(inner) => {
            // Keep the signed minimum together with its sign.
            if matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_))
                && let Some(ty) = native_numeral_type(expression)
            {
                return Ok(Some(ty));
            }
            return Ok(match infer(inner, Context::Value, resolve)? {
                Some(ClickType::Integer) => Some(ClickType::Integer),
                Some(ClickType::Program(ty)) => {
                    arithmetic_result_type(Some(ty), Some(ty)).map(ClickType::Program)
                }
                _ => None,
            });
        }
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right)
        | SyntaxTerm::Divide(left, right)
        | SyntaxTerm::Remainder(left, right)
        | SyntaxTerm::BitwiseAnd(left, right)
        | SyntaxTerm::BitwiseOr(left, right)
        | SyntaxTerm::BitwiseXor(left, right)
        | SyntaxTerm::ShiftLeft(left, right)
        | SyntaxTerm::ShiftRight(left, right)
        | SyntaxTerm::RustShiftLeft(left, right)
        | SyntaxTerm::RustShiftRight(left, right)
        | SyntaxTerm::If {
            then_branch: left,
            else_branch: right,
            ..
        } => (left, right),
        _ => return resolve(expression),
    };
    let a = infer(left, Context::Value, resolve)?;
    let b = infer(right, Context::Value, resolve)?;
    Ok(match (a, b) {
        (a, b) if matches!(expression, SyntaxTerm::If { .. }) && a == b => a,
        (Some(ClickType::Integer), Some(ClickType::Integer)) => Some(ClickType::Integer),
        (Some(ClickType::Integer), _) if is_literal_expression(right) => Some(ClickType::Integer),
        (_, Some(ClickType::Integer)) if is_literal_expression(left) => Some(ClickType::Integer),
        (Some(ClickType::Program(a)), Some(ClickType::Program(b))) => {
            validation::binary_result_type(expression, Some(a), Some(b)).map(ClickType::Program)
        }
        _ => None,
    })
}
