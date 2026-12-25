//! The local type of a machine calculation, shared by written and raised terms.
//!
//! Preparation gives unsuffixed constants the requested format and carries
//! it into result positions across scopes, stopping at pointer differences.
//! Checking resolves the independent operands in their own lexical scope.
//! Neither step evaluates an operand or looks at proof facts.

use super::*;
use crate::kernel::{MachineIntegerConstant, MachineIntegerType};
use SyntaxTerm as T;
use integer_inference::{Part, calculation};

#[derive(Debug)]
pub(super) enum Error {
    Literal(String),
    Unsupported,
}

impl Error {
    pub(super) fn diagnostic(self, target: &str) -> (String, ClickErrorKind) {
        match self {
            Self::Literal(text) => (
                format!("`{text}` is not a value of {target}"),
                ClickErrorKind::Type,
            ),
            Self::Unsupported => (
                format!("arithmetic at `{target}` is not supported"),
                ClickErrorKind::Unsupported,
            ),
        }
    }
}

/// An explicit annotation ends at calls, conversions and inner annotations.
/// At a new scope the annotation belongs to its result. The guard, match
/// scrutinee or binding initializer has its own type.
pub(super) fn annotate(ty: InterfaceType, expression: T) -> Result<T, Error> {
    annotate_in_scope(ty, expression, &|_| false)
}

pub(super) fn annotate_in_scope(
    ty: InterfaceType,
    expression: T,
    is_pointer: &dyn Fn(&T) -> bool,
) -> Result<T, Error> {
    let format = match ty {
        InterfaceType::Parameter(_) => None,
        _ => Some(
            MachineIntegerType::from_program_type(ty.to_kernel_type())
                .expect("machine context requires a machine integer type"),
        ),
    };
    Calculation {
        ty,
        format,
        is_pointer,
        locals: PersistentBinderMap::default(),
    }
    .annotate(expression)
}

/// A bound supplies a domain, never a concrete format. Keep that domain
/// through declaration expansion. Substitution selects the ordinary
/// concrete producer, or leaves a rigid parameter for the proof.
pub(super) fn annotate_parameter(name: &str, expression: T) -> Result<T, ClickError> {
    annotate(
        InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(name)),
        expression,
    )
    .map_err(|error| {
        let (message, kind) = error.diagnostic(name);
        ClickError::new(message).with_kind(kind)
    })
}

/// A literal at an arbitrary signed word must fit every format. Its
/// representation is the ordinary range operation, including when a
/// generic body is later specialized at a wider word.
pub(super) fn signed_parameter(name: &str, value: &mut T) -> Result<(), ClickError> {
    instrumentation::record_deterministic_work(1);
    if integer_inference::is_bare_numeral(value) {
        let text = match value {
            T::IntegerLiteral(n) => n.clone(),
            T::Negate(inner) => {
                let T::IntegerLiteral(n) = &**inner else {
                    unreachable!()
                };
                format!("-{n}")
            }
            _ => unreachable!(),
        };
        if MachineIntegerConstant::parse_decimal(MachineIntegerType::Int8, &text).is_none() {
            return Err(ClickError::new(format!("`{text}` is not a value of {name} at every signed width (expected -128 through 127)")).with_kind(ClickErrorKind::Type));
        }
        let literal = std::mem::replace(value, T::ResourceWildcard);
        *value = T::Call {
            name: "IntRange::clamp".into(),
            arguments: CallArguments::typed(
                Box::new([ClickType::Parameter(name.into())]),
                vec![T::IntegerContext(Box::new(literal))],
            ),
        };
        return Ok(());
    }
    // Only result positions receive a type from an outer annotation.
    // Signed machine arithmetic still has no common overflow policy.
    match value {
        T::Old(body)
        | T::At {
            expression: body, ..
        }
        | T::Let { body, .. } => signed_parameter(name, body)?,
        T::If {
            then_branch,
            else_branch,
            ..
        } => {
            signed_parameter(name, then_branch)?;
            signed_parameter(name, else_branch)?;
        }
        T::AlgebraicMatch { arms, .. } => {
            for arm in arms {
                signed_parameter(name, &mut arm.body)?;
            }
        }
        T::Add(..)
        | T::Subtract(..)
        | T::Multiply(..)
        | T::Negate(_)
        | T::Divide(..)
        | T::Remainder(..)
        | T::ShiftLeft(..)
        | T::ShiftRight(..)
        | T::BitwiseAnd(..)
        | T::BitwiseOr(..)
        | T::BitwiseXor(..)
        | T::BitwiseNot(..) => {
            return Err(ClickError::new(format!(
                "signed arithmetic at `{name}: intn` needs a named operation or an `Integer` result"
            ))
            .with_kind(ClickErrorKind::Unsupported));
        }
        _ => {}
    }
    Ok(())
}

pub(super) fn lexical_type(ty: InterfaceType) -> ClickType {
    match ty {
        InterfaceType::Parameter(p) => ClickType::Parameter(p.name().to_owned()),
        other => ClickType::Program(other),
    }
}

pub(super) fn rigid_type(ty: InterfaceType) -> ClickType {
    match ty {
        InterfaceType::Parameter(p) => ClickType::Algebraic(AlgebraicTypeApplication {
            rigid: true,
            name: p.name().to_owned(),
            arguments: Vec::new(),
        }),
        other => ClickType::Program(other),
    }
}

#[derive(Clone)]
struct Calculation<'a> {
    locals: PersistentBinderMap<bool>,
    is_pointer: &'a dyn Fn(&T) -> bool,
    ty: InterfaceType,
    format: Option<MachineIntegerType>,
}

impl Calculation<'_> {
    fn annotate(&self, expression: T) -> Result<T, Error> {
        Ok(T::MachineContext(
            self.ty,
            Box::new(self.prepare(expression)?),
        ))
    }

    fn literal(&self, text: &str) -> Result<T, Error> {
        let Some(format) = self.format else {
            // Every member contains 0..=255. Keep a lexical literal until
            // the substitution can give it a representation.
            if MachineIntegerConstant::parse_decimal(MachineIntegerType::UInt8, text).is_none() {
                return Err(Error::Literal(text.to_owned()));
            }
            return Ok(T::IntegerLiteral(text.to_owned()));
        };
        let constant = MachineIntegerConstant::parse_decimal(format, text)
            .ok_or_else(|| Error::Literal(text.to_owned()))?;
        Ok(T::ProgramExpression(
            crate::kernel::program_expression::checked_integer_literal(constant),
        ))
    }

    fn prepare(&self, expression: T) -> Result<T, Error> {
        // A pointer difference is int64. Its offsets keep their own
        // promotions, including the widths of literals in e + (i + 1).
        let mut pointer_steps = Vec::new();
        if self.format == Some(MachineIntegerType::Int64)
            && matches!(expression, T::Add(..) | T::Subtract(..))
        {
            self.pointer_steps(&expression, &mut pointer_steps);
        }
        self.prepare_sum(expression, &mut pointer_steps)
    }

    // The unsigned quotient and remainder of two nonnegative W-bit
    // values fit in W bits for a nonzero divisor. Use the existing unsigned
    // operation at 32 bits and retain its opaque value at zero. Conversion
    // back has no range requirement. Each operand keeps its inner context.
    fn narrow_quotient(&self, a: Box<T>, b: Box<T>, remainder: bool) -> T {
        let convert = |ty, operand| T::CUnary {
            op: CUnaryOp::Cast(CastShape::new(
                ty,
                crate::kernel::IntegerCastMode::CConversion,
            )),
            operand,
        };
        let widen = |x| Box::new(convert(ProgramType::UInt32, x));
        let result = if remainder {
            T::Remainder(widen(a), widen(b))
        } else {
            T::Divide(widen(a), widen(b))
        };
        convert(self.ty.to_kernel_type(), Box::new(result))
    }

    fn pointer_operand(&self, term: &T) -> bool {
        if let T::Binding(name)
        | T::ProgramExpression(ProgramExpression::Variable(crate::kernel::BindingName::Named(
            name,
        ))) = term
            && let Some(pointer) = self.locals.get(name)
        {
            return *pointer;
        }
        (self.is_pointer)(term)
    }

    // Record additive operators in reverse visit order. A distance absorbs
    // its children, so preparation can leave the entire offset alone.
    fn pointer_steps(&self, term: &T, steps: &mut Vec<bool>) -> bool {
        instrumentation::record_deterministic_work(1);
        let (T::Add(a, b) | T::Subtract(a, b)) = term else {
            return self.pointer_operand(term);
        };
        let start = steps.len();
        let right = self.pointer_steps(b, steps);
        let left = self.pointer_steps(a, steps);
        let distance = left && right && matches!(term, T::Subtract(..));
        if distance {
            steps.truncate(start);
        }
        steps.push(distance);
        if matches!(term, T::Add(..)) {
            left || right
        } else {
            left && !right
        }
    }

    // A sequence of bindings has a single result. Keep its initializers
    // outside the calculation and annotate only the final body. Wrapping
    // each intermediate let prevents later passes from walking the chain.
    fn prepare_let_chain(&self, mut expression: T) -> Result<T, Error> {
        let mut nested = self.clone();
        let mut bindings = Vec::new();
        while let T::Let {
            name,
            click_type,
            value,
            body,
        } = expression
        {
            instrumentation::record_deterministic_work(1);
            if self.format == Some(MachineIntegerType::Int64) {
                let pointer = match &click_type {
                    Some(ClickType::Program(ty)) => ty.is_thin_pointer(),
                    Some(_) => false,
                    None => nested.pointer_operand(&value),
                };
                nested.locals.insert(&name, pointer);
            }
            bindings.push((name, click_type, value));
            expression = *body;
        }
        let mut result = nested.annotate(expression)?;
        for (name, click_type, value) in bindings.into_iter().rev() {
            result = T::Let {
                name,
                click_type,
                value,
                body: Box::new(result),
            };
        }
        Ok(result)
    }

    fn prepare_sum(&self, expression: T, steps: &mut Vec<bool>) -> Result<T, Error> {
        instrumentation::record_deterministic_work(1);
        if matches!(expression, T::Add(..) | T::Subtract(..)) && steps.pop() == Some(true) {
            return Ok(expression);
        }
        if let T::IntegerLiteral(text) = &expression {
            return self.literal(text);
        }
        // Include the sign when checking the minimum of a signed format.
        if let T::Negate(inner) = &expression
            && let T::IntegerLiteral(text) = inner.as_ref()
        {
            return self.literal(&format!("-{text}"));
        }
        if self.format == Some(MachineIntegerType::Int128)
            && matches!(
                expression,
                T::Add(..) | T::Subtract(..) | T::Multiply(..) | T::Negate(_)
            )
        {
            return Err(Error::Unsupported);
        }
        let child = |term: Box<T>| self.prepare(*term).map(Box::new);
        let result = |term: Box<T>| self.annotate(*term).map(Box::new);
        let narrow = is_narrow(self.ty);
        // Reuse the same boundary. A different annotation needs the
        // outer check too, before a narrow quotient widens its operands.
        let operand = |term: Box<T>| {
            if matches!(term.as_ref(), T::MachineContext(ty, _) if *ty == self.ty) {
                Ok(term)
            } else {
                result(term)
            }
        };
        let narrow_unsigned = matches!(self.ty, InterfaceType::UInt8 | InterfaceType::UInt16);
        let native_unsigned = matches!(self.ty, InterfaceType::UInt32 | InterfaceType::UInt64(_));
        let word = matches!(
            self.ty,
            InterfaceType::Parameter(_) | InterfaceType::UInt128
        );
        Ok(match expression {
            T::Add(a, b) => T::Add(
                Box::new(self.prepare_sum(*a, steps)?),
                Box::new(self.prepare_sum(*b, steps)?),
            ),
            T::Subtract(a, b) => T::Subtract(
                Box::new(self.prepare_sum(*a, steps)?),
                Box::new(self.prepare_sum(*b, steps)?),
            ),
            T::Multiply(a, b) => T::Multiply(child(a)?, child(b)?),
            T::Negate(a) => T::Subtract(Box::new(self.literal("0")?), child(a)?),
            // A word boundary fixes each operand of these operations.
            // Retain it at substitution, including on otherwise bare literals.
            T::BitwiseAnd(a, b) if word => T::BitwiseAnd(operand(a)?, operand(b)?),
            T::BitwiseOr(a, b) if word => T::BitwiseOr(operand(a)?, operand(b)?),
            T::BitwiseXor(a, b) if word => T::BitwiseXor(operand(a)?, operand(b)?),
            T::BitwiseNot(a) if word => T::BitwiseNot(operand(a)?),
            T::Divide(a, b) if word => T::Divide(operand(a)?, operand(b)?),
            T::Remainder(a, b) if word => T::Remainder(operand(a)?, operand(b)?),
            T::ShiftLeft(a, b) if word => T::ShiftLeft(operand(a)?, operand(b)?),
            T::ShiftRight(a, b) if word => T::ShiftRight(operand(a)?, operand(b)?),
            // Give unsuffixed operands their written unsigned context even
            // in `(1 << 63 : uint64)`. Native shifts have an independently
            // typed count, e.g. a uint32 value shifted by a uint64 count.
            T::BitwiseAnd(a, b) if narrow || native_unsigned => T::BitwiseAnd(child(a)?, child(b)?),
            T::BitwiseOr(a, b) if narrow || native_unsigned => T::BitwiseOr(child(a)?, child(b)?),
            T::BitwiseXor(a, b) if narrow || native_unsigned => T::BitwiseXor(child(a)?, child(b)?),
            T::BitwiseNot(a) if narrow || native_unsigned => T::BitwiseNot(child(a)?),
            T::Divide(a, b) if native_unsigned => T::Divide(child(a)?, child(b)?),
            T::Remainder(a, b) if native_unsigned => T::Remainder(child(a)?, child(b)?),
            T::ShiftLeft(a, b) if native_unsigned => T::ShiftLeft(child(a)?, b),
            T::ShiftRight(a, b) if native_unsigned => T::ShiftRight(child(a)?, b),
            // Reuse the count-checked shift at the original operand width.
            T::ShiftLeft(a, b) if narrow_unsigned => T::RustShiftLeft(operand(a)?, b),
            T::ShiftRight(a, b) if narrow_unsigned => T::RustShiftRight(operand(a)?, b),
            T::Divide(a, b) if narrow_unsigned => {
                self.narrow_quotient(operand(a)?, operand(b)?, false)
            }
            T::Remainder(a, b) if narrow_unsigned => {
                self.narrow_quotient(operand(a)?, operand(b)?, true)
            }
            T::Old(inner) => T::Old(result(inner)?),
            T::At {
                selector,
                expression,
            } => T::At {
                selector,
                expression: result(expression)?,
            },
            T::If {
                condition,
                then_branch,
                else_branch,
            } => T::If {
                condition,
                then_branch: result(then_branch)?,
                else_branch: result(else_branch)?,
            },
            T::AlgebraicMatch { scrutinee, arms } => T::AlgebraicMatch {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        let mut nested = self.clone();
                        if self.format == Some(MachineIntegerType::Int64) {
                            // A field with an unresolved type still hides an outer pointer.
                            for name in &arm.bindings {
                                nested.locals.insert(name, false);
                            }
                        }
                        Ok(AlgebraicMatchArm {
                            body: nested.annotate(arm.body)?,
                            ..arm
                        })
                    })
                    .collect::<Result<_, Error>>()?,
            },
            T::Let { .. } => self.prepare_let_chain(expression)?,
            leaf => leaf,
        })
    }
}

pub(super) fn is_narrow(ty: InterfaceType) -> bool {
    matches!(
        ty,
        InterfaceType::Int8 | InterfaceType::UInt8 | InterfaceType::Int16 | InterfaceType::UInt16
    )
}

pub(super) fn operands(ty: InterfaceType, expression: &T) -> impl Iterator<Item = &T> {
    calculation(expression, Some(ty)).filter_map(|part| match part {
        Part::Operand(leaf) => Some(leaf),
        Part::Binary(..) => None,
    })
}

pub(super) fn check(
    expected: InterfaceType,
    expression: &T,
    mut infer: impl FnMut(&T) -> Result<Option<ClickType>, String>,
) -> Result<(), String> {
    if let InterfaceType::Parameter(p) = expected {
        for leaf in operands(expected, expression) {
            if matches!(leaf, T::IntegerLiteral(_)) {
                // The literal was checked at preparation.
                continue;
            }
            if let Some(actual) = infer(leaf)?
                && actual != lexical_type(expected)
                && actual != rigid_type(expected)
                && actual != ClickType::Program(expected)
            {
                let name = p.name();
                return Err(format!(
                    "`{name}` arithmetic needs `{name}` operands, but `{}` has type `{}`",
                    diagnostics::describe_contract_expression(leaf),
                    validation::describe_click_type(&actual)
                ));
            }
        }
        return Ok(());
    }
    // A mismatch inside an offset belongs to ordinary pointer arithmetic.
    // Keep its location until the enclosing operator is known, without
    // looking up an operand a second time or formatting unused diagnostics.
    struct Operand<'a> {
        ty: Option<InterfaceType>,
        mismatch: Option<(&'a T, ClickType)>,
    }
    let operand = |term, actual: Option<ClickType>| {
        let ty = match &actual {
            Some(ClickType::Program(ty)) => Some(*ty),
            _ => None,
        };
        // Declaration validation can lack a program point's locals.
        // The elaborator requires a known type at that point.
        let mismatch = actual
            .filter(|_| ty.is_none_or(|ty| ty.to_kernel_type() != expected.to_kernel_type()))
            .map(|ty| (term, ty));
        Operand { ty, mismatch }
    };
    let mut types = Vec::new();
    for part in calculation(expression, Some(expected)) {
        match part {
            Part::Operand(leaf) => types.push(operand(leaf, infer(leaf)?)),
            Part::Binary(term) => {
                let b = types.pop().expect("right operand precedes its operator");
                let a = types.pop().expect("left operand precedes its operator");
                let ty = validation::binary_result_type(term, a.ty, b.ty);
                if (a.ty.is_some_and(|ty| ty.is_thin_pointer())
                    || b.ty.is_some_and(|ty| ty.is_thin_pointer()))
                    && let Some(result) = ty
                {
                    types.push(operand(term, Some(ClickType::Program(result))));
                } else {
                    types.push(Operand {
                        ty,
                        mismatch: a.mismatch.or(b.mismatch),
                    });
                }
            }
        }
    }
    let Some((leaf, actual)) = types.pop().expect("a calculation has one result").mismatch else {
        return Ok(());
    };
    let target = describe_interface_type(expected);
    let value = diagnostics::describe_contract_expression(leaf);
    let conversion = match actual {
        ClickType::Integer => format!("to_{target}({value})"),
        ClickType::Program(ty) if integer_conversions::machine_integer_source_type(ty) => {
            format!("({value} as {target})")
        }
        _ => {
            return Err(format!(
                "a machine type context requires an integer operand, but `{value}` has type `{}`",
                validation::describe_click_type(&actual)
            ));
        }
    };
    Err(format!(
        "`{target}` arithmetic needs `{target}` operands, but `{value}` has type `{}`. Write `{conversion}` to convert it or use `(expression : Integer)` for exact arithmetic",
        validation::describe_click_type(&actual),
    ))
}
