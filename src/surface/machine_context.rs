//! The local type of a machine calculation, shared by written and raised terms.
//!
//! Preparing a term needs only the requested format. It gives unsuffixed
//! constants that format and carries it into result positions across scopes.
//! Checking resolves the independent operands in their own lexical scope.
//! Neither step evaluates an operand or looks at proof facts.

use super::*;
use crate::kernel::{MachineIntegerConstant, MachineIntegerType};
use SyntaxTerm as T;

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
    let format = MachineIntegerType::from_program_type(ty.to_kernel_type())
        .expect("machine context requires a machine integer type");
    Calculation { ty, format }.annotate(expression)
}

#[derive(Clone, Copy)]
struct Calculation {
    ty: InterfaceType,
    format: MachineIntegerType,
}

impl Calculation {
    fn annotate(self, expression: T) -> Result<T, Error> {
        Ok(T::MachineContext(
            self.ty,
            Box::new(self.prepare(expression)?),
        ))
    }

    fn literal(self, text: &str) -> Result<T, Error> {
        let constant = MachineIntegerConstant::parse_decimal(self.format, text)
            .ok_or_else(|| Error::Literal(text.to_owned()))?;
        Ok(T::ProgramExpression(
            crate::kernel::program_expression::checked_integer_literal(constant),
        ))
    }

    fn prepare(self, expression: T) -> Result<T, Error> {
        instrumentation::record_deterministic_work(1);
        if let T::IntegerLiteral(text) = &expression {
            return self.literal(text);
        }
        // Include the sign when checking the minimum of a signed format.
        if let T::Negate(inner) = &expression
            && let T::IntegerLiteral(text) = inner.as_ref()
        {
            return self.literal(&format!("-{text}"));
        }
        if self.format.bits() == 128
            && matches!(
                expression,
                T::Add(..) | T::Subtract(..) | T::Multiply(..) | T::Negate(_)
            )
        {
            return Err(Error::Unsupported);
        }
        let child = |term: Box<T>| self.prepare(*term).map(Box::new);
        let result = |term: Box<T>| self.annotate(*term).map(Box::new);
        let narrow = self.format.bits() < 32;
        Ok(match expression {
            T::Add(a, b) => T::Add(child(a)?, child(b)?),
            T::Subtract(a, b) => T::Subtract(child(a)?, child(b)?),
            T::Multiply(a, b) => T::Multiply(child(a)?, child(b)?),
            T::Negate(a) => T::Subtract(Box::new(self.literal("0")?), child(a)?),
            T::BitwiseAnd(a, b) if narrow => T::BitwiseAnd(child(a)?, child(b)?),
            T::BitwiseOr(a, b) if narrow => T::BitwiseOr(child(a)?, child(b)?),
            T::BitwiseXor(a, b) if narrow => T::BitwiseXor(child(a)?, child(b)?),
            T::BitwiseNot(a) if narrow => T::BitwiseNot(child(a)?),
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
                        Ok(AlgebraicMatchArm {
                            body: self.annotate(arm.body)?,
                            ..arm
                        })
                    })
                    .collect::<Result<_, Error>>()?,
            },
            T::Let {
                name,
                click_type,
                value,
                body,
            } => T::Let {
                name,
                click_type,
                value,
                body: result(body)?,
            },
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

/// Operands that supply their own type, left to right. A result under a
/// binder is checked when the scoped type checker enters that binder.
pub(super) fn operands(ty: InterfaceType, expression: &T) -> impl Iterator<Item = &T> {
    let narrow = is_narrow(ty);
    let mut pending = vec![expression];
    std::iter::from_fn(move || {
        loop {
            let term = pending.pop()?;
            instrumentation::record_deterministic_work(1);
            match term {
                T::Add(a, b) | T::Subtract(a, b) | T::Multiply(a, b) => {
                    pending.extend([b.as_ref(), a.as_ref()])
                }
                T::BitwiseAnd(a, b) | T::BitwiseOr(a, b) | T::BitwiseXor(a, b) if narrow => {
                    pending.extend([b.as_ref(), a.as_ref()])
                }
                T::BitwiseNot(a) if narrow => pending.push(a),
                leaf => return Some(leaf),
            }
        }
    })
}

pub(super) fn check(
    expected: InterfaceType,
    expression: &T,
    mut infer: impl FnMut(&T) -> Result<Option<ClickType>, String>,
) -> Result<(), String> {
    for leaf in operands(expected, expression) {
        let Some(actual) = infer(leaf)? else {
            // Declaration validation can lack a program point's locals.
            // The elaborator requires a known type at that point.
            continue;
        };
        if !matches!(actual, ClickType::Program(ty) if ty.to_kernel_type() == expected.to_kernel_type())
        {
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
            return Err(format!(
                "`{target}` arithmetic needs `{target}` operands, but `{value}` has type `{}`. Write `{conversion}` to convert it or use `(expression : Integer)` for exact arithmetic",
                validation::describe_click_type(&actual),
            ));
        }
    }
    Ok(())
}
