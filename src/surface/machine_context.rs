//! The local type of a machine calculation, shared by written and raised terms.
//!
//! Preparation gives unsuffixed constants the requested format and carries
//! it into result positions across scopes, stopping at pointer differences.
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
    annotate_in_scope(ty, expression, &|_| false)
}

pub(super) fn annotate_in_scope(
    ty: InterfaceType,
    expression: T,
    is_pointer: &dyn Fn(&T) -> bool,
) -> Result<T, Error> {
    let format = MachineIntegerType::from_program_type(ty.to_kernel_type())
        .expect("machine context requires a machine integer type");
    Calculation {
        ty,
        format,
        is_pointer,
        locals: PersistentBinderMap::default(),
    }
    .annotate(expression)
}

#[derive(Clone)]
struct Calculation<'a> {
    locals: PersistentBinderMap<bool>,
    is_pointer: &'a dyn Fn(&T) -> bool,
    ty: InterfaceType,
    format: MachineIntegerType,
}

impl Calculation<'_> {
    fn annotate(&self, expression: T) -> Result<T, Error> {
        Ok(T::MachineContext(
            self.ty,
            Box::new(self.prepare(expression)?),
        ))
    }

    fn literal(&self, text: &str) -> Result<T, Error> {
        let constant = MachineIntegerConstant::parse_decimal(self.format, text)
            .ok_or_else(|| Error::Literal(text.to_owned()))?;
        Ok(T::ProgramExpression(
            crate::kernel::program_expression::checked_integer_literal(constant),
        ))
    }

    fn prepare(&self, expression: T) -> Result<T, Error> {
        // A pointer difference is int64. Its offsets keep their own
        // promotions, including the widths of literals in e + (i + 1).
        let mut pointer_steps = Vec::new();
        if self.format == MachineIntegerType::Int64
            && matches!(expression, T::Add(..) | T::Subtract(..))
        {
            self.pointer_steps(&expression, &mut pointer_steps);
        }
        self.prepare_sum(expression, &mut pointer_steps)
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
                        let mut nested = self.clone();
                        if self.format == MachineIntegerType::Int64 {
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
            T::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let mut nested = self.clone();
                if self.format == MachineIntegerType::Int64 {
                    let pointer = match &click_type {
                        Some(ClickType::Program(ty)) => ty.is_thin_pointer(),
                        Some(_) => false,
                        None => self.pointer_operand(&value),
                    };
                    nested.locals.insert(&name, pointer);
                }
                T::Let {
                    name,
                    click_type,
                    value,
                    body: Box::new(nested.annotate(*body)?),
                }
            }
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

/// Independent operands in source order, followed by each operation that
/// combines them. A scoped result has its own annotation inside the scope.
enum Part<'a> {
    Operand(&'a T),
    Binary(&'a T),
}

fn calculation(ty: InterfaceType, expression: &T) -> impl Iterator<Item = Part<'_>> {
    let narrow = is_narrow(ty);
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
                T::BitwiseAnd(a, b) | T::BitwiseOr(a, b) | T::BitwiseXor(a, b) if narrow => (a, b),
                T::BitwiseNot(a) if narrow => {
                    pending.push(Part::Operand(a));
                    continue;
                }
                leaf => return Some(Part::Operand(leaf)),
            };
            pending.extend([Part::Binary(term), Part::Operand(b), Part::Operand(a)]);
        }
    })
}

pub(super) fn operands(ty: InterfaceType, expression: &T) -> impl Iterator<Item = &T> {
    calculation(ty, expression).filter_map(|part| match part {
        Part::Operand(leaf) => Some(leaf),
        Part::Binary(..) => None,
    })
}

pub(super) fn check(
    expected: InterfaceType,
    expression: &T,
    mut infer: impl FnMut(&T) -> Result<Option<ClickType>, String>,
) -> Result<(), String> {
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
    for part in calculation(expected, expression) {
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
