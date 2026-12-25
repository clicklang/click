//! Primitive format queries and conversions. Resolve only declarations
//! of the trusted Click prelude. Other functions use their ordinary bodies.
use super::*;
use crate::kernel::{MachineIntegerType, TypeParameterName};
use UnsignedOp as Op;

impl Elaborator<'_> {
    /// The prelude's native instances bind the observation directly to
    /// `to_integer`. A user instance retains its ordinary operation.
    pub(super) fn range_observation(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        let SyntaxTerm::Call { name, arguments } = term else {
            return None;
        };
        if name != "IntRange::value" || arguments.len() != 1 {
            return None;
        }
        let definition = self.definitions.functions.get(name)?;
        let substitution = match self.function_substitution(definition, arguments, typing) {
            Ok(substitution) => substitution,
            Err(message) => return Some(SurfaceTerm::Refused { message }),
        };
        let ty = substitution.values().next()?;
        if let Some(parameter) = generics::forwarded_parameter(ty) {
            if !self
                .definitions
                .type_bounds
                .get(parameter)
                .is_some_and(|bounds| bounds.contains("uintn"))
            {
                return None;
            }
        } else if !matches!(ty,ClickType::Program(p) if integer_conversions::machine_integer_source_type(*p))
        {
            return None;
        }
        Some(self.integer_surface_term(
            SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: arguments.values.clone().into(),
            },
            typing,
        ))
    }

    pub(super) fn word_primitive(
        &self,
        term: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Option<SurfaceTerm> {
        if let Some(value) = self.range_observation(term, typing) {
            return Some(value);
        }
        let SyntaxTerm::Call { name, arguments } = term else {
            return None;
        };
        let definition = self.definitions.functions.get(name)?;
        if definition.body().is_some() {
            return None;
        }
        if definition.name() == "intn::bits" {
            if let Err(message) =
                self.instantiate_click_function_for_call(definition, arguments, typing)
            {
                return Some(SurfaceTerm::Refused { message });
            }
            // A rigid signed width remains an opaque function of its
            // binder. Clients can specialize the width and endpoint laws.
            let [ClickType::Program(ty)] = arguments.types.as_ref() else {
                return None;
            };
            let destination = MachineIntegerType::from_program_type(ty.to_kernel_type())?;
            return Some(SurfaceTerm::IntegerLiteral {
                text: destination.bits().to_string(),
                ty: LeafType::Integer,
            });
        }
        let op = integer_conversions::unsigned_primitive(definition.name())?;
        if let Err(message) =
            self.instantiate_click_function_for_call(definition, arguments, typing)
        {
            return Some(SurfaceTerm::Refused { message });
        }
        // The type argument is phantom, even for conversions. In particular
        // a surrounding expected type cannot select the modulus.
        let [ty] = arguments.types.as_ref() else {
            return None;
        };
        let operands = || {
            arguments
                .iter()
                .map(|arg| self.integer_surface_term(arg.clone(), typing))
                .collect()
        };
        let symbolic = |parameter| SurfaceTerm::Unsigned {
            parameter,
            op,
            operands: operands(),
        };
        match ty {
            ClickType::Parameter(name)
            | ClickType::Algebraic(AlgebraicTypeApplication {
                name, rigid: true, ..
            }) => Some(symbolic(TypeParameterName::intern(name))),
            ClickType::Program(InterfaceType::Parameter(p)) if p.has_abstract_size() => {
                Some(symbolic(*p))
            }
            ClickType::Program(ty) => {
                let destination = MachineIntegerType::from_program_type(ty.to_kernel_type())?;
                if destination.is_signed() {
                    return None;
                }
                let maximum = crate::kernel::machine_integer::range::range(destination).1;
                let modulus = &maximum + num_bigint::BigInt::from(1);
                let literal = |text| SurfaceTerm::IntegerLiteral {
                    text,
                    ty: LeafType::Integer,
                };
                Some(match op {
                    Op::Bits => literal(destination.bits().to_string()),
                    Op::Modulus => literal(modulus.to_string()),
                    Op::Max => literal(maximum.to_string()),
                    Op::Exact | Op::Wrap => {
                        let [argument] = arguments.values.as_slice() else {
                            return None;
                        };
                        let value = self.integer_surface_term(argument.clone(), typing);
                        // Click's remainder truncates toward zero. The second
                        // remainder makes negative inputs canonical too.
                        let reduce = |x| SurfaceTerm::Truncating {
                            remainder: true,
                            left: Box::new(x),
                            right: Box::new(literal(modulus.to_string())),
                        };
                        let value = if op == Op::Wrap {
                            reduce(SurfaceTerm::Binary {
                                op: ArithmeticOperator::Add,
                                kind: ArithmeticKind::Integer,
                                left: Box::new(reduce(value)),
                                right: Box::new(literal(modulus.to_string())),
                            })
                        } else {
                            value
                        };
                        SurfaceTerm::ToMachine {
                            operand: Box::new(value),
                            destination,
                        }
                    }
                    _ => return None,
                })
            }
            _ => None,
        }
    }
}
