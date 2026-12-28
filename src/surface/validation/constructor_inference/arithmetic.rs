//! Finish context-dependent arguments while lexical scopes and resolved
//! signatures are available. Keep the result as ordinary typed syntax so
//! validation, proof applications, observations and replay see one choice.

use super::*;
use crate::surface::integer_inference::{Evidence, contextual};
use SyntaxTerm as T;

/// What to do at a result position if the selected type is Integer.
/// Store these in source order so checking never resolves a leaf twice.
/// A native operation such as a pointer difference is a single value.
enum Exact {
    Keep,
    Observe,
    Descend,
}

impl Exact {
    // An Integer context observes a machine number. Leave pointers and
    // floating-point values intact for the context's own type error.
    fn operand(ty: Option<&ClickType>) -> Self {
        match ty {
            Some(ClickType::Integer) => Self::Keep,
            Some(ClickType::Program(ty))
                if ty.is_pointer()
                    || matches!(ty, InterfaceType::Float32 | InterfaceType::Float64) =>
            {
                Self::Keep
            }
            _ => Self::Observe,
        }
    }
}

fn observe(value: &mut T, steps: &mut impl Iterator<Item = Exact>) {
    crate::instrumentation::record_deterministic_work(1);
    match steps.next().expect("one step per result position") {
        Exact::Keep => {}
        Exact::Observe => {
            let leaf = std::mem::replace(value, T::ResourceWildcard);
            *value = T::Call {
                name: "to_integer".into(),
                arguments: vec![leaf].into(),
            };
        }
        Exact::Descend => match value {
            T::Add(a, b)
            | T::Subtract(a, b)
            | T::Multiply(a, b)
            | T::If {
                then_branch: a,
                else_branch: b,
                ..
            } => {
                observe(a, steps);
                observe(b, steps);
            }
            T::Negate(body)
            | T::Old(body)
            | T::At {
                expression: body, ..
            }
            | T::Let { body, .. } => observe(body, steps),
            T::AlgebraicMatch { arms, .. } => {
                for arm in arms {
                    observe(&mut arm.body, steps);
                }
            }
            _ => unreachable!("only result positions have children"),
        },
    }
}

/// An untyped use cannot get a domain from a later expression.
pub(in crate::surface::validation) enum Site<'a> {
    Let(&'a SurfaceBinder),
    TypeOf,
    Pack,
}

impl ConstructorTypes {
    // A theorem let wraps the result positions which use it. Inspect
    // those positions in their own scope before typing a neighboring
    // literal. A later use cannot choose the type of the initializer.
    pub(in crate::surface::validation) fn word_operand_type(
        &self,
        expression: &T,
    ) -> Option<ClickType> {
        match expression {
            T::Let { .. } | T::AlgebraicMatch { .. } => self.independent_type(expression),
            _ => self.known_type(expression),
        }
    }

    // These operators have a word result even with no expected type.
    // At a bound parameter their operands determine the format locally.
    pub(in crate::surface::validation) fn unsigned_operation(
        &self,
        expression: T,
    ) -> Result<T, ClickError> {
        let (left, right) = match &expression {
            T::BitwiseAnd(a, b)
            | T::BitwiseOr(a, b)
            | T::BitwiseXor(a, b)
            | T::Divide(a, b)
            | T::Remainder(a, b) => (a, Some(b)),
            T::ShiftLeft(a, _) | T::ShiftRight(a, _) | T::BitwiseNot(a) => (a, None),
            _ => return Ok(expression),
        };
        let word = |value: &T| match self.word_operand_type(value)? {
            ClickType::Parameter(name) if self.is_unsigned_parameter(&name) => {
                Some(ClickType::Parameter(name))
            }
            // This format has no C promotion. The same typed producer
            // supplies its result to a binding, a package and type_of.
            ty @ ClickType::Program(InterfaceType::UInt128) => Some(ty),
            _ => None,
        };
        let ty = word(left).or_else(|| right.and_then(|r| word(r)));
        let mut expression = expression;
        if let Some(ty) = ty {
            self.check_calculation(&mut expression, &ty)?;
        }
        Ok(expression)
    }

    /// A boundary such as a cast, quotient or typed read has a type of
    /// its own. In particular, do not descend into it with a result type.
    pub(super) fn operand_type(&self, term: &T) -> Option<ClickType> {
        integer_inference::infer::<std::convert::Infallible>(
            term,
            integer_inference::Context::Value,
            &|leaf| {
                if let Some(ty) = integer_inference::native_leaf_type(leaf) {
                    return Ok(Some(ClickType::Program(ty)));
                }
                Ok(match leaf {
                    T::Field {
                        field_type: Some(ty),
                        ..
                    } => Some(ClickType::Program(*ty)),
                    T::Index(base, _) => self
                        .operand_type(base)
                        .and_then(|t| t.interface_type()?.subscript_type())
                        .map(ClickType::Program),
                    T::CUnary {
                        op: CUnaryOp::Load,
                        operand,
                    } => self
                        .operand_type(operand)
                        .and_then(|t| t.interface_type()?.pointee())
                        .map(ClickType::Program),
                    T::Old(value)
                    | T::At {
                        expression: value, ..
                    }
                    | T::Exact(value) => self.operand_type(value),
                    T::Let { .. } | T::AlgebraicMatch { .. } => self.independent_type(leaf),
                    T::Apply { function, .. } => match self.operand_type(function) {
                        Some(ClickType::Function { result, .. }) => Some(*result),
                        _ => None,
                    },
                    T::Lambda {
                        parameters, result, ..
                    } => Some(lambdas::signature(parameters, result)),
                    _ => self.known_type(leaf),
                })
            },
        )
        .unwrap()
    }

    /// Visit result positions in their lexical scope. Leave guards,
    /// scrutinees and initializers at their own already resolved types.
    fn calculation(&self, term: &T, steps: &mut Vec<Exact>) -> Evidence {
        use Evidence::*;
        crate::instrumentation::record_deterministic_work(1);
        let start = steps.len();
        steps.push(Exact::Descend);
        match term {
            T::IntegerLiteral(_) => {
                steps[start] = Exact::Keep;
                Literals
            }
            T::Add(a, b) | T::Subtract(a, b) | T::Multiply(a, b) => {
                let a = self.calculation(a, steps);
                let b = self.calculation(b, steps);
                let result = a.operation(term, b, |name| self.is_word_parameter(name));
                if matches!(result, Known(ClickType::Program(_)) | Native(_)) {
                    // Native offsets stay inside the observed distance.
                    steps.truncate(start + 1);
                    steps[start] = Exact::operand(result.independent().as_ref());
                }
                result
            }
            T::Negate(value) => {
                let operand = self.calculation(value, steps);
                operand.operation(term, Literals, |name| self.is_word_parameter(name))
            }
            T::Old(value)
            | T::At {
                expression: value, ..
            } => self.calculation(value, steps),
            T::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let ty = click_type.clone().or_else(|| self.operand_type(value));
                self.with_scope(|| {
                    let _ = self.bind(name, ty);
                    self.calculation(body, steps)
                })
            }
            T::If {
                then_branch,
                else_branch,
                ..
            } => self
                .calculation(then_branch, steps)
                .branch(self.calculation(else_branch, steps)),
            T::AlgebraicMatch { scrutinee, arms } => {
                let ty = self.known_type(scrutinee);
                arms.iter()
                    .map(|arm| {
                        let types = self.variant_binding_types(
                            ty.as_ref(),
                            &arm.variant,
                            arm.bindings.len(),
                        );
                        self.with_bindings(&arm.bindings, types, || {
                            self.calculation(&arm.body, steps)
                        })
                    })
                    .reduce(Evidence::branch)
                    .unwrap_or(Unknown)
            }
            // The retained Standard cast to uint64 is address(p).
            // A written integer conversion uses CConversion instead.
            T::CUnary {
                op:
                    CUnaryOp::Cast(CastShape {
                        target_type: ProgramType::UInt64,
                        integer_mode: crate::kernel::IntegerCastMode::Standard,
                        ..
                    })
                    | CUnaryOp::AddressOf { .. }
                    | CUnaryOp::CheckedObjectAddress(_),
                ..
            }
            | T::ProgramExpression(
                ProgramExpression::Cast {
                    target_type: ProgramType::UInt64,
                    integer_mode: crate::kernel::IntegerCastMode::Standard,
                    ..
                }
                | ProgramExpression::AddressOf(_)
                | ProgramExpression::CheckedObjectAddress(_, _)
                | ProgramExpression::SliceData(_),
            ) => {
                steps[start] = Exact::Keep;
                Native(integer_inference::native_leaf_type(term))
            }
            _ => {
                let ty = self.operand_type(term);
                steps[start] = Exact::operand(ty.as_ref());
                ty.map_or(Unknown, Known)
            }
        }
    }

    pub(super) fn independent_type(&self, value: &T) -> Option<ClickType> {
        self.calculation(value, &mut Vec::new()).independent()
    }

    pub(in crate::surface::validation) fn check_calculation(
        &self,
        argument: &mut T,
        expected: &ClickType,
    ) -> Result<(), ClickError> {
        let mut steps = Vec::new();
        if *expected == ClickType::Integer {
            self.calculation(argument, &mut steps);
        }
        self.check_at(argument, expected, steps)
    }

    fn check_at(
        &self,
        argument: &mut T,
        expected: &ClickType,
        steps: Vec<Exact>,
    ) -> Result<(), ClickError> {
        match expected {
            ClickType::Integer => {
                observe(argument, &mut steps.into_iter());
                let exact = std::mem::replace(argument, T::ResourceWildcard);
                *argument = T::IntegerContext(Box::new(exact));
            }
            ClickType::Parameter(name) if self.is_signed_parameter(name) => {
                machine_context::signed_parameter(name, argument)?;
            }
            ClickType::Parameter(name) if self.is_unsigned_parameter(name) => {
                let written = std::mem::replace(argument, T::ResourceWildcard);
                *argument = machine_context::annotate_parameter(name, written)?;
            }
            ClickType::Program(ty) if integer_conversions::machine_integer_source_type(*ty) => {
                let written = std::mem::replace(argument, T::ResourceWildcard);
                *argument = machine_context::annotate_in_scope(*ty, written, &|operand| {
                    matches!(self.operand_type(operand), Some(ClickType::Program(t)) if t.is_thin_pointer())
                }).map_err(|error| {
                    let (message, kind) = error.diagnostic(&describe_interface_type(*ty));
                    ClickError::new(message).with_kind(kind)
                })?;
            }
            _ => {}
        }
        Ok(())
    }

    /// A standalone observation never gets a result type from its use.
    pub(in crate::surface::validation) fn standalone(
        &self,
        mut value: T,
        site: Site<'_>,
    ) -> Result<T, ClickError> {
        if contextual(&value) {
            let mut steps = Vec::new();
            match self.calculation(&value, &mut steps) {
                Evidence::Choice(Some(InterfaceType::Parameter(ty)))
                    if let Site::Let(name) = site =>
                {
                    return Err(ClickError::new(format!(
                        "ambiguous arithmetic in `let {name}`: write `let {name}: Integer = ...;` for the exact value or `let {name}: {} = ...;` for wrapping arithmetic",
                        ty.name()
                    )));
                }
                Evidence::Choice(ty) if let Site::Let(name) = site => {
                    let machine = ty
                        .map(|ty| diagnostics::describe_let_type(&ClickType::Program(ty)))
                        .unwrap_or_else(|| "<machine type>".to_owned());
                    return Err(ClickError::new(format!(
                        "untyped `let {name}` does arithmetic on a machine value; arithmetic takes its \
                         meaning from the type its result is used at, so write `let {name}: Integer = ...;` \
                         for the exact value or `let {name}: {machine} = ...;` for the C operation"
                    )));
                }
                evidence @ Evidence::Choice(_) => {
                    return Err(evidence.ambiguity(
                        &value,
                        match site {
                            Site::Pack => "`pack`",
                            Site::TypeOf => "`type_of`",
                            Site::Let(_) => unreachable!(),
                        },
                    ));
                }
                Evidence::Literals => value = T::IntegerContext(Box::new(value)),
                // A typed branch can fix the domain of a flexible sibling.
                // An operation observed as a single native value (such as
                // a pointer difference) keeps its own rules.
                Evidence::Known(ty) if matches!(steps.first(), Some(Exact::Descend)) => {
                    self.check_at(&mut value, &ty, steps)?
                }
                _ => {}
            }
        }
        Ok(value)
    }

    /// Collect constraints without using the default type of a flexible
    /// argument. Only an independent occurrence can choose how to calculate.
    pub(super) fn infer_arguments(
        &self,
        kind: &str,
        name: &str,
        signature: &Signature,
        arguments: &mut CallArguments,
    ) -> Result<TypeSubstitution, ClickError> {
        let allowed = signature
            .type_parameters
            .iter()
            .map(String::as_str)
            .collect();
        let mut substitution = TypeSubstitution::new();
        let mut deferred = Vec::new();
        for (parameter, argument) in signature.parameters.iter().zip(arguments) {
            crate::instrumentation::record_deterministic_work(1);
            if !type_needs_instantiation(parameter) {
                continue;
            }
            let actual = if let ClickType::Parameter(binder) = parameter {
                let mut steps = Vec::new();
                let evidence = self.calculation(argument, &mut steps);
                let actual = evidence.independent();
                if contextual(argument) && !matches!(evidence, Evidence::Native(_)) {
                    deferred.push((binder, argument, evidence, steps));
                }
                actual
            } else {
                self.operand_type(argument)
            };
            if let Some(actual) = actual {
                unify_click_type(parameter, &actual, &allowed, &mut substitution).map_err(
                    |message| {
                        ClickError::new(format!(
                            "cannot infer type arguments for {kind} `{name}`: {message}"
                        ))
                    },
                )?;
            }
        }
        // Keep defaults separate until all ambiguous arguments have
        // been checked. Then a constructor in another argument (e.g.
        // Option::None for Option<T>) can use the final substitution.
        let mut defaults = TypeSubstitution::new();
        for (binder, argument, evidence, steps) in deferred {
            if let Some(expected) = substitution.get(binder) {
                self.check_at(argument, expected, steps)?;
            } else if matches!(evidence, Evidence::Literals) {
                defaults.insert(binder.clone(), ClickType::Integer);
                let literal = std::mem::replace(argument, T::ResourceWildcard);
                *argument = T::IntegerContext(Box::new(literal));
            } else if matches!(evidence, Evidence::Choice(_)) {
                return Err(evidence.ambiguity(
                    argument,
                    &format!("{kind} `{name}` argument for `{binder}`"),
                ));
            }
        }
        substitution.extend(defaults);
        Ok(substitution)
    }
}
