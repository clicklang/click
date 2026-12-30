//! How specification arithmetic on machine values is read.
//!
//! Arithmetic on machine values takes its meaning from the type its result
//! is used at. Where an Integer is expected, `+`, `-`, `*` and negation are
//! exact Integer operations and each machine operand of them is observed
//! with `to_integer`: an operand of a comparison that reads as Integer, an
//! argument for an `Integer` parameter of a pure function or theorem, the
//! value of `let s: Integer`, an `Integer` constructor field, an `Integer`
//! resource field's `fold` value, the body of a `-> Integer` function,
//! each `decreases` measure component, and every arm of a `match` and
//! branch of an `if` in one of those positions
//! (an `if`'s condition stays a proposition). Where a machine type is
//! expected the
//! operation is C's at that type, as written; at an 8- or 16-bit type it is
//! that type's own operator (decision G2), which lowering marks
//! (`SpecExpression::at_machine_type`). An untyped `let` has no
//! expected type, so one whose value does arithmetic on a machine value is
//! refused and names both annotations. An untyped `let` has its value's
//! type, and each `let` in scope is an operand of its type, so arithmetic
//! on an earlier Integer `let` is Integer arithmetic. A typed `let` gives an
//! unsuffixed literal its machine type.
//!
//! The parser decides this because the reading is a rewrite of the parsed
//! expression (the inserted `to_integer` is what lowering, expansion and
//! diagnostics see), and the expected type of each position above is known
//! from declarations the parser already indexes before it parses bodies.
//! Declaration expansion handles written Integer contexts, omitted generic
//! arguments and untyped bindings once imports and fields are resolved.

use super::*;

/// What a name bound inside a specification expression, by a `let` or a
/// `match` arm, is as an arithmetic operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum LocalOperand {
    Integer,
    Machine,
    /// A pointer or floating-point value, which has only a C meaning.
    COnly,
    /// A field of a type parameter or a datatype: the parser does not know
    /// its type, so it is never observed.
    Unknown,
}

pub(super) type LocalOperands = BinderMap<LocalOperand>;

/// Binds `bound` in `scope` for the duration of `body`, then restores what
/// each name meant before.
fn with_locals<T>(
    scope: &mut LocalOperands,
    bound: Vec<(SurfaceBinder, LocalOperand)>,
    body: impl FnOnce(&mut LocalOperands) -> T,
) -> T {
    let previous = bound
        .into_iter()
        .map(|(name, operand)| {
            let previous = scope.insert(name.clone(), operand);
            (name, previous)
        })
        .collect::<Vec<_>>();
    let result = body(scope);
    for (name, previous) in previous.into_iter().rev() {
        match previous {
            Some(previous) => scope.insert(name, previous),
            None => scope.remove(&name),
        };
    }
    result
}

/// Only syntactic categories are needed during parsing; full signatures stay
/// in the typed AST. Copying an alias never copies its parameter list.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum SpecificationBinding {
    Function { proposition_result: bool },
    Proposition,
}

/// A lexical binding shadows all of its previous meaning at once. Pointers
/// keep their program type even though arithmetic must not observe them as
/// machine integers.
#[derive(Clone, Copy, Debug)]
pub(super) struct LetOperand {
    kind: LocalOperand,
    pub(super) ty: Option<InterfaceType>,
    specification: Option<SpecificationBinding>,
}

pub(super) type LetOperands = BinderMap<LetOperand>;
pub(super) type ShadowedLet = (SurfaceBinder, Option<LetOperand>);

/// An array operand is the pointer to its first element.
fn c_only_type(ty: InterfaceType) -> bool {
    ty.is_pointer()
        || matches!(
            ty,
            InterfaceType::Array(..) | InterfaceType::Float32 | InterfaceType::Float64
        )
}

impl Parser {
    /// The current lexical binding wins even if it shadows a slice with
    /// something whose type the parser cannot yet infer.
    pub(super) fn is_slice_binding(&self, name: &str) -> bool {
        let ty = match self.let_operands.get(name) {
            Some(binding) => binding.ty,
            None => self.names.spec_types.get(name).copied(),
        };
        ty.is_some_and(InterfaceType::is_slice_pointer)
    }

    pub(super) fn specification_binding_kind(
        &self,
        name: &(impl binders::BinderKey + ?Sized),
    ) -> Option<SpecificationBinding> {
        self.let_operands.get(name)?.specification
    }

    /// What `name` is as an operand: a binding of the expression being
    /// read, then a `let` in scope.
    fn local_operand(
        &self,
        scope: &LocalOperands,
        name: &(impl binders::BinderKey + ?Sized),
    ) -> Option<LocalOperand> {
        scope
            .get(name)
            .copied()
            .or_else(|| self.let_operands.get(name).map(|binding| binding.kind))
    }

    /// Records what the `let` binding `name` is as an operand, from its
    /// annotation or, without one, its value, and returns what the name
    /// meant before.
    pub(super) fn bind_let_operand(
        &mut self,
        name: impl Into<SurfaceBinder>,
        click_type: Option<&ClickType>,
        value: Option<&SyntaxTerm>,
    ) -> ShadowedLet {
        let name = name.into();
        let specification_type = match click_type {
            Some(ClickType::Function { result, .. }) => Some(SpecificationBinding::Function {
                proposition_result: result.as_ref() == &ClickType::Proposition,
            }),
            Some(ClickType::Proposition) => Some(SpecificationBinding::Proposition),
            Some(_) => None,
            None => value.and_then(|value| match value {
                SyntaxTerm::Lambda { result, .. } => Some(SpecificationBinding::Function {
                    proposition_result: *result == ClickType::Proposition,
                }),
                SyntaxTerm::Proposition(_) => Some(SpecificationBinding::Proposition),
                SyntaxTerm::Call { name, .. } if self.proposition_function_names.contains(name) => {
                    Some(SpecificationBinding::Proposition)
                }
                SyntaxTerm::Apply { function, .. } => {
                    let proposition_result = match function.as_ref() {
                        SyntaxTerm::Binding(name)
                        | SyntaxTerm::ProgramBinding(name)
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            crate::kernel::BindingName::Named(name),
                        )) => matches!(
                            self.specification_binding_kind(name),
                            Some(SpecificationBinding::Function {
                                proposition_result: true
                            })
                        ),
                        _ => {
                            lambdas::application_result_type(function) == Ok(ClickType::Proposition)
                        }
                    };
                    proposition_result.then_some(SpecificationBinding::Proposition)
                }
                SyntaxTerm::Binding(name)
                | SyntaxTerm::ProgramBinding(name)
                | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                    crate::kernel::BindingName::Named(name),
                )) => self.specification_binding_kind(name),
                _ => None,
            }),
        };
        let (kind, ty) = match (click_type, value) {
            (Some(ClickType::Integer), _) => (LocalOperand::Integer, None),
            (Some(ClickType::Program(ty)), _) => {
                let kind = if c_only_type(*ty) {
                    LocalOperand::COnly
                } else {
                    LocalOperand::Machine
                };
                (kind, Some(*ty))
            }
            (None, Some(value)) if self.integer_operand(value) => (LocalOperand::Integer, None),
            (None, Some(value)) => {
                let ty = self.machine_operand_type(value);
                let kind = if ty.is_some_and(c_only_type) || self.has_c_only_operand(value) {
                    LocalOperand::COnly
                } else {
                    LocalOperand::Machine
                };
                (kind, ty)
            }
            _ => (LocalOperand::Unknown, None),
        };
        let previous = self.let_operands.insert(
            name.clone(),
            LetOperand {
                kind,
                ty,
                specification: specification_type,
            },
        );
        (name, previous)
    }

    /// Records a contract's or theorem's `let`, in scope for the rest of
    /// the declaration.
    pub(super) fn bind_contract_let_operand(&mut self, binding: &ContractLetBinding) {
        let value = match &binding.kind {
            ContractLetBindingKind::Value(value) => Some(value),
            _ => None,
        };
        self.bind_let_operand(&binding.name, binding.click_type.as_ref(), value);
    }

    /// Ends the scope of the `let` bindings `shadowed` recorded, latest first.
    pub(super) fn unbind_let_operands(&mut self, shadowed: Vec<ShadowedLet>) {
        for (name, previous) in shadowed.into_iter().rev() {
            match previous {
                Some(binding) => self.let_operands.insert(name, binding),
                None => self.let_operands.remove(&name),
            };
        }
    }

    /// Replaces the `let` bindings in scope, for a declaration that starts
    /// its own, and returns the enclosing ones.
    pub(super) fn take_let_operands(&mut self) -> LetOperands {
        std::mem::take(&mut self.let_operands)
    }

    pub(super) fn restore_let_operands(&mut self, previous: LetOperands) {
        self.let_operands = previous;
    }

    /// A comparison as the file's specification arithmetic reads it. A
    /// comparison that does arithmetic, at the top of an operand or in an
    /// arm of a match there, or that compares an Integer with a machine value,
    /// compares exact Integers: each machine operand of its arithmetic is
    /// observed with `to_integer`, so `x + 1 > x` reads
    /// `to_integer(x) + 1 > to_integer(x)`. A population count is a
    /// quantity, so a comparison with a `count(...)` operand compares
    /// Integers too. A comparison with a pointer operand keeps its C
    /// meaning. One of unsuffixed literals alone has no operand to observe,
    /// so `specification_comparison` marks it when C's reading could differ.
    pub(super) fn reads_as_integer_comparison(
        &self,
        left: &SyntaxTerm,
        operator: ComparisonOperator,
        right: &SyntaxTerm,
    ) -> bool {
        if !self.integer_arithmetic || operator == ComparisonOperator::In {
            return false;
        }
        let left_integer = self.integer_operand(left);
        let right_integer = self.integer_operand(right);
        let mixed = left_integer != right_integer;
        let arithmetic = has_arithmetic_spine(left) || has_arithmetic_spine(right);
        let counted = has_count_operand(left) || has_count_operand(right);
        !(left_integer && right_integer)
            && (mixed || arithmetic || counted)
            && !self.has_c_only_operand(left)
            && !self.has_c_only_operand(right)
    }

    pub(super) fn specification_comparison(
        &self,
        left: SyntaxTerm,
        operator: ComparisonOperator,
        right: SyntaxTerm,
    ) -> SyntaxProposition {
        if self.integer_arithmetic
            && operator != ComparisonOperator::In
            && wide_literal_results(vec![&left, &right])
        {
            return SyntaxProposition::Comparison {
                left: SyntaxTerm::IntegerContext(Box::new(left)),
                operator,
                right,
            };
        }
        if self.reads_as_integer_comparison(&left, operator, &right) {
            let exact = |operand: SyntaxTerm| {
                let unknown = self.has_unknown_operand(&operand, &mut LocalOperands::new());
                let operand = self.observe_machine_operands(operand);
                if unknown {
                    SyntaxTerm::IntegerContext(Box::new(operand))
                } else {
                    operand
                }
            };
            return SyntaxProposition::Comparison {
                left: exact(left),
                operator,
                right: exact(right),
            };
        }
        SyntaxProposition::Comparison {
            left,
            operator,
            right,
        }
    }

    /// `expression` read where an Integer is expected: its arithmetic, if
    /// it does any on values with an Integer observation, is exact.
    pub(super) fn at_integer_position(&self, expression: SyntaxTerm) -> SyntaxTerm {
        if self.integer_arithmetic
            && has_arithmetic_spine(&expression)
            && !self.has_c_only_operand(&expression)
        {
            self.observe_machine_operands(expression)
        } else {
            expression
        }
    }

    /// A typed `let` and an inline type context select the same calculation.
    /// Prepare the result positions now. Check independent operands once
    /// their signatures and lexical bindings are available.
    pub(super) fn integer_type_context(
        &self,
        expression: SyntaxTerm,
        ty: ClickType,
    ) -> Result<SyntaxTerm, ClickError> {
        match ty {
            ClickType::Integer => Ok(SyntaxTerm::IntegerContext(Box::new(expression))),
            // The enclosing binder determines signedness. Wait until
            // declaration expansion before assigning a range to literals.
            ClickType::Parameter(name) => Ok(SyntaxTerm::MachineContext(
                InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(&name)),
                Box::new(expression),
            )),
            ClickType::Program(ty) if integer_conversions::machine_integer_source_type(ty) => {
                machine_context::annotate_in_scope(ty, expression, &|term| {
                    self.machine_operand_type(term)
                        .is_some_and(|ty| ty.is_thin_pointer())
                })
                .map_err(|error| {
                    let (message, kind) = error.diagnostic(&self.machine_type_spelling(ty));
                    self.error(message).with_kind(kind)
                })
            }
            _ => Err(self
                .error("an expression type context requires `Integer` or a machine integer type")
                .with_kind(ClickErrorKind::Type)),
        }
    }

    /// `interface_type` as the sidecar's language spells it.
    fn machine_type_spelling(&self, interface_type: InterfaceType) -> String {
        let name = describe_interface_type(interface_type);
        if !self.verifies_rust() {
            return name;
        }
        crate::surface::diagnostics::rust_integer_name(&name).to_owned()
    }

    /// The value of `let name: interface_type = value;`: an unsuffixed literal, or
    /// the negation of one, takes the declared machine type, and one
    /// outside its range is refused.
    pub(super) fn typed_let_literal(
        &self,
        name: &str,
        interface_type: InterfaceType,
        value: SyntaxTerm,
    ) -> Result<SyntaxTerm, ClickError> {
        let (digits, negative) = match &value {
            SyntaxTerm::IntegerLiteral(digits) => (digits, false),
            SyntaxTerm::Negate(inner) => match inner.as_ref() {
                SyntaxTerm::IntegerLiteral(digits) => (digits, true),
                _ => return Ok(value),
            },
            _ => return Ok(value),
        };
        let Some(suffix) = rust_literals::IntegerSuffix::of_c_type(interface_type) else {
            return Ok(value);
        };
        let literal = rust_literals::IntegerLiteral {
            digits: digits.clone(),
            suffix: Some(suffix),
        };
        match literal.checked_constant(negative) {
            Ok(fixed) => Ok(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::checked_integer_literal(fixed),
            )),
            Err(_) => {
                let (least, greatest) = suffix.range();
                let spelling = self.machine_type_spelling(interface_type);
                Err(self.error(format!(
                    "`let {name}: {spelling}` cannot hold {}{digits}; a `{spelling}` lies in \
                     {least}..={greatest}",
                    if negative { "-" } else { "" }
                )))
            }
        }
    }

    /// Whether `expression` is already an exact Integer: an Integer
    /// binding, a `to_integer` observation, or arithmetic over them.
    pub(super) fn integer_operand(&self, expression: &SyntaxTerm) -> bool {
        self.integer_operand_in_scope(expression, &mut LocalOperands::new())
    }

    fn let_arithmetic_operand(
        &self,
        declared: Option<&ClickType>,
        value: &SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> LocalOperand {
        match declared {
            Some(ClickType::Integer) => LocalOperand::Integer,
            None if self.integer_operand_in_scope(value, scope) => LocalOperand::Integer,
            _ => LocalOperand::Machine,
        }
    }

    fn integer_operand_in_scope(&self, expression: &SyntaxTerm, scope: &mut LocalOperands) -> bool {
        if let Some(id) = expression.generated_binder() {
            return self.local_operand(scope, &id) == Some(LocalOperand::Integer);
        }

        match expression {
            SyntaxTerm::IntegerContext(_) => true,

            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                self.integer_operand_in_scope(left, scope)
                    || self.integer_operand_in_scope(right, scope)
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.integer_operand_in_scope(inner, scope),
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let operand = self.let_arithmetic_operand(click_type.as_ref(), value, scope);
                with_locals(scope, vec![(name.clone(), operand)], |scope| {
                    self.integer_operand_in_scope(body, scope)
                })
            }
            // A match or a conditional is an Integer when a value it can
            // produce is one.
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.integer_operand_in_scope(then_branch, scope)
                    || self.integer_operand_in_scope(else_branch, scope)
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.integer_operand_in_scope(&arm.body, scope)
                })
            }),
            // `program::name` is the program's binding, never a Click Integer.
            SyntaxTerm::ProgramBinding(_) => false,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => match self.local_operand(scope, name) {
                Some(operand) => operand == LocalOperand::Integer,
                None => self.integer_leaf(expression),
            },
            leaf => self.integer_leaf(leaf),
        }
    }

    fn integer_leaf(&self, expression: &SyntaxTerm) -> bool {
        match expression {
            SyntaxTerm::Call { name, arguments } => {
                name == "to_integer"
                    || crate::surface::integer_truncation::is_integer_truncation(name)
                    || self.integer_function_names.contains(name)
                    || (!arguments.types.is_empty()
                        && self
                            .signature_positions_of(name)
                            .and_then(|positions| positions.result)
                            .and_then(|index| arguments.types.get(index))
                            == Some(&ClickType::Integer))
            }
            SyntaxTerm::ProgramBinding(_) => false,
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => {
                self.names.contains_any(NameKind::INTEGERS, name)
                    || crate::surface::is_loop_iterations_spelling(name)
                    || matches!(
                        self.names.arm_binding_types.get(name),
                        Some(AlgebraicFieldType::Integer)
                    )
            }
            // A fold is an Integer when a value it can produce is one.
            SyntaxTerm::RangeFold { initial, body, .. } => {
                self.integer_operand(initial) || self.integer_operand(body)
            }
            _ => false,
        }
    }

    /// What each binding of a `match` arm is as an operand, from its
    /// constructor's declared field types.
    fn arm_operands(&self, arm: &AlgebraicMatchArm) -> Vec<(SurfaceBinder, LocalOperand)> {
        let fields = self
            .algebraic_variant_fields
            .get(&(arm.type_name.clone(), arm.variant.clone()))
            .filter(|fields| fields.len() == arm.bindings.len());
        arm.bindings
            .iter()
            .enumerate()
            .map(|(index, binding)| {
                let operand = match fields.map(|fields| &fields[index]) {
                    Some(AlgebraicFieldType::Integer) => LocalOperand::Integer,
                    Some(AlgebraicFieldType::C { interface_type, .. })
                        if c_only_type(*interface_type) =>
                    {
                        LocalOperand::COnly
                    }
                    Some(AlgebraicFieldType::C { .. }) => LocalOperand::Machine,
                    _ => LocalOperand::Unknown,
                };
                (binding.clone(), operand)
            })
            .collect()
    }

    /// Whether an arithmetic operand of `expression` has only a C meaning:
    /// a pointer parameter, an `address(p)` of a pointer, or a floating-point
    /// value, which has no Integer observation.
    pub(super) fn has_c_only_operand(&self, expression: &SyntaxTerm) -> bool {
        self.has_c_only_operand_in_scope(expression, &mut LocalOperands::new())
    }

    fn has_c_only_operand_in_scope(
        &self,
        expression: &SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> bool {
        match expression {
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                self.has_c_only_operand_in_scope(left, scope)
                    || self.has_c_only_operand_in_scope(right, scope)
            }
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.has_c_only_operand_in_scope(inner, scope),
            SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.has_c_only_operand_in_scope(then_branch, scope)
                    || self.has_c_only_operand_in_scope(else_branch, scope)
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.has_c_only_operand_in_scope(&arm.body, scope)
                })
            }),
            // This asks only whether the binding is `COnly`, so it does not
            // classify the value as an Integer, which would walk it twice.
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let c_only = match click_type {
                    Some(ClickType::Program(ty)) => c_only_type(*ty),
                    Some(_) => false,
                    None => self.has_c_only_operand_in_scope(value, scope),
                };
                let operand = if c_only {
                    LocalOperand::COnly
                } else {
                    LocalOperand::Machine
                };
                with_locals(scope, vec![(name.clone(), operand)], |scope| {
                    self.has_c_only_operand_in_scope(body, scope)
                })
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if self.local_operand(scope, name).is_some() => {
                self.local_operand(scope, name) == Some(LocalOperand::COnly)
            }
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) if matches!(
                self.names.arm_binding_types.get(name),
                Some(AlgebraicFieldType::C { interface_type, .. }) if interface_type.is_thin_pointer()
            ) =>
            {
                true
            }
            // A call of a pure function that returns a pointer.
            SyntaxTerm::Call { name, .. }
                if self.pointer_result_functions.contains(name)
                    || names::library_pointer_result_functions().contains(name) =>
            {
                true
            }
            // A method that is a library function returning a pointer,
            // `s.as_ptr()`.
            SyntaxTerm::MethodCall { method, .. }
                if names::library_pointer_result_methods().contains(method.as_str()) =>
            {
                true
            }
            // A Rust slice's data pointer, `s.as_ptr()`
            // (`design/rust-slice-values.md`, step 3b).
            SyntaxTerm::ProgramExpression(ProgramExpression::SliceData(_)) => true,
            // An address, `&r->arr[0]`, or a cast to a pointer or float type.
            SyntaxTerm::ProgramExpression(
                ProgramExpression::AddressOf(_) | ProgramExpression::CheckedObjectAddress(_, _),
            )
            | SyntaxTerm::CUnary {
                op: CUnaryOp::AddressOf { .. } | CUnaryOp::CheckedObjectAddress(_),
                ..
            } => true,
            SyntaxTerm::ProgramExpression(ProgramExpression::Cast { target_type, .. })
            | SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(CastShape { target_type, .. }),
                ..
            } if target_type.is_thin_pointer()
                || matches!(*target_type, ProgramType::Float32 | ProgramType::Float64) =>
            {
                true
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                matches!(
                    value.program_type(),
                    ProgramType::Float32 | ProgramType::Float64
                )
            }
            SyntaxTerm::Index(..)
            | SyntaxTerm::Binding(_)
            | SyntaxTerm::ProgramBinding(_)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(_),
            )) => {
                self.machine_operand_type(expression)
                    .is_some_and(c_only_type)
                    || self.names_an_array_object(expression)
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. })
            | SyntaxTerm::MemoryLoad { value_type, .. }
            | SyntaxTerm::CUnary {
                op: CUnaryOp::TypedLoad(TypedLoadShape { value_type, .. }),
                ..
            }
            | SyntaxTerm::Field {
                lowered: ProgramExpression::TypedLoad { value_type, .. },
                ..
            } => {
                value_type.is_thin_pointer()
                    || matches!(
                        *value_type,
                        ProgramType::Array(..) | ProgramType::Float32 | ProgramType::Float64
                    )
            }
            SyntaxTerm::ProgramExpression(cast @ ProgramExpression::Cast { .. }) => {
                self.address_casts.contains(cast)
            }
            SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(_),
                ..
            } => match contract_expression_as_program_expression(expression) {
                Some(cast) => self.address_casts.contains(&cast),
                None => self.address_terms.contains(expression),
            },
            _ => false,
        }
    }

    /// Whether `operand` names a declared array object, such as a global, that
    /// no parameter, binding or local of that name hides.
    fn names_an_array_object(&self, operand: &SyntaxTerm) -> bool {
        let (SyntaxTerm::Binding(name)
        | SyntaxTerm::ProgramBinding(name)
        | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::Named(name),
        ))) = operand
        else {
            return false;
        };
        self.named_operand_type(name).is_none()
            && self
                .object_declaration(name)
                .is_some_and(|object| object.array_element_type().is_some())
    }

    /// Whether an arithmetic operand of `expression` is a field whose type the
    /// parser doesn't know, such as `T`. `observe_machine_operands` leaves it
    /// as written, so the position's Integer context has to be written out for
    /// declaration expansion to observe it once the type is resolved.
    fn has_unknown_operand(&self, expression: &SyntaxTerm, scope: &mut LocalOperands) -> bool {
        match expression {
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right)
            | SyntaxTerm::If {
                then_branch: left,
                else_branch: right,
                ..
            } => self.has_unknown_operand(left, scope) || self.has_unknown_operand(right, scope),
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.has_unknown_operand(inner, scope),
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let operand = self.let_arithmetic_operand(click_type.as_ref(), value, scope);
                with_locals(scope, vec![(name.clone(), operand)], |scope| {
                    self.has_unknown_operand(body, scope)
                })
            }
            SyntaxTerm::AlgebraicMatch { arms, .. } => arms.iter().any(|arm| {
                with_locals(scope, self.arm_operands(arm), |scope| {
                    self.has_unknown_operand(&arm.body, scope)
                })
            }),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self.local_operand(scope, name) == Some(LocalOperand::Unknown),
            _ => false,
        }
    }

    /// `expression` with each machine operand of its arithmetic observed
    /// with `to_integer`, in every arm of a match, branch of a conditional and
    /// body of a `let` it produces. Unsuffixed literals take the Integer type from context,
    /// and Integer operands are left as they are.
    pub(super) fn observe_machine_operands(&self, expression: SyntaxTerm) -> SyntaxTerm {
        self.observe_machine_operands_in_scope(expression, &mut LocalOperands::new())
    }

    fn observe_machine_operands_in_scope(
        &self,
        expression: SyntaxTerm,
        scope: &mut LocalOperands,
    ) -> SyntaxTerm {
        let observe = |expression: Box<SyntaxTerm>, scope: &mut LocalOperands| {
            Box::new(self.observe_machine_operands_in_scope(*expression, scope))
        };
        match expression {
            SyntaxTerm::Add(left, right) => {
                SyntaxTerm::Add(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Subtract(left, right) => {
                SyntaxTerm::Subtract(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Multiply(left, right) => {
                SyntaxTerm::Multiply(observe(left, scope), observe(right, scope))
            }
            SyntaxTerm::Negate(inner) => SyntaxTerm::Negate(observe(inner, scope)),
            SyntaxTerm::Old(inner) if has_arithmetic_spine(&inner) => {
                SyntaxTerm::Old(observe(inner, scope))
            }
            SyntaxTerm::At {
                selector,
                expression,
            } if has_arithmetic_spine(&expression)
                || self.integer_operand_in_scope(&expression, scope) =>
            {
                SyntaxTerm::At {
                    selector,
                    expression: observe(expression, scope),
                }
            }
            // Each branch is in the position the conditional is in; the
            // condition is a proposition, read as it was parsed.
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } => SyntaxTerm::If {
                condition,
                then_branch: observe(then_branch, scope),
                else_branch: observe(else_branch, scope),
            },
            // Each arm is in the position the match is in.
            SyntaxTerm::AlgebraicMatch { scrutinee, arms } => SyntaxTerm::AlgebraicMatch {
                scrutinee,
                arms: arms
                    .into_iter()
                    .map(|arm| {
                        let bound = self.arm_operands(&arm);
                        let AlgebraicMatchArm {
                            type_name,
                            variant,
                            bindings,
                            body,
                        } = arm;
                        let body = with_locals(scope, bound, |scope| {
                            self.observe_machine_operands_in_scope(body, scope)
                        });
                        AlgebraicMatchArm {
                            type_name,
                            variant,
                            bindings,
                            body,
                        }
                    })
                    .collect(),
            },
            // The body is in the position the `let` is in. The bound value
            // keeps the meaning its own type gives it.
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } if has_arithmetic_spine(&body) => {
                let operand = self.let_arithmetic_operand(click_type.as_ref(), &value, scope);
                let body = with_locals(scope, vec![(name.clone(), operand)], |scope| {
                    observe(body, scope)
                });
                SyntaxTerm::Let {
                    name,
                    click_type,
                    value,
                    body,
                }
            }
            SyntaxTerm::IntegerLiteral(value) => SyntaxTerm::IntegerLiteral(value),
            SyntaxTerm::Binding(ref name)
            | SyntaxTerm::ProgramBinding(ref name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(ref name),
            )) if self.local_operand(scope, name) == Some(LocalOperand::Unknown) => expression,
            // An Integer operand, including one under `old` or `at`, is
            // already exact.
            leaf if self.integer_operand_in_scope(&leaf, scope) => leaf,
            leaf => SyntaxTerm::Call {
                name: "to_integer".to_string(),
                arguments: vec![leaf].into(),
            },
        }
    }

    pub(super) fn local_operand_type(&self, name: &str) -> Option<InterfaceType> {
        match self.contested_object(name) {
            Some(NamedObject::Local(ty)) => return Some(ty),
            Some(NamedObject::FileScope(StorageDeclaration::Complete(ty)))
                if !ty.is_aggregate() =>
            {
                return Some(ty.into());
            }
            Some(NamedObject::FileScope(_)) => return None,
            None => {}
        }
        self.locals_by_function
            .get(self.reference_binding_function.as_ref()?)?
            .types
            .get(name)
            .copied()
    }

    pub(super) fn named_operand_type(&self, name: &str) -> Option<InterfaceType> {
        if let Some(field) = self.names.arm_binding_types.get(name) {
            return match field {
                AlgebraicFieldType::C { interface_type, .. } => Some(*interface_type),
                _ => None,
            };
        }
        if let Some(binding) = self.let_operands.get(name) {
            return binding.ty;
        }
        // A local in scope at the point read hides a parameter of its name.
        if self.names.program_parameter_types.contains_key(name)
            && let Some(NamedObject::Local(ty)) = self.contested_object(name)
        {
            return Some(ty);
        }
        self.names
            .program_parameter_types
            .get(name)
            .or_else(|| self.names.spec_types.get(name))
            .copied()
            .or_else(|| {
                (name == "result")
                    .then_some(self.current_result_interface_type)
                    .flatten()
            })
            .or_else(|| self.local_operand_type(name))
    }

    /// The machine type of an arithmetic operand, where its spelling shows
    /// it: a parameter, `result`, a suffixed constant, a load or a cast.
    pub(super) fn machine_operand_type(&self, operand: &SyntaxTerm) -> Option<InterfaceType> {
        if let Some(id) = operand.generated_binder() {
            return self.let_operands.get(&id)?.ty;
        }

        if let SyntaxTerm::MachineContext(ty, _) = operand {
            return Some(*ty);
        }
        match operand {
            SyntaxTerm::Old(inner)
            | SyntaxTerm::Exact(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => self.in_operand_scope(operand, |parser| parser.machine_operand_type(inner)),
            SyntaxTerm::Index(base, _) => self.machine_operand_type(base)?.subscript_type(),
            SyntaxTerm::Binding(name)
            | SyntaxTerm::ProgramBinding(name)
            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named(name),
            )) => self.named_operand_type(name),
            SyntaxTerm::CUnary {
                op: CUnaryOp::Load,
                operand,
            } => self.machine_operand_type(operand)?.pointee(),
            _ => integer_inference::native_leaf_type(operand),
        }
    }
}

/// Whether `operands` have only unsuffixed literals, and arithmetic on
/// them, as results, one of them above the `int64` maximum. No operand
/// gives such literals a machine type, so they are Integers, but C types the
/// large one `uint64` and converts the others to it: `0 - 1` would equal
/// `18446744073709551615`. Smaller literals are all signed in C, where each
/// operation is exact or undefined, so both readings agree on them.
pub(in crate::surface) fn wide_literal_results(operands: Vec<&SyntaxTerm>) -> bool {
    let mut wide = false;
    let mut pending = operands;
    while let Some(term) = pending.pop() {
        match term {
            SyntaxTerm::IntegerLiteral(text) => wide |= text.parse::<i64>().is_err(),
            SyntaxTerm::Negate(inner)
            | SyntaxTerm::Old(inner)
            | SyntaxTerm::At {
                expression: inner, ..
            } => pending.push(inner),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right)
            | SyntaxTerm::If {
                then_branch: left,
                else_branch: right,
                ..
            } => pending.extend([left.as_ref(), right.as_ref()]),
            SyntaxTerm::AlgebraicMatch { arms, .. } => {
                pending.extend(arms.iter().map(|arm| &arm.body));
            }
            SyntaxTerm::Let { body, .. } => pending.push(body),
            _ => return false,
        }
    }
    wide
}

/// Whether `expression` is `+ - * & | ^ ~` at its root, the arithmetic a
/// narrow position makes its type's own (decision G2).
pub(in crate::surface) fn is_narrow_arithmetic(expression: &SyntaxTerm) -> bool {
    matches!(
        expression,
        SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
            | SyntaxTerm::Multiply(..)
            | SyntaxTerm::BitwiseAnd(..)
            | SyntaxTerm::BitwiseOr(..)
            | SyntaxTerm::BitwiseXor(..)
            | SyntaxTerm::BitwiseNot(..)
    )
}

/// The refusal of arithmetic at the 8- or 16-bit `expected` type over an
/// operand `operand` of type `actual` (decision G2), with the explicit
/// conversion it names.
pub(in crate::surface) fn mixed_narrow_arithmetic_message(
    position: &str,
    expected: &str,
    operand: &str,
    actual: &str,
) -> String {
    format!(
        "{position} does arithmetic at {expected}, which is {expected}'s own operator and \
         needs {expected} operands, but `{operand}` is {actual}; write the conversion \
         explicitly, as in `{operand} as {expected}`, or compute at a wider type and \
         convert the result"
    )
}

/// Whether `expression` or an operand of its arithmetic is a population
/// count, looking through `old`.
pub(super) fn has_count_operand(expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::ResourceCount(_) => true,
        SyntaxTerm::Add(left, right)
        | SyntaxTerm::Subtract(left, right)
        | SyntaxTerm::Multiply(left, right) => has_count_operand(left) || has_count_operand(right),
        SyntaxTerm::Negate(inner) | SyntaxTerm::Old(inner) => has_count_operand(inner),
        _ => false,
    }
}

/// Whether `expression` does `+`, `-`, `*` or negation at its top, looking
/// through `old`, `at`, the arms of a match, the branches of a conditional and
/// the body of a `let`, each of which is in the position the whole is in.
pub(in crate::surface) fn has_arithmetic_spine(expression: &SyntaxTerm) -> bool {
    has_result_operation(expression, false)
}

/// Native byte and short operators also include bitwise operations. They
/// need a result type to survive a round trip through specification syntax.
pub(in crate::surface) fn has_narrow_arithmetic_spine(expression: &SyntaxTerm) -> bool {
    has_result_operation(expression, true)
}

fn has_result_operation(expression: &SyntaxTerm, narrow: bool) -> bool {
    match expression {
        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..) => true,
        // A negative literal, `-128`, is a constant, not arithmetic.
        SyntaxTerm::Negate(inner) => !matches!(inner.as_ref(), SyntaxTerm::IntegerLiteral(_)),
        SyntaxTerm::Old(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => has_result_operation(inner, narrow),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        } => has_result_operation(then_branch, narrow) || has_result_operation(else_branch, narrow),
        SyntaxTerm::AlgebraicMatch { arms, .. } => arms
            .iter()
            .any(|arm| has_result_operation(&arm.body, narrow)),
        SyntaxTerm::Let { body, .. } => has_result_operation(body, narrow),
        _ => narrow && is_narrow_arithmetic(expression),
    }
}

/// Index the parts of a signature needed before declaration expansion.
/// Integer formals select exact arithmetic. A direct type parameter can
/// select an argument's domain or the type of a call's result.
#[derive(Clone, Default)]
pub(in crate::surface) struct SignaturePositions {
    exact: Vec<usize>,
    arity: (usize, usize),
    generic: Vec<(usize, usize)>,
    result: Option<usize>,
    /// For `f<T>(..., x: K<T>, ...) -> T`, the position of `x` and `K`.
    element: Option<(usize, String)>,
}

impl SignaturePositions {
    /// Build the same position index for already parsed imports.
    pub(in crate::surface) fn imported(
        binders: &[String],
        parameters: &[FunctionParameter],
        result: Option<&ClickType>,
    ) -> Option<Self> {
        let indices = binders
            .iter()
            .enumerate()
            .map(|(i, name)| (name, i))
            .collect::<BTreeMap<_, _>>();
        let mut positions = Self::default();
        for (index, parameter) in parameters.iter().enumerate() {
            match parameter.click_type() {
                ClickType::Integer => positions.exact.push(index),
                ClickType::Parameter(name) if let Some(&binder) = indices.get(name) => {
                    positions.generic.push((index, binder))
                }
                ClickType::Algebraic(container)
                    if positions.element.is_none()
                        && let [element @ ClickType::Parameter(_)] = container.arguments()
                        && Some(element) == result =>
                {
                    positions.element = Some((index, container.name.clone()));
                }
                _ => {}
            }
        }
        if let Some(ClickType::Parameter(name)) = result {
            positions.result = indices.get(name).copied();
        }
        positions.finish(binders.len(), parameters.len())
    }

    fn finish(mut self, types: usize, values: usize) -> Option<Self> {
        self.arity = (types, values);
        (!self.exact.is_empty() || !self.generic.is_empty() || self.result.is_some())
            .then_some(self)
    }
}

/// Only direct formals put an integer context on a call's arguments.
/// A unary application can also determine the result's type.
pub(in crate::surface) fn written_signature_positions(
    tokens: &[Token],
    start: usize,
) -> Option<SignaturePositions> {
    let open = start
        + tokens
            .get(start..)?
            .iter()
            .position(|token| *token == Token::LParen)?;
    let mut binders = BTreeMap::new();
    for i in start..open {
        if matches!(tokens[i], Token::LessThan | Token::Comma)
            && let Some(Token::Ident(name)) = tokens.get(i + 1)
        {
            binders.insert(name, (binders.len(), None));
        }
    }
    let mut depth = 0usize;
    let mut index_in_list = 0usize;
    let mut parameter_start = Some(open + 1);
    let mut positions = SignaturePositions::default();
    for index in open + 1..tokens.len() {
        let token = &tokens[index];
        if parameter_start == Some(index) && *token != Token::RParen {
            if matches!(token, Token::Ident(_))
                && tokens.get(index + 1) == Some(&Token::Colon)
                && let Some(Token::Ident(name)) = tokens.get(index + 2)
            {
                match &tokens[index + 3..] {
                    [Token::Comma | Token::RParen, ..] => {
                        if name == "Integer" {
                            positions.exact.push(index_in_list);
                        } else if let Some(&(binder, _)) = binders.get(name) {
                            positions.generic.push((index_in_list, binder));
                        }
                    }
                    [
                        Token::LessThan,
                        Token::Ident(parameter),
                        Token::GreaterThan,
                        Token::Comma | Token::RParen,
                        ..,
                    ] if let Some((_, element)) = binders.get_mut(parameter) => {
                        element.get_or_insert((index_in_list, name));
                    }
                    _ => {}
                }
            }
            index_in_list += 1;
        }
        match token {
            Token::LParen | Token::LBracket | Token::LessThan => depth += 1,
            Token::RParen if depth == 0 => {
                if let Some([Token::Arrow, Token::Ident(name)]) = tokens.get(index + 1..index + 3)
                    && tokens.get(index + 3) != Some(&Token::Star)
                    && let Some(&(binder, element)) = binders.get(name)
                {
                    positions.result = Some(binder);
                    positions.element = element.map(|(index, name)| (index, name.clone()));
                }
                break;
            }
            Token::RParen | Token::RBracket | Token::GreaterThan => depth = depth.saturating_sub(1),
            // `List<Box<T>>` closes two argument lists.
            Token::ShiftRight => depth = depth.saturating_sub(2),
            Token::Comma if depth == 0 => parameter_start = Some(index + 1),
            _ => {}
        }
    }
    positions.finish(binders.len(), index_in_list)
}

impl Parser {
    fn signature_positions_of(&self, name: &str) -> Option<&SignaturePositions> {
        self.signature_positions
            .get(name)
            .or_else(|| names::library_signature_positions().get(name))
    }

    /// A Rust match arm needs the program carrier of the scrutinee before
    /// parsing dereferences of its payload. A result declared as `T` can
    /// take its type from the written argument or a formal `K<T>`. Leave
    /// ambiguous carriers and general unification to declaration expansion.
    pub(super) fn rust_call_value_type(
        &self,
        name: &str,
        arguments: &CallArguments,
    ) -> Option<InterfaceType> {
        let signature = self.signature_positions_of(name)?;
        let result = signature.result?;
        if arguments.len() != signature.arity.1 {
            return None;
        }
        crate::instrumentation::record_deterministic_work(1);
        if arguments.types.is_empty() {
            let (position, constructor) = signature.element.as_ref()?;
            let InterfaceType::Parameter(actual) =
                self.contract_place_type(arguments.get(*position)?)?
            else {
                return None;
            };
            if actual.algebraic_type().name() != constructor {
                return None;
            }
            return self
                .rust_element_types
                .get(&actual)
                .copied()
                .map(InterfaceType::Parameter);
        }
        if arguments.types.len() != signature.arity.0 {
            return None;
        }
        let ClickType::Algebraic(application) = arguments.types.get(result)? else {
            return None;
        };
        self.rust_load_types
            .get(application)
            .copied()
            .flatten()
            .map(InterfaceType::Parameter)
    }

    /// Read each written argument in the same context as a typed binding.
    /// Independent arguments keep their own type for the unification check.
    pub(super) fn observe_integer_arguments(
        &self,
        name: &str,
        types: Box<[ClickType]>,
        mut arguments: Vec<SyntaxTerm>,
    ) -> Result<CallArguments, ClickError> {
        let positions = self.signature_positions_of(name);
        let exact = if crate::surface::integer_truncation::is_integer_truncation(name) {
            &[0, 1][..]
        } else if let Some(positions) = positions {
            positions.exact.as_slice()
        } else {
            return Ok(CallArguments::typed(types, arguments));
        };
        let mut inferred = Vec::new();
        for &position in exact {
            if let Some(argument) = arguments.get_mut(position)
                && integer_inference::contextual(argument)
            {
                // Retain the domain until local names and imported calls
                // have been resolved, just as for an explicit Integer let.
                let written = std::mem::replace(argument, SyntaxTerm::ResourceWildcard);
                *argument = self.integer_type_context(written, ClickType::Integer)?;
                inferred.push(position);
            }
        }
        // Declaration expansion reports arity before any argument can
        // be checked against a wrongly selected parameter.
        if !types.is_empty()
            && let Some(positions) = positions
            && positions.arity == (types.len(), arguments.len())
        {
            for &(position, binder) in &positions.generic {
                let (Some(argument), Some(ty)) = (arguments.get_mut(position), types.get(binder))
                else {
                    continue;
                };
                if (ty == &ClickType::Integer
                    || matches!(ty, ClickType::Program(t) if integer_conversions::machine_integer_source_type(*t)))
                    && (integer_inference::is_bare_numeral(argument)
                        || has_narrow_arithmetic_spine(argument)
                        || matches!(
                            argument,
                            SyntaxTerm::If { .. }
                                | SyntaxTerm::AlgebraicMatch { .. }
                                | SyntaxTerm::Let { .. }
                                | SyntaxTerm::Old(_)
                                | SyntaxTerm::At { .. }
                        ))
                {
                    let written = std::mem::replace(argument, SyntaxTerm::ResourceWildcard);
                    *argument = self.integer_type_context(written, ty.clone())?;
                    if ty == &ClickType::Integer {
                        inferred.push(position);
                    }
                }
            }
        }
        inferred.sort_unstable();
        Ok(CallArguments::typed(types, arguments).with_integer_positions(inferred))
    }

    /// The arguments of a datatype constructor, each one for an `Integer`
    /// field read at an Integer position.
    pub(super) fn observe_integer_fields(
        &self,
        type_name: &str,
        variant: &str,
        mut arguments: Vec<SyntaxTerm>,
    ) -> Vec<SyntaxTerm> {
        let Some(fields) = self
            .algebraic_variant_fields
            .get(&(type_name.to_string(), variant.to_string()))
        else {
            return arguments;
        };
        for (argument, field) in arguments.iter_mut().zip(fields) {
            if *field == AlgebraicFieldType::Integer {
                let written = std::mem::replace(argument, SyntaxTerm::ResourceWildcard);
                *argument = self.at_integer_position(written);
            }
        }
        arguments
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn integer_parameters(source: &str) -> Option<Vec<usize>> {
        let (tokens, _) = tokenizer::tokenize(source, None).expect("tokenize");
        written_signature_positions(&tokens, 0).map(|parameters| parameters.exact)
    }

    #[test]
    fn machine_context_prints_once_across_branches_and_state_selectors() {
        let _session = crate::kernel::VerificationSession::enter();
        let expression = |source: &str| {
            Parser::new(source)
                .unwrap()
                .parse_contract_expression()
                .unwrap()
        };
        for source in [
            "(x + y : uint8)",
            "(x - (y + z) : uint8)",
            "(if x == y { x + y } else { y } : uint8)",
            "(old(x + y) : uint8)",
            "(let a: uint8 = x; a + y : uint8)",
            "(x + (if x == y { x + y } else { y }) : uint8)",
            "(old(if x == y { x + y } else { y }) : uint8)",
            "(let a: uint8 = x; if a == y { a + y } else { y } : uint8)",
            "((if x == y { x + y } else { y }) ^ z : uint8)",
        ] {
            let written = expression(source);
            let printed = diagnostics::describe_contract_expression(&written);
            assert_eq!(
                printed.matches(": uint8)").count(),
                1,
                "{source} -> {printed}"
            );
            assert_eq!(expression(&printed), written, "{source} -> {printed}");
        }
        for binding in [
            "(let byte: uint8 = x + y; byte)",
            "(let n: Integer = 1 + 2; n)",
        ] {
            assert_eq!(
                diagnostics::describe_contract_expression(&expression(binding)),
                binding
            );
        }
        let add = "(x + y : uint8)";
        assert_eq!(
            diagnostics::describe_contract_expression(&expression(add)),
            add
        );
    }

    #[test]
    fn typed_binding_and_inline_calculation_prepare_identical_operands() {
        let _session = crate::kernel::VerificationSession::enter();
        for (ty, calculation) in [
            ("Integer", "x + 1"),
            ("Integer", "let y: uint32 = x; y + 1"),
            ("int8", "-128"),
            ("int8", "-128 + 1"),
            ("uint16", "65535 * 2"),
            ("int32", "2147483647 + 1 - 1"),
            ("uint32", "2147483647 + 1"),
            ("uint32", "pass(x) + 1"),
            ("uint32", "let y: uint32 = x; y + 1"),
            ("uint32", "if x == y { x + 1 } else { y }"),
            ("uint64", "old(x + 1)"),
            ("uint64", "(x + 1 : uint32) as uint64"),
            ("int64", "-9223372036854775808 + 1"),
            ("uint64", "18446744073709551615 + 1"),
        ] {
            let binding = Parser::new(&format!("let s: {ty} = {calculation};"))
                .unwrap()
                .parse_contract_let_binding()
                .unwrap();
            let ContractLetBindingKind::Value(value) = binding.kind else {
                unreachable!()
            };
            let inline = Parser::new(&format!("({calculation} : {ty})"))
                .unwrap()
                .parse_contract_expression()
                .unwrap();
            assert_eq!(value, inline, "{ty} = {calculation}");
            let extracted = Parser::new(&format!("let s = ({calculation} : {ty});"))
                .unwrap()
                .parse_contract_let_binding()
                .unwrap();
            assert_eq!(
                extracted.click_type, binding.click_type,
                "{ty} = {calculation}"
            );
            let ContractLetBindingKind::Value(extracted) = extracted.kind else {
                unreachable!()
            };
            assert_eq!(value, extracted, "{ty} = {calculation}");
        }
    }

    #[test]
    fn a_pointer_distance_leaves_the_offset_alone_and_types_the_outer_sum() {
        let _session = crate::kernel::VerificationSession::enter();
        let parse = |input: &str| {
            let mut parser = Parser::new(input).unwrap();
            let pointer = ClickType::Program(InterfaceType::UInt8.ptr());
            for name in ["p", "e"] {
                parser.bind_let_operand(name, Some(&pointer), None);
            }
            parser.parse_contract_expression().unwrap()
        };
        let SyntaxTerm::MachineContext(_, value) = parse("((e + (i + 1)) - p + 1 : int64)") else {
            unreachable!()
        };
        let SyntaxTerm::Add(distance, one) = *value else {
            unreachable!()
        };
        assert_eq!(*distance, parse("(e + (i + 1)) - p"));
        assert_eq!(*one, parse("1i64"));
    }

    #[test]
    fn machine_context_rejects_invalid_types_and_literals_before_evaluation() {
        let _session = crate::kernel::VerificationSession::enter();
        for (source, kind, message) in [
            ("(1 : any)", ClickErrorKind::Type, "machine integer type"),
            ("(-1 : uint32)", ClickErrorKind::Type, "`-1`"),
            ("(-129 : int8)", ClickErrorKind::Type, "`-129`"),
            ("(x + 65536 : uint16)", ClickErrorKind::Type, "`65536`"),
            ("(x * y : int128)", ClickErrorKind::Unsupported, "int128"),
        ] {
            let error = Parser::new(source)
                .unwrap()
                .parse_contract_expression()
                .unwrap_err();
            assert_eq!(error.kind(), kind, "{source}: {error}");
            assert!(error.message().contains(message), "{source}: {error}");
        }
    }

    #[test]
    fn a_typed_let_literal_out_of_range_names_the_source_type() {
        let source = "verifying \"a.rs\";\n\
                      theorem t() {\n\
                      let b: u8 = 256;\n\
                      ensures to_integer(b) == 0;\n\
                      }\n";
        let error = parse(source).expect_err("256 is not a u8").to_string();
        assert!(
            error.contains("`let b: u8` cannot hold 256; a `u8` lies in 0..=255"),
            "{error}"
        );
        let error = parse("theorem bytes() { let byte: char = 300; ensures byte == 0; }")
            .expect_err("300 is outside either plain char range");
        assert!(
            error.message().contains("`let byte: char` cannot hold 300"),
            "{error}"
        );
    }

    #[test]
    fn an_imported_projection_keeps_the_same_argument_and_result_positions() {
        let source = "function select<A, T>(n: Integer, a: A, x: Envelope<T>) -> T {
            match x { Envelope::Only(t) => t }
        }";
        let (tokens, _) = tokenizer::tokenize(source, None).unwrap();
        let written = written_signature_positions(&tokens, 0).unwrap();
        let file =
            parse_file_items(&format!("spec enum Envelope<T> {{ Only(T), }}\n{source}")).unwrap();
        let f = &file.click_function_definitions()[0];
        let imported = SignaturePositions::imported(
            f.type_parameters(),
            f.parameters(),
            Some(f.return_type()),
        )
        .unwrap();
        for signature in [written, imported] {
            assert_eq!(signature.exact, [0]);
            assert_eq!(signature.generic, [(1, 0)]);
            assert_eq!(signature.result, Some(1));
            assert_eq!(signature.element, Some((2, "Envelope".into())));
        }
        let (tokens, _) =
            tokenizer::tokenize("function other<A, T>(x: Envelope<A>) -> T", None).unwrap();
        assert!(
            written_signature_positions(&tokens, 0)
                .unwrap()
                .element
                .is_none()
        );
    }

    #[test]
    fn written_integer_parameters_count_top_level_parameters_only() {
        assert_eq!(
            integer_parameters("function f(a: int32, n: Integer) -> Integer"),
            Some(vec![1])
        );
        // Commas and `>>` inside a parameter's type arguments do not start a
        // parameter.
        assert_eq!(
            integer_parameters("theorem t(xs: Map<Box<T>, List<U>>, n: Integer, m: Integer)"),
            Some(vec![1, 2])
        );
        assert_eq!(integer_parameters("function g(x: int32) -> Integer"), None);
        assert_eq!(
            integer_parameters("function h(xs: List<Integer>) -> Integer"),
            None
        );
    }
}
