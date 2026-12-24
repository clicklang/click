//! Type observations do not evaluate operands. A package observes the
//! same static type, then checks its value as an ordinary field of that type.
use super::*;

impl Elaborator<'_> {
    /// A proof body may contain terms outside the signature validation
    /// pass. Check their free names, calls and bounds before erasing the
    /// syntax. In particular a cast only establishes the result type.
    pub(super) fn checked_query_type(
        &self,
        expression: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        let checked = crate::surface::validation::validate_query(
            expression,
            self.definitions,
            |name| {
                name.written()
                    .and_then(|name| self.contract_result_type(name, typing))
                    .or_else(|| typing.binding_click_type(name))
                    .or_else(|| typing.algebraic_binding_click_type(name))
                    .or_else(|| typing.program_binding_click_type(name))
                    .or_else(|| {
                        self.declarations
                            .click_parameter_types
                            .get(name.written()?)
                            .cloned()
                    })
                    .or_else(|| {
                        typing
                            .is_integer_binding(name)
                            .then_some(ClickType::Integer)
                    })
                    .or_else(|| {
                        self.program_name_type(name, typing)
                            .map(InterfaceType::from)
                            .map(ClickType::Program)
                    })
            },
            |name| self.qualified_program_type(name, typing),
        )?;
        Ok(self.infer_value_type(expression, typing)?.or(checked))
    }

    /// A static observation has no expected type. Use declared names,
    /// integer promotions and the usual call inference rules. In particular
    /// looking through an index or a typed read never evaluates the operand.
    pub(super) fn infer_value_type(
        &self,
        operand: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        if let SyntaxTerm::MachineContext(ty, _) = operand {
            return Ok(Some(machine_context::rigid_type(*ty)));
        }
        integer_inference::infer(operand, integer_inference::Context::Value, &|leaf| {
            self.observed_leaf_type(leaf, typing)
        })
    }

    /// The body of a let sees the same local type in a static query,
    /// an evaluated package and a calculation. Infer the initializer in
    /// its original scope, before shadowing any name.
    pub(super) fn let_binding_type(
        &self,
        declared: Option<&ClickType>,
        value: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        match declared {
            Some(ty) => Ok(Some(ty.clone())),
            None => self.infer_value_type(value, typing),
        }
    }

    fn observed_leaf_type(
        &self,
        operand: &SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<Option<ClickType>, String> {
        match operand {
            // A binder introduces a new scope, not a result type. In
            // particular, the body can promote a narrow bound variable.
            SyntaxTerm::Let {
                name,
                click_type,
                value,
                body,
            } => {
                let declared = self.let_binding_type(click_type.as_ref(), value, typing)?;
                return self.infer_value_type(body, &typing.with_local_type(name, declared));
            }
            // A proof can name an expression call directly, including
            // one used as a variadic argument. Reuse the selector's
            // declared or recorded type. No proof fact or memory read is
            // needed to type the result.
            SyntaxTerm::RegionResult(_)
            | SyntaxTerm::RegionParameter { .. }
            | SyntaxTerm::RegionAllocation(_) => {
                return match self.native_surface_term(operand.clone(), typing) {
                    SurfaceTerm::RegionResult { ty, .. }
                    | SurfaceTerm::RegionParameter { ty, .. }
                    | SurfaceTerm::RegionAllocation { ty, .. } => {
                        Ok(Some(ClickType::Program(InterfaceType::from(ty))))
                    }
                    SurfaceTerm::Refused { message } => Err(message),
                    _ => Ok(None),
                };
            }
            SyntaxTerm::CUnary {
                op: CUnaryOp::Load,
                operand: pointer,
            } => {
                return Ok(self
                    .contract_pointer_element_type(pointer, typing)
                    .map(InterfaceType::from)
                    .map(ClickType::Program));
            }
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) => {
                return Ok(self
                    .program_expression_array_element_type(pointer, typing)
                    .map(InterfaceType::from)
                    .map(ClickType::Program));
            }
            _ => {}
        }
        if let Some(ty) = self
            .infer_leaf_type(operand, typing)?
            .or_else(|| self.contract_expression_click_type(operand, typing))
        {
            return Ok(Some(ty));
        }
        if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = operand {
            return Ok(self
                .program_name_type(name.clone(), typing)
                .map(InterfaceType::from)
                .map(ClickType::Program));
        }
        Ok(None)
    }

    /// Resolve the static key before elaborating a field, as for a
    /// constructor. Neither the expected result nor path facts choose T.
    pub(super) fn package_surface_term(
        &self,
        form: crate::surface::PackageForm,
        operand: SyntaxTerm,
        typing: &TypingEnvironment<'_>,
    ) -> Result<SurfaceTerm, String> {
        use crate::kernel::PackageOperation as Op;
        use crate::surface::{PackageForm, SurfaceField};
        let observation = |ty: &ClickType| {
            generics::check_packable(
                ty,
                self.definitions.functions.datatypes()?,
                self.definitions.type_bounds,
            )?;
            let key = super::click_type_to_algebraic_value_type(ty)?;
            let declarations = self.definitions.functions.datatypes()?;
            declarations.check_quotation(&key)?;
            declarations.instantiate("Option", &[key])
        };
        let (algebraic_type, operation, field) = match form {
            PackageForm::Pack => {
                let ty = self
                    .infer_value_type(&operand, typing)?
                    .ok_or_else(|| "cannot infer the payload type of `pack`".to_owned())?;
                let option = observation(&ty)?;
                let field = match &option.arguments()[0] {
                    AlgebraicValueType::Integer => {
                        SurfaceField::Integer(self.integer_surface_term(operand, typing))
                    }
                    AlgebraicValueType::Application(_) | AlgebraicValueType::Parameter(_) => {
                        SurfaceField::Algebraic(self.algebraic_surface_term(operand, typing))
                    }
                    key @ (AlgebraicValueType::Program(_)
                    | AlgebraicValueType::ObjectPointer(..)) => SurfaceField::Program(
                        self.program_field(&operand, key, typing)
                            .ok_or_else(|| "expected a first-order value in `pack`".to_owned())?,
                    ),
                };
                (AlgebraicType::any(), Op::Pack(option), field)
            }
            PackageForm::Tag | PackageForm::Project(_) => {
                let actual = self.infer_value_type(&operand, typing)?;
                if actual
                    != Some(ClickType::Algebraic(AlgebraicTypeApplication::concrete(
                        "any",
                    )))
                {
                    return Err(
                        "expected an any package as the operand of a typed match or `tag`".into(),
                    );
                }
                let field = SurfaceField::Algebraic(self.algebraic_surface_term(operand, typing));
                match form {
                    PackageForm::Project(target) => (observation(&target)?, Op::Project, field),
                    _ => (AlgebraicType::type_value(), Op::Tag, field),
                }
            }
        };
        Ok(SurfaceTerm::Package {
            operation,
            algebraic_type,
            operand: Box::new(field),
        })
    }
}
