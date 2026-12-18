//! A choice has one type, selected by its arms after the caller has
//! applied the source language's conversions. Selecting an arm is a
//! reduction on a well-formed choice, even for a literal guard.
use super::*;

impl KernelTerm {
    fn conditional_type([guard, yes, no]: &[Self; 3]) -> Result<KernelType, &'static str> {
        if guard.ty() != &KernelType::Bool {
            return Err("conditional guard must be a logical Bool");
        }
        if yes.ty() != no.ty() {
            return Err("conditional else arm must have the type of the then arm");
        }
        if !yes.ty().is_term_result() {
            return Err("conditional arms must be values");
        }
        Ok(yes.ty().clone())
    }

    /// Preserve the exact three operands during import or an exact rewrite.
    pub fn written_conditional(arguments: [Self; 3]) -> Result<Self, &'static str> {
        let ty = Self::conditional_type(&arguments)?;
        Ok(Self::typed_choice(ty, arguments))
    }

    fn typed_choice(ty: KernelType, arguments: [Self; 3]) -> Self {
        // A program parameter is a typed slot for a logical value. Move
        // the slot outside the choice so consumers can use the underlying
        // algebraic conditional without exporting or choosing an arm.
        let [guard, yes, no] = &arguments;
        if let KernelTermNode::ProgramParameter { operand: a } = yes.node()
            && let KernelTermNode::ProgramParameter { operand: b } = no.node()
        {
            return Self::program_parameter(Self::intern(
                a.ty().clone(),
                KernelTermNode::If {
                    arguments: [guard.clone(), a.clone(), b.clone()],
                },
            ));
        }
        Self::intern(ty, KernelTermNode::If { arguments })
    }

    /// Apply the result domain's reductions after forming the choice.
    pub fn conditional(arguments: [Self; 3]) -> Result<Self, &'static str> {
        Self::conditional_preserving(arguments, false)
    }

    /// Rewrites that require explicit branch structure can retain equal
    /// arms. Pointer choices use complete producer identity throughout.
    pub(in crate::kernel) fn conditional_preserving(
        arguments: [Self; 3],
        preserve_equal_arms: bool,
    ) -> Result<Self, &'static str> {
        let ty = Self::conditional_type(&arguments)?;
        let [guard, yes, no] = arguments;
        if let KernelTermNode::BoolLiteral(value) = guard.node() {
            return Ok(if *value { yes } else { no });
        }
        if !preserve_equal_arms {
            let same = match &ty {
                KernelType::Bool => {
                    BooleanOperandView::Shared(&yes).syntax_equal(BooleanOperandView::Shared(&no))
                }
                KernelType::Integer => yes.integer_native_syntax_equal(&no),
                KernelType::Algebraic(_) => yes.algebraic_syntax_equal(&no),
                KernelType::Program(program)
                    if MachineIntegerType::from_program_type(*program).is_some() =>
                {
                    crate::kernel::shared_machine_syntax_equal(&yes, &no)
                }
                _ => yes == no,
            };
            if same {
                return Ok(yes);
            }
        }
        if ty == KernelType::Bool {
            return Ok(Self::boolean_choice([guard, yes, no]));
        }
        Ok(Self::typed_choice(ty, [guard, yes, no]))
    }

    pub(crate) fn integer_if_raw(arguments: [Self; 3]) -> Self {
        assert_eq!(arguments[1].ty(), &KernelType::Integer);
        Self::written_conditional(arguments).expect("Integer conditional operands")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn formation_precedes_selection_and_equal_arm_reduction() {
        let _session = crate::kernel::VerificationSession::enter();
        let value = KernelTerm::int32_literal(1);
        let boolean = KernelTerm::boolean_literal(true);
        let stored = KernelTerm::variable(KernelType::Program(ProgramType::Bool), Variable(913));
        let unsigned = value.with_machine_observation_type(MachineIntegerType::UInt32);
        for args in [
            [value.clone(), value.clone(), value.clone()],
            [stored.clone(), value.clone(), value.clone()],
            [boolean.clone(), boolean.clone(), stored],
            [boolean.clone(), value.clone(), unsigned],
            [
                KernelTerm::boolean_literal(false),
                boolean.clone(),
                value.clone(),
            ],
        ] {
            assert!(KernelTerm::written_conditional(args.clone()).is_err());
            assert!(KernelTerm::conditional(args).is_err());
        }
        let args = [boolean, value.clone(), KernelTerm::int32_literal(2)];
        let written = KernelTerm::written_conditional(args.clone()).unwrap();
        assert!(matches!(written.node(), KernelTermNode::If { arguments } if *arguments == args));
        assert_eq!(written.ty(), value.ty());
        assert_eq!(KernelTerm::conditional(args), Ok(value));
    }
}
