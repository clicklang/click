//! Logical constructors retain children and apply only the native root rules.
use super::*;

impl KernelTermImport {
    pub(in crate::kernel) fn stored_condition(
        &mut self,
        condition: &StoredConditionTerm,
    ) -> KernelTerm {
        condition.kernel_operand()
    }
}

impl KernelTerm {
    /// Read a program byte as a logical condition. A cast keeps its source
    /// condition, while a raw byte is true for every nonzero pattern.
    pub(in crate::kernel) fn bool_word_truth(&self) -> Self {
        if let KernelTermNode::BoolCast { operand, .. } = self.node() {
            return operand.clone();
        }
        let byte = MachineIntegerType::UInt8;
        if let Some(value) = self
            .machine_literal()
            .and_then(|literal| literal.constant_at(byte))
        {
            return Self::boolean_literal(value.bits() != 0);
        }
        Self::nonzero_byte(self.with_machine_observation_type(byte))
    }

    pub(in crate::kernel) fn nonzero_byte(word: Self) -> Self {
        let byte = MachineIntegerType::UInt8;
        let zero =
            KernelMachineLiteral::constant_term(MachineIntegerConstant::from_term_bits(byte, 0));
        let equal = KernelTerm::boolean_comparison_raw(byte, CompareRelation::Equal, [word, zero]);
        KernelTerm::boolean_if_raw([
            equal,
            KernelTerm::boolean_literal(false),
            KernelTerm::boolean_literal(true),
        ])
    }

    pub fn boolean_literal(value: bool) -> Self {
        // These two closed roots contain no declaration or session data.
        static LITERALS: [OnceLock<KernelTerm>; 2] = [const { OnceLock::new() }; 2];
        LITERALS[usize::from(value)]
            .get_or_init(|| Self::intern_node(KernelType::Bool, KernelTermNode::BoolLiteral(value)))
            .clone()
    }

    pub fn boolean_if(arguments: [Self; 3]) -> Self {
        assert_eq!(arguments[1].ty(), &KernelType::Bool);
        Self::conditional_preserving(arguments, false).expect("Boolean conditional operands")
    }

    pub(in crate::kernel) fn boolean_if_preserving_equal_arms(arguments: [Self; 3]) -> Self {
        assert_eq!(arguments[1].ty(), &KernelType::Bool);
        Self::conditional_preserving(arguments, true).expect("Boolean conditional operands")
    }

    pub(in crate::kernel::primitives::kernel_term) fn boolean_choice(
        [guard, yes, no]: [Self; 3],
    ) -> Self {
        let view = BooleanOperandView::Shared;
        match (view(&yes).constant(), view(&no).constant()) {
            (Some(true), Some(false)) => guard,
            // The complements of IEEE equality and inequality preserve
            // their NaN behavior. Order comparisons must keep the negation.
            (Some(false), Some(true))
                if let KernelTermNode::FloatCompare {
                    format,
                    operator: operator @ (ComparisonOperator::Equal | ComparisonOperator::NotEqual),
                    arguments,
                } = guard.node() =>
            {
                let opposite = match operator {
                    ComparisonOperator::Equal => ComparisonOperator::NotEqual,
                    _ => ComparisonOperator::Equal,
                };
                Self::float_compare(*format, opposite, arguments.clone())
                    .expect("existing floating-point operands")
            }
            _ => Self::intern(
                KernelType::Bool,
                KernelTermNode::If {
                    arguments: [guard, yes, no],
                },
            ),
        }
    }

    fn form_boolean_equality(arguments: [Self; 2], reduce: bool) -> Result<Self, &'static str> {
        let [left, right] = &arguments;
        if left.ty() != &KernelType::Bool || right.ty() != &KernelType::Bool {
            return Err("Boolean equality requires two logical Bool operands");
        }
        if reduce
            && BooleanOperandView::Shared(left).syntax_equal(BooleanOperandView::Shared(right))
        {
            return Ok(Self::boolean_literal(true));
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::BoolEqual { arguments },
        ))
    }

    pub fn boolean_equal(arguments: [Self; 2]) -> Self {
        Self::form_boolean_equality(arguments, true).expect("Boolean equality operands")
    }

    pub fn boolean_equal_raw(arguments: [Self; 2]) -> Self {
        Self::form_boolean_equality(arguments, false).expect("Boolean equality operands")
    }

    pub fn boolean_cast(destination: MachineIntegerType, operand: Self) -> Self {
        if let Some(value) = BooleanOperandView::Shared(&operand).constant() {
            KernelMachineLiteral::constant_term(MachineIntegerConstant::from_term_bits(
                destination,
                u128::from(value),
            ))
        } else {
            Self::bool_cast(destination, operand).expect("Boolean conversion")
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boolean_equality_checks_both_operands_before_reflexivity() {
        let _session = crate::kernel::VerificationSession::enter();
        let word = KernelTerm::machine_word(MachineIntegerType::UInt8, 1);
        let yes = KernelTerm::boolean_literal(true);
        for pair in [
            [word.clone(), word.clone()],
            [word.clone(), yes.clone()],
            [yes, word],
        ] {
            assert!(KernelTerm::form_boolean_equality(pair.clone(), false).is_err());
            assert!(KernelTerm::form_boolean_equality(pair, true).is_err());
        }
    }

    #[test]
    fn bool_word_truth_folds_byte_literals_and_preserves_symbolic_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let byte = MachineIntegerType::UInt8;
        let exports = KernelTermExport::machine_export_count();
        for bits in [0, 1, 255] {
            let root = KernelTerm::machine_word(byte, bits);
            assert_eq!(
                root.bool_word_truth(),
                KernelTerm::boolean_literal(bits != 0)
            );
        }
        let variable = Variable(999421);
        let word = crate::kernel::test_terms::machine_variable(byte, variable);
        let test = word.bool_word_truth();
        assert_eq!(test, KernelTerm::nonzero_byte(word.clone()));
        let guard = StoredConditionTerm::variable(variable).kernel_operand();
        let cast = KernelTerm::boolean_cast(MachineIntegerType::Int64, guard.clone());
        assert_eq!(cast.bool_word_truth(), guard);
        assert!(!word.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn boolean_cast_observation_preserves_native_argument_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        // Two producers of one logical pointer: distinct handles.
        let pointer = || {
            Pointer::new(
                Address::symbolic(Variable(999450)),
                ProgramType::Int32Pointer,
            )
        };
        let roots = [pointer(), pointer()].map(|pointer| {
            let application = SharedPureApplication::intern(
                "cast_bool_identity".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))],
            );
            KernelTerm::boolean_cast(
                MachineIntegerType::Int32,
                KernelTermImport::default().boolean_call(&application),
            )
        });
        assert_ne!(roots[0], roots[1]);
        let observations = roots.map(|root| {
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap()
        });
        assert_eq!(observations[0], observations[1]);
    }
    #[test]
    fn boolean_composition_matches_native_root_reductions() {
        let _session = crate::kernel::VerificationSession::enter();
        let no = KernelTerm::boolean_literal(false);
        let yes = KernelTerm::boolean_literal(true);
        let variable = KernelTerm::variable(KernelType::Bool, Variable(999420));
        let call = KernelTerm::fixture_call(KernelType::Bool, "bool_composed".into(), vec![]);
        let roots = [no.clone(), yes.clone(), variable, call.clone()];
        for guard in &roots {
            for left in &roots {
                let pair = [guard.clone(), left.clone()];
                let expected = if guard == left {
                    yes.clone()
                } else {
                    KernelTerm::boolean_equal_raw(pair.clone())
                };
                assert_eq!(KernelTerm::boolean_equal(pair), expected);
                for right in &roots {
                    let args = [guard.clone(), left.clone(), right.clone()];
                    let expected = if guard == &yes {
                        left.clone()
                    } else if guard == &no {
                        right.clone()
                    } else if left == right {
                        left.clone()
                    } else if left == &yes && right == &no {
                        guard.clone()
                    } else {
                        KernelTerm::boolean_if_raw(args.clone())
                    };
                    assert_eq!(KernelTerm::boolean_if(args), expected);
                }
            }
        }
        for format in crate::kernel::machine_integer::FORMATS {
            let cast = KernelTerm::boolean_cast(format, call.clone());
            assert!(
                matches!(cast.node(), KernelTermNode::BoolCast { operand, .. } if operand == &call)
            );
            let exports = KernelTermExport::machine_export_count();
            for (index, value) in roots[..3].iter().enumerate() {
                let root = KernelTerm::boolean_cast(format, value.clone());
                assert!(root.is_shared_machine_operand());
                let view = MachineOperandView::Shared(&root);
                if index < 2 {
                    assert_eq!(view.written_literal_bits(), Some((format, index as u128)));
                    assert!(view.boolean_conversion().is_none());
                } else {
                    assert_eq!(
                        view.boolean_conversion(),
                        Some((
                            format,
                            StoredConditionTerm::from_root(value.clone()).unwrap()
                        ))
                    );
                    assert!(view.written_literal_bits().is_none());
                }
                assert!(!root.has_exported_machine_leaf());
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}
#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/boolean/composition.rs");
}
