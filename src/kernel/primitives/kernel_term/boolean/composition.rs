//! Logical constructors retain children and apply only the native root rules.
use super::*;

impl KernelTermImport {
    pub(in crate::kernel) fn stored_condition(
        &mut self,
        condition: &StoredConditionTerm,
    ) -> KernelTerm {
        condition.kernel_operand()
    }

    /// Logical truth of a C Bool carrier. Only an unsigned byte literal
    /// folds here. Every other plain word keeps the written byte test.
    pub(crate) fn truth_of_bool_word(&mut self, word: &OldMachineTerm) -> KernelTerm {
        let byte = MachineIntegerType::UInt8;
        if let Some(condition) = word.bool_cast_operand() {
            return self.stored_condition(condition);
        }
        if let Some(value) = MachineOperandView::from(word).constant_at(byte) {
            return KernelTerm::boolean_literal(value.bits() != 0);
        }
        KernelTerm::nonzero_byte(self.machine(byte, word))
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
        let zero = KernelMachineLiteral::constant_term(MachineIntegerConstant::from_term_bits(
            byte.format(),
            0,
        ));
        let equal = KernelTerm::boolean_comparison_raw(byte, CompareRelation::Equal, [word, zero]);
        KernelTerm::boolean_if_raw([
            equal,
            KernelTerm::boolean_literal(false),
            KernelTerm::boolean_literal(true),
        ])
    }

    pub(crate) fn boolean_literal(value: bool) -> Self {
        // These two closed roots contain no declaration or session data.
        static LITERALS: [OnceLock<KernelTerm>; 2] = [const { OnceLock::new() }; 2];
        LITERALS[usize::from(value)]
            .get_or_init(|| Self::intern_node(KernelType::Bool, KernelTermNode::BoolLiteral(value)))
            .clone()
    }

    pub(crate) fn boolean_if(arguments: [Self; 3]) -> Self {
        Self::conditional(KernelType::Bool, arguments, false)
    }

    pub(in crate::kernel) fn boolean_if_preserving_equal_arms(arguments: [Self; 3]) -> Self {
        Self::conditional(KernelType::Bool, arguments, true)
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
            _ => Self::boolean_if_raw([guard, yes, no]),
        }
    }
    pub(crate) fn boolean_equal([left, right]: [Self; 2]) -> Self {
        if BooleanOperandView::Shared(&left).syntax_equal(BooleanOperandView::Shared(&right)) {
            Self::boolean_literal(true)
        } else {
            Self::boolean_equal_raw([left, right])
        }
    }
    pub(crate) fn boolean_cast(destination: MachineIntegerType, operand: Self) -> Self {
        if let Some(value) = BooleanOperandView::Shared(&operand).constant() {
            KernelMachineLiteral::constant_term(MachineIntegerConstant::from_term_bits(
                destination.format(),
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
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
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
        let call = KernelTerm::checked_call(KernelType::Bool, "bool_composed".into(), vec![]);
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
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ] {
            let cast = KernelTerm::boolean_cast(format, call.clone());
            assert!(
                matches!(cast.node(), KernelTermNode::BoolCast { operand, .. } if operand == &call)
            );
            for value in &roots[..3] {
                let root = KernelTerm::boolean_cast(format, value.clone());
                assert!(root.is_shared_machine_operand());
                assert_eq!(
                    KernelTermExport::machine(&root).unwrap(),
                    OldMachineTerm::bool_cast_stored(
                        format,
                        StoredConditionTerm::from_root(value.clone()).unwrap()
                    )
                );
            }
        }
    }
}
#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/boolean/composition.rs");
}
