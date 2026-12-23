//! Existing raw-address equality construction over retained address operands.
use super::*;

impl SharedAddress {
    pub(in crate::kernel::primitives) fn equality_value(
        &self,
        other: &Self,
        constant: impl Fn(&SharedAddressOffset) -> Option<i64>,
    ) -> Option<bool> {
        let left = self.atom();
        let right = other.atom();
        if left.proven_distinct(right) {
            // The blocks alone decide only two objects' starts
            // (`Address::addresses_proven_distinct`).
            let at_start = |address: &Self| constant(address.offset()) == Some(0);
            return (at_start(self) && at_start(other) && left.objects_proven_distinct(right))
                .then_some(false);
        }
        if left != right {
            return None;
        }
        // Preserve reflexive comparisons of loaded pointers and slice data as
        // written evidence. The graph can still derive their offset equality.
        self.offset()
            .equality_value(other.offset(), constant)
            .filter(|value| {
                !(*value && matches!(left, AddressBase::Load(_) | AddressBase::SliceData(_)))
            })
    }
}

thread_local! {
    static WRITTEN_ADDRESS_ORDER: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl KernelTerm {
    /// Runs `lower` with address comparisons kept in their written operand
    /// order. A `rewrite` equality's direction is the order its tactic wrote:
    /// `rewrite(parent, n->next)` replaces `parent`, even when `parent` is
    /// null and the comparison would otherwise state null on the right.
    pub fn with_written_address_order<R>(lower: impl FnOnce() -> R) -> R {
        struct Restore(bool);
        impl Drop for Restore {
            fn drop(&mut self) {
                WRITTEN_ADDRESS_ORDER.with(|kept| kept.set(self.0));
            }
        }
        let _restore = Restore(WRITTEN_ADDRESS_ORDER.with(|kept| kept.replace(true)));
        lower()
    }

    pub fn address_equal_raw(arguments: [SharedAddress; 2]) -> Self {
        let block_payloads = arguments.each_ref().map(|a| a.atom().block_payload());
        Self::intern(
            KernelType::Bool,
            KernelTermNode::AddressEqual {
                arguments,
                block_payloads,
            },
        )
    }

    pub(crate) fn address_equal(arguments: [SharedAddress; 2]) -> Self {
        Self::address_equal_with(arguments, SharedAddressOffset::as_const)
    }

    /// A comparison with null states the null operand on the right, in
    /// whichever order its producer wrote it. Lowering a null test, `p == 0`
    /// or `0 == p`, builds that order, so every produced comparison raises
    /// and lowers back to itself. Inside [`Self::with_written_address_order`]
    /// the operands keep the order they were written in.
    pub(in crate::kernel::primitives) fn address_equal_with(
        mut arguments: [SharedAddress; 2],
        constant: impl Fn(&SharedAddressOffset) -> Option<i64>,
    ) -> Self {
        if arguments[0].is_null() && !WRITTEN_ADDRESS_ORDER.with(std::cell::Cell::get) {
            arguments.swap(0, 1);
        }
        let [a, b] = &arguments;
        match a.equality_value(b, constant) {
            Some(value) => Self::boolean_literal(value),
            None => Self::address_equal_raw(arguments),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn pointers() -> Vec<Address> {
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block("raw-pointer", 8),
        );
        let mut values = vec![
            Address::null(),
            Address::symbolic(Variable(999001)),
            Address::new(
                AddressBase::FunctionSymbolic(Variable(999001)),
                AddressOffset::constant(0),
            ),
            Address::new(
                AddressBase::ExternalObject(Variable(999001)),
                AddressOffset::constant(0),
            ),
            crate::kernel::SymbolicMemory::global_pointer("raw-pointer"),
            Address::loaded_value(
                &memory,
                &crate::kernel::SymbolicMemory::global_pointer("raw-pointer"),
            ),
            Address::from_integer_address(crate::kernel::MachineOperandView::Shared(
                &crate::kernel::test_terms::uint64_var(Variable(999002)),
            ))
            .expect("test value reconstructs a numeric address"),
            Address::new(
                AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                    "raw_pointer_call".into(),
                    vec![PureFunctionArgument::from(
                        crate::kernel::test_terms::int32_variable_value(999002),
                    )],
                )),
                AddressOffset::constant(0),
            ),
        ];
        let base = values.clone();
        for pointer in base {
            values.push(pointer.with_offset(AddressOffset::raw_add(
                AddressOffset::constant(0),
                crate::kernel::test_terms::int32_var_offset(Variable(999002), 4),
            )));
        }
        values
    }

    #[test]
    fn raw_pointer_condition_constructors_match_native_blocks_and_offsets() {
        let _session = crate::kernel::VerificationSession::enter();
        let values = pointers();
        for a in &values {
            for b in &values {
                let shared = [a.shared().clone(), b.shared().clone()];
                let expected = StoredConditionTerm::address_equal(&a.clone(), &b.clone());
                let actual = KernelTerm::address_equal(shared);
                assert_eq!(
                    KernelTermExport::stored_condition(&actual).unwrap(),
                    expected
                );
                let raw = StoredConditionTerm::written_address_equal(&a.clone(), &b.clone());
                let root = KernelTermImport::default().stored_condition(&raw);
                assert!(matches!(root.node(), KernelTermNode::AddressEqual { .. }));
                assert_eq!(
                    format!("{:?}", KernelTermExport::stored_condition(&root).unwrap()),
                    format!("{raw:?}")
                );
                assert!(BooleanOperandView::Shared(&root).syntax_equal(raw.operand_view()));
            }
        }
    }

    #[test]
    fn raw_pointer_condition_substitutions_preserve_native_policy() {
        let _session = crate::kernel::VerificationSession::enter();
        let target = Address::new(
            AddressBase::Symbolic(Variable(999010)),
            AddressOffset::raw_add(AddressOffset::constant(1), AddressOffset::constant(2)),
        );
        for pointer in pointers() {
            let source = StoredConditionTerm::written_address_equal(&pointer, &Address::null());
            for nested in [false, true] {
                let wrap = |atom: KernelTerm| {
                    if nested {
                        KernelTerm::boolean_equal_raw([atom, KernelTerm::boolean_literal(false)])
                    } else {
                        atom
                    }
                };
                let root =
                    wrap(KernelTermImport::for_exact_field_inputs().stored_condition(&source));
                let bits = crate::kernel::test_terms::int32_literal(3);
                let expected = crate::kernel::reasoning::substitute_bitvector_variable_in_condition(
                    &source,
                    Variable(999002),
                    &bits,
                );
                let actual =
                    crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
                        &root,
                        Variable(999002),
                        &bits,
                    )
                    .unwrap();
                assert_eq!(
                    super::super::written_substitution_result(&actual),
                    super::super::written_substitution_result(&wrap(
                        KernelTermImport::for_exact_field_inputs().stored_condition(&expected)
                    )),
                    "{source:?}"
                );
                let expected = crate::kernel::reasoning::substitute_pointer_variable_in_proposition(
                    &Proposition::condition_is(source.clone(), true),
                    Variable(999001),
                    &target,
                );
                let Proposition::ConditionIs(expected, true) = expected else {
                    panic!("condition")
                };
                let expected = if nested {
                    // Keep the address comparison in a branch, where pointer substitution
                    // preserves its written predicate even when both addresses coincide.
                    let branch = crate::kernel::StoredConditionTerm::boolean_if_raw(
                        crate::kernel::StoredConditionTerm::variable(Variable(999012)),
                        source.clone(),
                        crate::kernel::StoredConditionTerm::constant(false),
                    );
                    let Proposition::ConditionIs(rewritten, true) =
                        crate::kernel::reasoning::substitute_pointer_variable_in_proposition(
                            &Proposition::condition_is(branch, true),
                            Variable(999001),
                            &target,
                        )
                    else {
                        panic!("the independent guard remains symbolic");
                    };
                    let [_, then_condition, _] = rewritten.producer_view().conditional().unwrap();
                    then_condition.stored_field().kernel_operand()
                } else {
                    expected.kernel_operand()
                };
                let actual =
                    crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
                        &root,
                        Variable(999001),
                        &target,
                    )
                    .unwrap();
                assert_eq!(
                    super::super::written_substitution_result(&actual),
                    super::super::written_substitution_result(&wrap(expected)),
                    "{source:?}"
                );
            }
        }
    }

    #[test]
    fn raw_pointer_condition_observations_use_semantic_call_identity() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        let _session = crate::kernel::VerificationSession::enter();
        let roots = [CScalarClass::Int, CScalarClass::Char].map(|class| {
            let block = AddressBase::PureFunctionApplication(SharedPureApplication::intern(
                "raw_pointer_metadata".into(),
                vec![PureFunctionArgument::from(
                    crate::kernel::test_terms::uint64_value(KernelTerm::numeric_address_term(
                        MachineIntegerType::UInt64,
                        &Address::symbolic(Variable(999020)),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    )),
                )],
            ));
            let source = StoredConditionTerm::written_address_equal(
                &Address::new(block, AddressOffset::constant(0)),
                &Address::null(),
            );
            KernelTermImport::default().stored_condition(&source)
        });
        assert_ne!(roots[0], roots[1]);
        assert!(
            BooleanOperandView::Shared(&roots[0])
                .syntax_equal(BooleanOperandView::Shared(&roots[1]))
        );
        let one = KernelTerm::int32_literal(1);
        let zero = KernelTerm::int32_literal(0);
        let observations = roots.map(|guard| {
            SharedMachineIntegerTerm::observe_shared(
                MachineIntegerType::Int32,
                KernelTerm::machine_if_shared(
                    MachineIntegerType::Int32,
                    [guard, one.clone(), zero.clone()],
                ),
            )
            .unwrap()
        });
        assert_eq!(observations[0], observations[1]);
    }
    #[test]
    fn raw_pointer_conditions_preserve_narrow_load_authority_and_wide_exact_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = crate::kernel::SymbolicMemory::new()
            .with_block("offset-condition", 8)
            .with_block("offset-other", 4);
        let after = before.clone().store(
            crate::kernel::SymbolicMemory::global_pointer("offset-other"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let memory_a = crate::kernel::intern_memory(before);
        let memory_b = crate::kernel::intern_memory(after);
        for wide in [false, true] {
            let condition = |memory| {
                let value = crate::kernel::test_terms::read_root(
                    if wide {
                        crate::kernel::MachineIntegerType::Int64
                    } else {
                        crate::kernel::MachineIntegerType::Int32
                    },
                    memory,
                    Box::new(crate::kernel::SymbolicMemory::global_pointer(
                        "offset-condition",
                    )),
                    if wide {
                        LoadKind::Bits64
                    } else {
                        LoadKind::Int32
                    },
                );
                let offset = if wide {
                    crate::kernel::test_terms::scaled_int64_root(value, 8, false)
                } else {
                    crate::kernel::test_terms::scaled_int32_root(value, 4)
                };
                StoredConditionTerm::written_address_equal(
                    &Address::new(AddressBase::Symbolic(Variable(999030)), offset),
                    &Address::null(),
                )
            };
            let a = condition(ProgramPoint::at(&memory_a));
            let b = condition(ProgramPoint::at(&memory_b));
            let ar = KernelTermImport::default().stored_condition(&a);
            let br = KernelTermImport::default().stored_condition(&b);
            for allowed in [false, true] {
                let loads =
                    |_: crate::kernel::MachineOperandView<'_>,
                     _: crate::kernel::MachineOperandView<'_>| allowed;
                let expected =
                    crate::kernel::assumptions::conditions_equal_with_load_atoms(&a, &b, &loads);
                assert_eq!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        BooleanOperandView::Shared(&ar),
                        BooleanOperandView::Shared(&br),
                        &loads
                    ),
                    expected
                );
                assert_eq!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        BooleanOperandView::Shared(&ar),
                        b.operand_view(),
                        &loads
                    ),
                    expected
                );
                assert!(
                    crate::kernel::assumptions::boolean_operands_equal_with_load_atoms(
                        BooleanOperandView::Shared(&ar),
                        BooleanOperandView::Shared(&ar),
                        &loads
                    )
                );
            }
        }
    }
}
