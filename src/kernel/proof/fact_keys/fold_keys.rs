//! Common/native fold keys share the same scoped child walker and refusal rules.
use super::*;
#[cfg(test)]
use crate::kernel::{KernelFoldIndex, KernelIntegerOperator, KernelTermExport};

use crate::kernel::{KernelFold, KernelTerm, KernelType, MachineOperandView};

pub(super) fn bindings() -> AlphaBindings {
    AlphaBindings {
        names: ScopedNames::default(),
        integer_scope: 0,
        bitvector_scope: 0,
        next_scope_id: 1,
        roots: Default::default(),
        state_aware: true,
        checked_state_binder: None,
        raw_state_load_seen: false,
        registered_load_stack: BTreeSet::new(),
        registered_load_memo: HashMap::new(),
        pointer_load_stack: BTreeSet::new(),
        pointer_load_memo: HashMap::new(),
        load_interner: None,
        work_units: 0,
    }
}

pub(super) fn machine_fold_key<const ALLOW_LOADS: bool>(
    arguments: [MachineOperandView<'_>; 4],
    accumulator: Variable,
    item: Variable,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaBitvectorKey> {
    let [start, end, initial, body] = arguments;
    let start = alpha_machine_key::<ALLOW_LOADS>(start, bindings, next_binder)?;
    let end = alpha_machine_key::<ALLOW_LOADS>(end, bindings, next_binder)?;
    let initial = alpha_machine_key::<ALLOW_LOADS>(initial, bindings, next_binder)?;
    let body = bindings.scoped(
        next_binder,
        [
            (BindingCarrier::Program, accumulator),
            (BindingCarrier::Program, item),
        ],
        |env, next| alpha_machine_key::<ALLOW_LOADS>(body, env, next),
    );
    Some(AlphaBitvectorKey::RangeFold {
        start: Box::new(start),
        end: Box::new(end),
        initial: Box::new(initial),
        body: Box::new(body?),
    })
}

pub(crate) fn integer_key(fold: &KernelFold) -> Option<IntegerFoldAlphaKey> {
    if fold.result_type() != &KernelType::Integer {
        return None;
    }
    let mut bindings = bindings();
    alpha_work_checkpoint(&mut bindings, 1)?;
    let key = integer_operand_key(&fold.clone().into_term(), &mut bindings, &mut 0)?;
    Some(IntegerFoldAlphaKey {
        key,
        work_units: bindings.work_units,
    })
}

/// Integer variables, arithmetic and mathematical range binders are unchanged
/// by comparison normalization. Other nodes need the existing normalization
/// before they can supply a fact key.
pub(super) fn unchanged_integer_comparison_key(
    operator: IntegerComparisonOperator,
    arguments: &[KernelTerm; 2],
) -> Option<IntegerConditionAlphaKey> {
    integer_comparison_key(operator, arguments, true)
}

pub(super) fn integer_comparison_key(
    operator: IntegerComparisonOperator,
    [left, right]: &[KernelTerm; 2],
    unchanged_in_comparisons: bool,
) -> Option<IntegerConditionAlphaKey> {
    let mut bindings = bindings();
    alpha_work_checkpoint(&mut bindings, 1)?;
    alpha_work_checkpoint(&mut bindings, 1)?;
    let mut next_binder = 0;
    let mut operand_key = |operand| {
        typed::integer(
            operand,
            &mut bindings,
            &mut next_binder,
            unchanged_in_comparisons,
        )
    };
    let condition =
        AlphaConditionKey::IntegerComparison(operator, operand_key(left)?, operand_key(right)?);
    #[cfg(any(test, feature = "test-support"))]
    ALPHA_PROPOSITION_KEY_VISITS.with(|visits| visits.set(visits.get() + 1));
    Some(IntegerConditionAlphaKey {
        key: AlphaPropositionKey::Condition(condition, true),
        work_units: bindings.work_units,
    })
}

pub(super) fn integer_operand_key(
    term: &KernelTerm,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaIntegerKey> {
    typed::integer(term, bindings, next_binder, false)
}

pub(super) fn observed_word_key(
    format: MachineIntegerType,
    operand: &KernelTerm,
    bindings: &mut AlphaBindings,
    next_binder: &mut usize,
) -> Option<AlphaIntegerNode> {
    // The observation determines signedness. Walk the selected spelling even when it
    // carries a different word type or still contains imported argument slots.
    let key =
        alpha_machine_key::<false>(MachineOperandView::Shared(operand), bindings, next_binder)?;
    Some(AlphaIntegerNode::Machine(format, key))
}

fn machine_key(fold: &KernelFold) -> Option<(AlphaBitvectorKey, usize)> {
    if fold.result_type() != &KernelType::Program(ProgramType::Int32) {
        return None;
    }
    let mut bindings = bindings();
    alpha_work_checkpoint(&mut bindings, 1)?;
    let key = machine_fold_key::<false>(
        fold.arguments.each_ref().map(MachineOperandView::Shared),
        fold.accumulator,
        fold.item,
        &mut bindings,
        &mut 0,
    )?;
    Some((key, bindings.work_units))
}

pub(crate) fn alpha_equivalent(left: &KernelFold, right: &KernelFold) -> Option<bool> {
    if left.result_type() != right.result_type() || left.index != right.index {
        return Some(false);
    }
    if left.result_type() == &KernelType::Integer {
        return integer_key(left)?.checked_eq(&integer_key(right)?);
    }
    let (left, left_work) = machine_key(left)?;
    let (right, right_work) = machine_key(right)?;
    if crate::instrumentation::deadline_exceeded_with_work(left_work.saturating_add(right_work)) {
        return None;
    }
    Some(left == right)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[cfg(test)]
    use crate::kernel::test_terms::{int32_literal, int32_var, machine_variable, read_word};
    use crate::kernel::{IntegerRangeFoldIndex, KernelTermImport};

    #[test]
    fn observed_word_keys_walk_imported_slots_without_reconstructing_a_word() {
        use crate::kernel::{MachineBinaryOp, WrittenWordSlot};
        let _session = crate::kernel::VerificationSession::enter();
        let signed = MachineIntegerType::Int32;
        let unsigned = MachineIntegerType::UInt32;
        let source = int32_var(Variable(88112));
        let slot = KernelTerm::owned_imported_scalar(
            signed.program_type(),
            WrittenWordSlot::rewritten_argument(source.clone()).unwrap(),
        );
        let sum = |root: KernelTerm| {
            KernelTerm::machine_binary_shared(signed, MachineBinaryOp::Add, [root.clone(), root])
        };
        let repeated = sum(slot.clone());
        assert!(!repeated.is_shared_machine_operand());
        let key = |format, root: &KernelTerm| {
            observed_word_key(format, root, &mut bindings(), &mut 0).unwrap()
        };
        let plain = sum(source);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(key(signed, &repeated), key(signed, &plain));
        assert_eq!(key(unsigned, &repeated), key(unsigned, &plain));
        assert_ne!(key(signed, &repeated), key(unsigned, &repeated));
        assert_ne!(
            key(signed, &repeated),
            key(signed, &sum(int32_var(Variable(88113))))
        );
        let Some(WrittenWordSlot::Leaf(_, output)) = slot.node().written_word_slot() else {
            panic!("selected variable")
        };
        assert!(output.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// The `int32` fold over `0..9` from `v80` with `body`, unsimplified.
    fn machine_fold(accumulator: u64, item: u64, body: KernelTerm) -> KernelFold {
        KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(accumulator),
            Variable(item),
            [
                int32_literal(0),
                int32_literal(9),
                int32_var(Variable(80)),
                body,
            ],
        )
        .unwrap()
    }

    #[test]
    fn common_machine_fold_keys_agree_with_native_binders_and_free_variables() {
        let left = machine_fold(81, 82, int32_var(Variable(81)));
        // The accumulator body matches only the other fold's accumulator; a
        // free variable of the same id, or the item binder, does not.
        for (right, expected) in [
            (machine_fold(91, 92, int32_var(Variable(91))), Some(true)),
            (machine_fold(91, 92, int32_var(Variable(81))), Some(false)),
            (machine_fold(91, 92, int32_var(Variable(92))), Some(false)),
        ] {
            assert_eq!(alpha_equivalent(&left, &right), expected);
            assert_ne!(left, right);
        }
        let a = left;
        assert_eq!(alpha_equivalent(&a, &a), Some(true));
    }

    #[test]
    fn common_integer_fold_keys_preserve_range_kind_and_outer_scope() {
        let native = |acc, item| IntegerTerm::RangeFold {
            index: IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(9).into(),
            },
            initial: IntegerTerm::Variable(Variable(81)).into(),
            accumulator: Variable(acc),
            item: Variable(item),
            body: IntegerTerm::Variable(Variable(acc)).into(),
        };
        let left = native(81, 82);
        let right = native(91, 92);
        let a = KernelFold::import_integer(&mut KernelTermImport::default(), &left).unwrap();
        let b = KernelFold::import_integer(&mut KernelTermImport::default(), &right).unwrap();
        assert_eq!(alpha_equivalent(&a, &b), Some(true));
        assert_eq!(
            integer_key(&a).unwrap(),
            integer_fold_alpha_key(&left.into()).unwrap()
        );
        let mut arguments = b.arguments.clone();
        arguments[2] = KernelTerm::variable(KernelType::Integer, Variable(91));
        let changed = b.with_arguments(arguments).unwrap();
        assert_eq!(alpha_equivalent(&a, &changed), Some(false));
        let machine_bound = |format| machine_variable(format, Variable(80));
        let fold = |kind, format| {
            KernelFold::new(
                kind,
                Variable(81),
                Variable(82),
                [
                    machine_bound(format),
                    machine_bound(format),
                    a.arguments[2].clone(),
                    a.arguments[3].clone(),
                ],
            )
            .unwrap()
        };
        let signed = fold(KernelFoldIndex::Int32, MachineIntegerType::Int32);
        let unsigned = fold(KernelFoldIndex::UInt64, MachineIntegerType::UInt64);
        assert_eq!(alpha_equivalent(&signed, &unsigned), Some(false));
        assert_eq!(alpha_equivalent(&signed, &signed), Some(true));
        for fold in [signed, unsigned] {
            let reference = fold.integer_compatibility().unwrap();
            assert_eq!(
                integer_key(&fold),
                integer_fold_alpha_key(&reference.into())
            );
        }
    }

    #[test]
    fn retained_integer_folds_match_native_keys_for_nested_scopes_and_calls() {
        let _session = crate::kernel::VerificationSession::enter();
        let fold = |accumulator: u64, free: Variable| {
            let acc = Variable(accumulator);
            let item = Variable(accumulator + 1);
            let zero = KernelTerm::integer_literal(0.into());
            let acc_value = KernelTerm::variable(KernelType::Integer, acc);
            let free_value = KernelTerm::variable(KernelType::Integer, free);
            let index = KernelTerm::variable(KernelType::Integer, item);
            let call = KernelTerm::declared_call(
                KernelType::Integer,
                "selected".to_owned(),
                vec![acc_value.clone(), index.clone()],
                KernelType::Integer,
            );
            let guard = KernelTerm::integer_comparison(
                IntegerComparisonOperator::LessEqual,
                [call.clone(), free_value.clone()],
            )
            .unwrap();
            let inner = KernelFold::new(
                KernelFoldIndex::Integer,
                acc,
                item,
                [
                    zero.clone(),
                    free_value.clone(),
                    index,
                    KernelTerm::integer_if_raw([guard, call, acc_value]),
                ],
            )
            .unwrap();
            KernelFold::new(
                KernelFoldIndex::Integer,
                acc,
                item,
                [zero.clone(), free_value, zero, inner.into_term()],
            )
            .unwrap()
        };
        let free = Variable(100);
        let folds = [fold(101, free), fold(201, free), fold(301, Variable(401))];
        for fold in &folds {
            let native = fold.integer_compatibility().unwrap();
            assert_eq!(integer_key(fold), integer_fold_alpha_key(&native.into()));
        }
        assert_eq!(alpha_equivalent(&folds[0], &folds[1]), Some(true));
        assert_eq!(alpha_equivalent(&folds[0], &folds[2]), Some(false));
    }

    #[test]
    fn common_fold_keys_preserve_state_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = crate::kernel::SymbolicMemory::new();
        let pointer = Address::symbolic(Variable(101));
        let later = memory.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let fold = |memory: &crate::kernel::SymbolicMemory| {
            machine_fold(
                81,
                82,
                read_word(
                    crate::kernel::ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                    Box::new(pointer.clone()),
                    LoadKind::Int32,
                ),
            )
        };
        let a = fold(&memory);
        let b = fold(&later);
        assert_eq!(alpha_equivalent(&a, &a), Some(true));
        assert_eq!(alpha_equivalent(&a, &b), Some(false));

        let to_integer = |machine: KernelFold| {
            let zero = KernelTerm::integer_literal(0.into());
            KernelFold::new(
                KernelFoldIndex::Int32,
                machine.accumulator,
                machine.item,
                [
                    machine.arguments[3].clone(),
                    machine.arguments[1].clone(),
                    zero.clone(),
                    zero,
                ],
            )
            .unwrap()
        };
        let a = to_integer(a);
        let b = to_integer(b);
        assert_eq!(alpha_equivalent(&a, &b), Some(false));
        let reference = a.integer_compatibility().unwrap();
        assert_eq!(integer_key(&a), integer_fold_alpha_key(&reference.into()));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/fact_keys/fold_keys.rs");
}
