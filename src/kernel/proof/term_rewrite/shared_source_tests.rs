//! Exact rewrites whose sources and replacements are retained roots. Each
//! case asserts the rewritten term itself and that nothing is exported.
use super::*;
use crate::kernel::test_terms::*;

fn add(format: MachineIntegerType, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    machine_binary(format, MachineBinaryOp::Add, left, right)
}

fn machine_if(
    format: MachineIntegerType,
    condition: &StoredConditionTerm,
    then_value: KernelTerm,
    else_value: KernelTerm,
) -> KernelTerm {
    let guard = condition.root().cloned().expect("a rooted condition");
    KernelTerm::machine_if_shared(format, [guard, then_value, else_value])
}

fn machine(format: MachineIntegerType, root: &KernelTerm) -> IntegerTerm {
    IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap())
}

#[test]
fn retained_sources_rewrite_to_the_replacement_without_export() {
    let _session = VerificationSession::enter();
    use MachineIntegerType as T;
    for format in [
        T::Int8,
        T::UInt8,
        T::Int16,
        T::UInt16,
        T::Int32,
        T::UInt32,
        T::Int64,
        T::UInt64,
    ] {
        let variable = machine_variable(format, Variable(992500));
        let literal = machine_literal(format, 3);
        let sum = add(format, variable.clone(), literal.clone());
        let cast = machine_cast_spelled(MachineCastSpelling::Generic, format, format, sum.clone());
        let conversion = KernelTerm::integer_to_machine(
            format,
            KernelTerm::variable(KernelType::Integer, Variable(992501)),
        )
        .unwrap();
        let replacement = machine_variable(format, Variable(992502));
        let other = machine_variable(format, Variable(992503));
        for source in [variable, literal, sum, cast, conversion] {
            for (goal, expected, changed) in [
                (source.clone(), replacement.clone(), true),
                (
                    add(format, source.clone(), source.clone()),
                    add(format, replacement.clone(), replacement.clone()),
                    true,
                ),
                (other.clone(), other.clone(), false),
            ] {
                // The old-form bits walk keeps its own coverage until it goes.
                let (written_goal, written_expected) = (old_word(&goal), old_word(&expected));
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                assert_eq!(
                    rewrite.bits(&written_goal),
                    written_expected,
                    "{format:?}, {source:?}"
                );
                assert_eq!(rewrite.changed, changed);
                assert_eq!(rewrite.refusal(), None);

                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                assert_eq!(
                    rewrite.integer(&machine(format, &goal)),
                    machine(format, &expected),
                    "{format:?}, {source:?}"
                );
                assert_eq!(rewrite.changed, changed);
                assert_eq!(rewrite.refusal(), None);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}

#[test]
fn retained_sources_preserve_fold_shadowing_capture_and_refusal() {
    let _session = VerificationSession::enter();
    let item = Variable(992510);
    let other = Variable(992511);
    let format = MachineIntegerType::Int32;
    // `fold i in start..10 { i + right }`, binding `binder` as `i`.
    let fold = |start: Variable, binder: Variable, right: Variable| {
        IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::from_shared(int32_var(start)).unwrap(),
                end: SharedIntegerRangeEndpoint::from_shared(int32_literal(10)).unwrap(),
            },
            IntegerTerm::constant_i64(0),
            Variable(992512),
            binder,
            machine(format, &add(format, int32_var(binder), int32_var(right))),
        )
    };
    let goal = fold(item, item, other);
    // The bound item shadows a variable source in the body; a replacement
    // the binder would capture renames the binder to a fresh variable.
    for (source, replacement, expected) in [
        (item, other, fold(other, item, other)),
        (other, item, fold(item, Variable(992513), item)),
    ] {
        let (source, replacement) = (int32_var(source), int32_var(replacement));
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
        assert_eq!(rewrite.integer(&goal), expected, "{source:?}");
        assert!(rewrite.changed);
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    // A composite source under the binder is refused.
    let source = add(format, int32_var(item), int32_literal(1));
    let exports = KernelTermExport::machine_export_count();
    let replacement = int32_var(other);
    let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
    let _result = rewrite.integer(&goal);
    assert!(!rewrite.changed);
    assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn opaque_sources_and_replacements_keep_observations_and_fold_endpoints() {
    let _session = VerificationSession::enter();
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let x = machine_variable(format, Variable(992520));
        let choice = machine_if(
            format,
            &StoredConditionTerm::variable(Variable(992521)),
            x.clone(),
            machine_variable(format, Variable(992522)),
        );
        for (x, replacement) in [(x.clone(), choice.clone()), (choice, x)] {
            let sum = add(format, x.clone(), x.clone());
            // A leaf replacement, a whole-subexpression replacement, and a
            // missing source.
            for (source, expected) in [
                (
                    x.clone(),
                    add(format, replacement.clone(), replacement.clone()),
                ),
                (sum.clone(), replacement.clone()),
                (machine_variable(format, Variable(992523)), sum.clone()),
            ] {
                let input = machine(format, &sum);
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                let result = rewrite.integer(&input);
                assert!(rewrite.refusal().is_none());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let IntegerTerm::Machine(value) = &result else {
                    panic!("machine observation")
                };
                assert_eq!(value.shared_operand(), Some(&expected));
                assert_eq!(result, machine(format, &expected));

                // Both range syntaxes retain the existing Int32 endpoint carrier.
                let endpoint = SharedIntegerRangeEndpoint::from_shared(
                    sum.with_machine_observation_type(MachineIntegerType::Int32),
                )
                .unwrap();
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
                let result = rewrite.range_endpoint(&endpoint);
                assert!(rewrite.refusal().is_none());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let expected = expected.with_machine_observation_type(MachineIntegerType::Int32);
                assert_eq!(result.machine_operand().shared_operand(), Some(&expected));
                assert_eq!(
                    result,
                    SharedIntegerRangeEndpoint::from_shared(expected).unwrap()
                );
            }
        }
    }
}

#[test]
fn opaque_source_matching_preserves_existing_fold_scope_refusals() {
    let _session = VerificationSession::enter();
    let ty = MachineIntegerType::Int32;
    let item = Variable(992530);
    let other = Variable(992531);
    for binds_source in [false, true] {
        let source = machine_if(
            ty,
            &StoredConditionTerm::variable(Variable(992532)),
            int32_var(if binds_source { item } else { other }),
            int32_var(Variable(992533)),
        );
        let to = if binds_source {
            int32_literal(7)
        } else {
            int32_var(item)
        };
        let body: SharedIntegerTerm = machine(ty, &add(ty, source.clone(), int32_var(item))).into();
        let goal = IntegerTerm::RangeFold {
            index: IntegerRangeFoldIndex::Int32 {
                start: SharedIntegerRangeEndpoint::from_shared(source.clone()).unwrap(),
                end: SharedIntegerRangeEndpoint::from_shared(int32_literal(10)).unwrap(),
            },
            initial: IntegerTerm::constant_i64(0).into(),
            accumulator: Variable(992534),
            item,
            body: body.clone(),
        };
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source, &to);
        let _result = rewrite.integer(&goal);
        // Composite sources under C-item fold binders are deliberately
        // unsupported. Matching must not bypass that scope/capture refusal.
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

// TODO(M5-delete): V2. `integer` of a root-built observation does not yet
// give the fresh root (it keeps a different identity with the same written
// word), so the integer check still lowers from the old form.
#[test]
fn rewritten_opaque_observations_match_fresh_lowering_without_exports() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let address = |id| {
        numeric_address(
            &Address::symbolic(Variable(id)),
            crate::kernel::AddressObjectClass::NONE,
        )
    };
    let source = address(992560);
    let replacement = address(992561);
    let sum = |address| add(format, address, uint64_var(Variable(992562)));
    let exports = KernelTermExport::machine_export_count();
    let mut rewrite = TermRewrite::for_bits_checked(&source, &replacement);
    assert_eq!(
        rewrite.shared_machine_operand(&sum(source.clone())),
        Some(sum(replacement.clone()))
    );
    assert!(rewrite.refusal().is_none());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let source = OldMachineTerm::integer_address(Address::symbolic(Variable(992560)));
    let replacement = OldMachineTerm::integer_address(Address::symbolic(Variable(992561)));
    let sum = |address| OldMachineTerm::uint64_add(address, OldMachineTerm::var(Variable(992562)));
    let input = IntegerTerm::from_machine(
        format,
        crate::kernel::MachineOperandView::Old(&sum(source.clone())),
    )
    .unwrap();
    let expected = IntegerTerm::from_machine(
        format,
        crate::kernel::MachineOperandView::Old(&sum(replacement.clone())),
    )
    .unwrap();
    let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
    let replacement_replacement =
        crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
    let exports = KernelTermExport::machine_export_count();
    let mut rewrite = TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
    assert_eq!(rewrite.integer(&input), expected);
    assert!(rewrite.refusal().is_none());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// Under selected conditions a 64-bit operation on two literals folds to the
/// operation's word, observed at its root's type as a written literal is: an
/// unsigned sum read as a signed word keeps its unsigned spelling, so it is
/// the same root as the equal written literal and the comparison decides.
#[test]
fn selected_wide_fold_keeps_the_operation_spelling_at_the_observed_type() {
    use CompareRelation as R;
    use MachineIntegerType as T;
    let _session = VerificationSession::enter();
    let ten_to_19: u128 = 10_000_000_000_000_000_000;
    let cases: [(T, T, u128, u128, R, u128, bool); 6] = [
        // 10 + (10^19 - 10) is 10^19, whose Int64 reading is
        // -8446744073709551616.
        (
            T::Int64,
            T::UInt64,
            10,
            ten_to_19 - 10,
            R::Equal,
            ten_to_19,
            true,
        ),
        (
            T::Int64,
            T::UInt64,
            10,
            ten_to_19 - 11,
            R::Equal,
            ten_to_19,
            false,
        ),
        // u64::MAX + 1 wraps to 0.
        (T::Int64, T::UInt64, 1, u64::MAX as u128, R::Equal, 0, true),
        (
            T::Int64,
            T::UInt64,
            1,
            u64::MAX as u128,
            R::LessThan,
            1,
            true,
        ),
        // -1 + -1 is -2, read as an unsigned word; -1 + 2 is 1.
        (
            T::UInt64,
            T::Int64,
            u64::MAX as u128,
            u64::MAX as u128,
            R::Equal,
            (u64::MAX - 1) as u128,
            true,
        ),
        (T::UInt64, T::Int64, u64::MAX as u128, 2, R::Equal, 1, true),
    ];
    let guard = root_condition::uint64_equal(uint64_var(Variable(992_700)), uint64_literal(1));
    let conditions = HashMap::from([(guard.clone(), true)]);
    for (observed, operation, left, right, relation, bound, expected) in cases {
        let literal = |bits| {
            KernelTerm::written_machine_literal(operation, bits)
                .with_machine_observation_type(observed)
        };
        // The selected guard picks the arm, leaving two literals to fold.
        let selected = machine_if(
            operation,
            &guard,
            machine_literal(operation, left),
            machine_literal(operation, 0),
        );
        let sum = add(operation, selected, machine_literal(operation, right));
        let root = sum.with_machine_observation_type(observed);
        let mut rewrite = TermRewrite::for_conditions(&conditions);
        let folded = rewrite.shared_machine_operand(&root).expect("folded sum");
        assert_eq!(
            MachineOperandView::Shared(&folded).written_literal_bits(),
            Some((operation, (left + right) & u128::from(u64::MAX))),
            "{observed:?} reading of {operation:?} {left} + {right}"
        );
        assert_eq!(folded.ty(), root.ty());
        let comparison = rewrite.rewrite_retained_machine_comparison(
            observed,
            relation,
            [(&root, false), (&literal(bound), false)],
        );
        assert_eq!(
            PureFactContext::decide_intrinsic_operand(comparison.producer_view()),
            Some(expected),
            "{observed:?} reading of {operation:?} {left} + {right} {relation:?} {bound}"
        );
    }
}
