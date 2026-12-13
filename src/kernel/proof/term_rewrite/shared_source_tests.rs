//! Differential checks for retained exact-rewrite sources.
use super::*;

fn imported(format: MachineIntegerType, term: &OldMachineTerm) -> KernelTerm {
    KernelTermImport::default()
        .machine_arithmetic(format, term)
        .unwrap()
}

#[test]
fn retained_sources_match_native_syntax_without_export() {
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
        let variable = OldMachineTerm::var(Variable(992500));
        let literal = OldMachineTerm::literal_word(format, 3);
        let sum = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Add,
            variable.clone(),
            literal.clone(),
        );
        let cast = OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: format,
            to: format,
            value: sum.clone().into(),
        };
        let conversion = OldMachineTerm::IntegerToMachine {
            value: IntegerTerm::Variable(Variable(992501)).into(),
            destination: format,
        };
        for source in [variable.clone(), literal.clone(), sum, cast, conversion] {
            let retained = imported(format, &source);
            let replacement = OldMachineTerm::var(Variable(992502));
            let retained_replacement = imported(format, &replacement);
            for goal in [
                source.clone(),
                OldMachineTerm::written_binary(
                    format,
                    MachineBinaryOp::Add,
                    source.clone(),
                    source.clone(),
                ),
                OldMachineTerm::var(Variable(992503)),
            ] {
                let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let mut baseline =
                    TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
                let expected = baseline.bits(&goal);
                let changed = baseline.changed;
                let refusal = baseline.refusal();
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite =
                    TermRewrite::for_bits_checked(&retained, &replacement_replacement);
                assert_eq!(rewrite.bits(&goal), expected, "{format:?}, {source:?}");
                assert_eq!(rewrite.changed, changed);
                assert_eq!(rewrite.refusal(), refusal);
                assert_eq!(KernelTermExport::machine_export_count(), exports);

                let goal = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(format, imported(format, &goal)).unwrap(),
                );
                let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let mut baseline =
                    TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
                let expected = baseline.integer(&goal);
                let changed = baseline.changed;
                let refusal = baseline.refusal();
                {
                    let target = &retained_replacement;
                    let exports = KernelTermExport::machine_export_count();
                    let mut rewrite = TermRewrite::for_bits_checked(&retained, target);
                    assert_eq!(rewrite.integer(&goal), expected, "{format:?}, {source:?}");
                    assert_eq!(rewrite.changed, changed);
                    assert_eq!(rewrite.refusal(), refusal);
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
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
    let source_variable = OldMachineTerm::var(item);
    let goal = IntegerTerm::range_fold(
        IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::intern(source_variable.clone()),
            end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(10)),
        },
        IntegerTerm::constant_i64(0),
        Variable(992512),
        item,
        IntegerTerm::from_machine(
            format,
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::add(
                source_variable.clone(),
                OldMachineTerm::var(other),
            )),
        )
        .unwrap(),
    );
    for (source, replacement) in [
        (source_variable.clone(), OldMachineTerm::var(other)),
        (OldMachineTerm::var(other), source_variable.clone()),
        (
            OldMachineTerm::add(source_variable, OldMachineTerm::constant(1)),
            OldMachineTerm::var(other),
        ),
    ] {
        let retained = imported(format, &source);
        let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
        let replacement_replacement =
            crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
        let mut baseline = TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
        let expected = baseline.integer(&goal);
        let changed = baseline.changed;
        let refusal = baseline.refusal();
        let retained_replacement = imported(format, &replacement);
        {
            let target = &retained_replacement;
            let exports = KernelTermExport::machine_export_count();
            let mut rewrite = TermRewrite::for_bits_checked(&retained, target);
            assert_eq!(rewrite.integer(&goal), expected);
            assert_eq!(rewrite.changed, changed);
            assert_eq!(rewrite.refusal(), refusal);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn opaque_sources_and_replacements_keep_observations_and_fold_endpoints() {
    let _session = VerificationSession::enter();
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let x = OldMachineTerm::var(Variable(992520));
        let replacement = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(992521)),
            then_term: x.clone().into(),
            else_term: OldMachineTerm::var(Variable(992522)).into(),
        };
        for (x, replacement) in [(x.clone(), replacement.clone()), (replacement, x)] {
            let sum =
                OldMachineTerm::written_binary(format, MachineBinaryOp::Add, x.clone(), x.clone());
            // Include a whole-subexpression replacement and a missing source.
            for source in [
                x.clone(),
                sum.clone(),
                OldMachineTerm::var(Variable(992523)),
            ] {
                let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let expected =
                    TermRewrite::for_bits_checked(&source_root, &replacement_replacement)
                        .bits(&sum);
                let root =
                    KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&sum));
                let input = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
                );
                let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite =
                    TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
                let result = rewrite.integer(&input);
                assert!(rewrite.refusal().is_none());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let IntegerTerm::Machine(value) = result else {
                    panic!("machine observation")
                };
                if source != sum {
                    assert!(value.shared_operand().is_some());
                }
                // A whole-root replacement may be the native opaque leaf itself;
                // only its enclosing arithmetic must remain shared.
                assert_eq!(value.value(), &expected);

                // Both range syntaxes retain the existing Int32 endpoint carrier.
                let endpoint = SharedIntegerRangeEndpoint::intern(x.clone())
                    .with_shared_operand(
                        root.with_machine_observation_type(MachineIntegerType::Int32),
                    )
                    .unwrap();
                let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
                let replacement_replacement =
                    crate::kernel::proof::term_rewrite::written_replacement_root(&replacement);
                let exports = KernelTermExport::machine_export_count();
                let mut rewrite =
                    TermRewrite::for_bits_checked(&source_root, &replacement_replacement);
                let result = rewrite.range_endpoint(&endpoint);
                assert!(rewrite.refusal().is_none());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(result.machine_operand().shared_operand().is_some());
                assert_eq!(result.value(), &expected);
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
        let source = OldMachineTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(992532)),
            then_term: OldMachineTerm::var(if binds_source { item } else { other }).into(),
            else_term: OldMachineTerm::var(Variable(992533)).into(),
        };
        let to = if binds_source {
            OldMachineTerm::constant(7)
        } else {
            OldMachineTerm::var(item)
        };
        let native = OldMachineTerm::add(source.clone(), OldMachineTerm::var(item));
        let body: SharedIntegerTerm = IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTerm::retained_machine_operand(ty, MachineOperandView::Old(&native)),
            )
            .unwrap(),
        )
        .into();
        let start = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0))
            .with_shared_operand(KernelTerm::retained_machine_operand(
                ty,
                MachineOperandView::Old(&source),
            ))
            .unwrap();
        let goal = IntegerTerm::RangeFold {
            index: IntegerRangeFoldIndex::Int32 {
                start,
                end: SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(10)),
            },
            initial: IntegerTerm::constant_i64(0).into(),
            accumulator: Variable(992534),
            item,
            body: body.clone(),
        };
        let source_root = crate::kernel::proof::term_rewrite::written_source_root(&source);
        let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&source_root, &to_replacement);
        let _result = rewrite.integer(&goal);
        // Composite sources under C-item fold binders are deliberately
        // unsupported. Matching must not bypass that scope/capture refusal.
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn rewritten_opaque_observations_match_fresh_lowering_without_exports() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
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
    let guard = StoredConditionTerm::uint64_equal(
        OldMachineTerm::var(Variable(992_700)),
        OldMachineTerm::uint64_constant(1),
    );
    let conditions = HashMap::from([(guard.clone(), true)]);
    for (observed, operation, left, right, relation, bound, expected) in cases {
        let literal = |bits| {
            KernelTerm::written_machine_literal(operation, bits)
                .with_machine_observation_type(observed)
        };
        // The selected guard picks the arm, leaving two literals to fold.
        let selected = OldMachineTerm::if_then_else_stored(
            guard.clone(),
            OldMachineTerm::literal_word(operation, left),
            OldMachineTerm::literal_word(operation, 0),
        );
        let sum = OldMachineTerm::written_binary(
            operation,
            MachineBinaryOp::Add,
            selected,
            OldMachineTerm::literal_word(operation, right),
        );
        let root = imported(operation, &sum).with_machine_observation_type(observed);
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
