use super::*;

#[test]
fn normalize_shared_integer_comparisons_without_expanding_operands() {
    use crate::kernel::{IntegerComparisonOperator as Op, KernelIntegerOperator, KernelTerm};
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut sum = KernelTerm::integer_literal(0.into());
        for _ in 0..depth {
            sum = KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![sum.clone(), sum])
                .unwrap();
        }
        let mut sample = 0;
        for (operator, expected) in [
            (Op::Equal, Some(true)),
            (Op::NotEqual, Some(false)),
            (Op::LessThan, None),
            (Op::LessEqual, None),
            (Op::GreaterThan, None),
            (Op::GreaterEqual, None),
        ] {
            let root =
                KernelTerm::integer_comparison(operator, [sum.clone(), sum.clone()]).unwrap();
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            let proposition = Proposition::condition_is(condition, true);
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                normalize_proposition(&proposition)
            });
            sample += work;
            assert_eq!(
                result,
                match expected {
                    Some(true) => NormalizedProposition::True,
                    Some(false) => NormalizedProposition::False,
                    None => NormalizedProposition::Proposition(proposition),
                }
            );
            assert!(!root.has_cached_native_argument());
            assert!(!sum.has_cached_native_argument());
        }
        samples.push(sample);
    }
    assert!(
        samples.windows(2).all(|work| work[0] == work[1]),
        "{samples:?}"
    );
}

#[test]
fn normalization_preserves_undecided_address_comparisons_without_export() {
    use crate::kernel::{Address, KernelAddressOffset, KernelTerm, SharedAddress};
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut offset = KernelAddressOffset::Variable(Variable(982811))
            .into_shared()
            .unwrap();
        for _ in 0..depth {
            offset = KernelAddressOffset::Add([offset.clone(), offset])
                .into_shared()
                .unwrap();
        }
        let base = Address::symbolic(Variable(982812));
        let address = SharedAddress::new(base.shared().block(), offset.clone());
        let mut sample = 0;
        for root in [
            KernelTerm::address_equal_raw([address.clone(), address]),
            KernelTerm::address_offset_equal_raw([offset.clone(), offset]),
        ] {
            let condition = StoredConditionTerm::from_root(root.clone()).unwrap();
            let proposition = Proposition::condition_is(condition, true);
            let (normalized, work) = crate::instrumentation::measure_deterministic_work(|| {
                normalize_proposition(&proposition)
            });
            assert_eq!(normalized, NormalizedProposition::Proposition(proposition));
            assert!(!root.has_cached_native_argument());
            sample += work;
        }
        samples.push(sample);
    }
    assert!(
        samples.windows(2).all(|work| work[0] == work[1]),
        "{samples:?}"
    );
}

#[test]
fn normalize_integer_conversion_keeps_its_operand_at_every_depth() {
    use crate::kernel::{KernelIntegerOperator, KernelTerm, KernelTermExport, MachineCastSpelling};
    use MachineIntegerType as Ty;
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut integer = KernelTerm::integer_literal(1.into());
        for _ in 0..depth {
            integer = KernelTerm::integer_operation(
                KernelIntegerOperator::Add,
                vec![integer.clone(), integer],
            )
            .unwrap();
        }
        let word = KernelTerm::integer_to_machine(Ty::UInt32, integer.clone()).unwrap();
        let wide = KernelTerm::machine_cast_shared(
            MachineCastSpelling::UInt64From32,
            Ty::UInt32,
            Ty::UInt64,
            word.clone(),
        );
        let term = Term::Bitvector32(StoredMachineTerm::from_root(wide.clone()).unwrap());
        let exports = KernelTermExport::machine_export_count();
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| normalize_term(&term));
        let Term::Bitvector32(result) = result else {
            panic!("word result")
        };
        assert_eq!(result.root(), Some(&wide));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!word.has_cached_machine_leaf());
        assert!(!integer.has_cached_native_argument());
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn subtracting_sums_with_shared_offsets_visits_each_level_once() {
    use crate::kernel::{KernelTermExport, KernelType, MachineBinaryOp, ProgramType};
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let declared =
            |id| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
        let (left, right, offset) = (declared(985_695), declared(985_696), declared(985_697));
        let raw = |op, a, b| KernelTerm::machine_binary_shared(format, op, [a, b]);
        let expected = raw(MachineBinaryOp::Subtract, left.clone(), right.clone());
        let (mut a, mut b) = (left, right);
        for _ in 0..depth {
            a = raw(MachineBinaryOp::Add, offset.clone(), a);
            b = raw(MachineBinaryOp::Add, offset.clone(), b);
        }
        let field = StoredMachineTerm::from_root(raw(MachineBinaryOp::Subtract, a, b)).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            normalize_stored_bitvector(&field)
        });
        assert_eq!(result.root(), Some(&expected));
        assert!(
            work <= 20 * depth + 24,
            "{depth} sum pairs took {work} units"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn normalize_machine_choice_only_visits_selected_distinct_arms() {
    use crate::kernel::{KernelTermExport, KernelType};
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let flag = KernelTerm::variable(KernelType::Bool, Variable(982820));
        let mut tree = KernelTerm::bool_cast(format, KernelTerm::boolean_literal(true)).unwrap();
        for _ in 0..depth {
            tree = KernelTerm::machine_if_shared(format, [flag.clone(), tree.clone(), tree]);
        }
        let no = KernelTerm::int32_literal(17);
        let exports = KernelTermExport::machine_export_count();
        let check = |guard: KernelTerm| {
            let choice = KernelTerm::machine_if_shared(format, [guard, tree.clone(), no.clone()]);
            let field = StoredMachineTerm::from_root(choice).unwrap();
            crate::instrumentation::measure_deterministic_work(|| {
                normalize_stored_bitvector(&field)
            })
        };
        let (selected, skipped_work) = check(KernelTerm::boolean_literal(false));
        assert_eq!(selected.root(), Some(&no));
        let (selected, selected_work) = check(KernelTerm::boolean_literal(true));
        assert_eq!(selected.root(), Some(&KernelTerm::int32_literal(1)));
        let (unknown, _) = check(flag.clone());
        let KernelTermNode::MachineIf { arguments } = unknown.root().unwrap().node() else {
            panic!("unresolved guard")
        };
        assert_eq!(arguments, &[flag, KernelTerm::int32_literal(1), no]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((depth, skipped_work, selected_work));
    }
    for pair in samples.windows(2) {
        let [(d1, skip1, visit1), (d2, skip2, visit2)] = pair else {
            unreachable!()
        };
        assert_eq!(skip1, skip2, "{samples:?}");
        assert!(*visit2 <= *visit1 + 16 * (d2 - d1), "{samples:?}");
    }
}

#[test]
fn normalizing_nested_machine_folds_visits_shared_seeds_and_bodies_once() {
    use crate::kernel::{KernelFold, KernelFoldIndex, KernelTermExport, KernelType, ProgramType};
    let _session = crate::kernel::VerificationSession::enter();
    let start = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(983301));
    let end = KernelTerm::int32_literal(5);
    let mut samples = Vec::new();
    for depth in [4, 8, 16] {
        let mut shared = KernelTerm::int32_literal(7);
        for level in 0..depth {
            shared = KernelFold::new(
                KernelFoldIndex::Int32,
                Variable(983310 + 2 * level),
                Variable(983311 + 2 * level),
                [start.clone(), end.clone(), shared.clone(), shared],
            )
            .unwrap()
            .into_term();
        }
        let field = StoredMachineTerm::from_root(shared.clone()).unwrap();
        let before = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            normalize_stored_bitvector(&field)
        });
        assert_eq!(result.root(), Some(&shared));
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 4),
        "{samples:?}"
    );
}

#[test]
fn reading_a_closed_machine_word_visits_each_shared_sum_once() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp, MachineIntegerType};
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut sum = KernelTerm::int32_literal(1);
        for _ in 0..depth {
            sum = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [sum.clone(), sum],
            );
        }
        let field = StoredMachineTerm::from_root(sum.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            read_normalized_word_constant(&field)
        });
        assert_eq!(value, Some(1u32.checked_shl(depth).unwrap_or(0)));
        assert!(
            work <= 4 * depth as usize + 8,
            "{depth} sums took {work} units"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!sum.has_cached_native_argument());
    }
}
