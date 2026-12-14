// TODO(M5-delete): S2. The remaining native width tests exercise the
// written operator and value constructors until those entry points go.
use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::binary_node;
use crate::kernel::{MachineCastSpelling, OldMachineTerm};

fn boxed(term: OldMachineTerm) -> Box<OldMachineTerm> {
    Box::new(term)
}

#[test]
fn float_width_checks_preserve_malformed_literal_and_operation_diagnostics() {
    let _session = crate::kernel::VerificationSession::enter();
    use crate::kernel::KernelTermExport;
    let exports = KernelTermExport::float_export_count();
    for (format, carrier, expected, found, value_site, operator_site) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt64,
            CarrierWidth::Bits32,
            CarrierWidth::Bits64,
            "ProgramValue::Float32",
            "float32 operator",
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::Int32,
            CarrierWidth::Bits64,
            CarrierWidth::Bits32,
            "ProgramValue::Float64",
            "float64 operator",
        ),
    ] {
        let literal = format.written_literal(carrier, 1);
        let operation = KernelTerm::float_negate(format, literal.clone()).unwrap();
        for (site, root) in [(value_site, &literal), (operator_site, &operation)] {
            assert_eq!(
                value_width_mismatch(&format.retain(root.clone())),
                Some(WidthMismatch {
                    site,
                    expected,
                    found
                })
            );
            assert!(!root.has_cached_machine_leaf());
        }
    }
    assert_eq!(KernelTermExport::float_export_count(), exports);
}

#[test]
fn operator_families_imply_their_carrier() {
    let x = OldMachineTerm::var(Variable(1));
    assert_eq!(term_width(&x), Ok(None));
    assert_eq!(
        term_width(&binary_node!(
            Int32,
            Add,
            x.clone(),
            OldMachineTerm::constant(1)
        )),
        Ok(Some(CarrierWidth::Bits32))
    );
    assert_eq!(
        term_width(&OldMachineTerm::written_binary(
            MachineIntegerType::UInt64,
            MachineBinaryOp::Add,
            x.clone(),
            OldMachineTerm::uint64_constant(1)
        )),
        Ok(Some(CarrierWidth::Bits64))
    );
    assert_eq!(
        term_width(&OldMachineTerm::legacy_cast(
            MachineCastSpelling::Int64From32,
            boxed(OldMachineTerm::constant(7))
        )),
        Ok(Some(CarrierWidth::Bits64))
    );
    assert_eq!(
        term_width(&OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            value: boxed(OldMachineTerm::uint64_constant(7)),
            from: MachineIntegerType::UInt64,
            to: MachineIntegerType::UInt128,
        }),
        Ok(Some(CarrierWidth::Bits128))
    );
}

#[test]
fn an_operand_of_the_wrong_width_is_reported_where_it_meets_its_operator() {
    let mixed = OldMachineTerm::written_binary(
        MachineIntegerType::Int64,
        MachineBinaryOp::Add,
        *(boxed(OldMachineTerm::constant(1))),
        *(boxed(OldMachineTerm::int64_constant(2))),
    );
    assert_eq!(
        term_width(&mixed),
        Err(WidthMismatch {
            site: "64-bit operator",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32,
        })
    );
    let arms = OldMachineTerm::If {
        condition: crate::kernel::StoredConditionTerm::variable(Variable(3)),
        then_term: boxed(OldMachineTerm::constant(0)),
        else_term: boxed(OldMachineTerm::uint64_constant(0)),
    };
    assert!(term_width(&arms).is_err());
}

#[test]
fn a_value_tag_and_its_term_agree_on_the_carrier() {
    assert_eq!(
        value_width_mismatch(&ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_word(OldMachineTerm::constant(0))
        )),
        Some(WidthMismatch {
            site: "ProgramValue::UInt64",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32,
        })
    );
    assert_eq!(value_width_mismatch(&ProgramValue::uint64_literal(0)), None);
    // Narrow values ride in the 32-bit carrier.
    assert_eq!(value_width_mismatch(&crate::kernel::int8(5)), None);
    assert_eq!(
        value_width_mismatch(&ProgramValue::Int64(
            crate::kernel::RetainedInt64::from_declared_variable(Variable(4))
                .expect("declared variable")
        )),
        None
    );
}

#[test]
fn retained_word64_value_width_checks_keep_valid_words_cold() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(4_710_081);
    let signed = OldMachineTerm::written_binary(
        MachineIntegerType::Int64,
        MachineBinaryOp::Add,
        OldMachineTerm::var(variable),
        OldMachineTerm::int64_constant(1),
    );
    let unsigned = OldMachineTerm::written_binary(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Add,
        OldMachineTerm::var(variable),
        OldMachineTerm::uint64_constant(1),
    );
    let values = [
        ProgramValue::Int64(RetainedInt64::from_test_word(signed)),
        ProgramValue::UInt64(RetainedUInt64::from_test_word(unsigned)),
    ];
    let before = KernelTermExport::machine_export_count();
    for value in &values {
        assert_eq!(value_width_mismatch(value), None);
    }
    assert_eq!(KernelTermExport::machine_export_count(), before);

    for value in &values {
        assert_eq!(
            collect_condition_variable_widths(|| value_width_mismatch(value)),
            Ok(vec![(variable, CarrierWidth::Bits64)]),
        );
    }
}

#[test]
fn a_comparison_takes_operands_of_the_width_it_names() {
    use crate::kernel::test_terms::{int32_literal, int64_literal, machine_variable};
    let wide = int64_literal(1);
    let variable = machine_variable(MachineIntegerType::Int64, Variable(5));
    assert!(
        stored_condition_width_mismatch(&StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::Equal,
            [&wide, &variable].map(MachineOperandView::Shared),
        ))
        .is_none()
    );
    assert_eq!(
        stored_condition_width_mismatch(&StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [&int32_literal(1), &wide].map(MachineOperandView::Shared),
        )),
        Some(WidthMismatch {
            site: "32-bit comparison",
            expected: CarrierWidth::Bits32,
            found: CarrierWidth::Bits64,
        })
    );
}

#[test]
fn a_condition_reports_each_variable_at_the_width_it_is_used() {
    use crate::kernel::test_terms::{int32_var, uint64_literal, uint64_var};
    use MachineIntegerType::{Int32, UInt32, UInt64};

    let n = Variable(11);
    let i = Variable(12);
    let below = StoredConditionTerm::written_machine_comparison(
        UInt64,
        CompareRelation::LessThan,
        [&uint64_var(i), &uint64_var(n)].map(MachineOperandView::Shared),
    );
    assert_eq!(
        condition_variable_widths(&below),
        Ok(vec![(n, CarrierWidth::Bits64), (i, CarrierWidth::Bits64)])
    );
    // One variable at two widths within one condition.
    let sum = KernelTerm::machine_binary_shared(
        UInt64,
        MachineBinaryOp::Add,
        [uint64_var(n), uint64_literal(1)],
    );
    let low =
        KernelTerm::machine_cast_shared(MachineCastSpelling::UInt32From64, UInt64, UInt32, sum);
    let mixed = StoredConditionTerm::written_machine_comparison(
        Int32,
        CompareRelation::Equal,
        [&int32_var(n), &low].map(MachineOperandView::Shared),
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        condition_variable_widths(&mixed),
        Err(variable_conflict(
            CarrierWidth::Bits32,
            CarrierWidth::Bits64
        ))
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn a_fold_checks_choice_arms_and_casts_without_exporting_the_guard() {
    use crate::kernel::test_terms::{
        int32_fold_node, int32_literal, int32_var, root_condition, uint64_literal,
    };
    use MachineIntegerType::{Int32, UInt64};
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(998920);
    let guard = root_condition::int32_equal(int32_var(variable), int32_literal(3));
    let choose = |no| {
        KernelTerm::machine_if_shared(
            Int32,
            [guard.kernel_operand(), int32_var(Variable(998921)), no],
        )
    };
    let fold = |body| {
        int32_fold_node(
            int32_literal(0),
            int32_literal(9),
            int32_literal(3),
            Variable(998922),
            Variable(998923),
            body,
        )
    };
    let valid = fold(choose(int32_literal(5)));
    let bad_cast = KernelTerm::machine_cast_shared(
        MachineCastSpelling::Generic,
        UInt64,
        Int32,
        int32_literal(3),
    );
    let invalid = fold(choose(bad_cast));
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        operand_width(MachineOperandView::Shared(&valid)),
        Ok(Some(CarrierWidth::Bits32))
    );
    assert_eq!(
        operand_width(MachineOperandView::Shared(&invalid)),
        Err(WidthMismatch {
            site: "MachineIntegerCast operand",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32,
        })
    );
    let wide = uint64_literal(5).with_machine_observation_type(Int32);
    let mismatch =
        KernelTerm::machine_if_shared(Int32, [guard.kernel_operand(), int32_literal(1), wide]);
    assert_eq!(
        operand_width(MachineOperandView::Shared(&mismatch)),
        Err(WidthMismatch {
            site: "If arms",
            expected: CarrierWidth::Bits32,
            found: CarrierWidth::Bits64,
        })
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

fn below_constant(
    format: MachineIntegerType,
    variable: Variable,
    bits: u128,
) -> StoredConditionTerm {
    let left = crate::kernel::test_terms::machine_variable(format, variable);
    let right = KernelTerm::written_machine_literal(format, bits);
    StoredConditionTerm::written_machine_comparison(
        format,
        CompareRelation::LessThan,
        [&left, &right].map(MachineOperandView::Shared),
    )
}

#[test]
#[cfg_attr(
    debug_assertions,
    should_panic(expected = "a variable used at another width")
)]
fn one_fact_context_keeps_a_variable_at_one_width() {
    let n = Variable(13);
    let facts = PureFactContext::new()
        .assume_condition_field(below_constant(MachineIntegerType::UInt64, n, 10), true);
    // The same variable in a 32-bit comparison of the same context.
    let _ = facts.assume_condition_field(below_constant(MachineIntegerType::Int32, n, 5), true);
}

#[test]
fn separate_fact_contexts_may_use_one_variable_number_at_different_widths() {
    let n = Variable(14);
    let _wide = PureFactContext::new()
        .assume_condition_field(below_constant(MachineIntegerType::UInt64, n, 10), true);
    let _narrow = PureFactContext::new()
        .assume_condition_field(below_constant(MachineIntegerType::Int32, n, 5), true);
}

#[test]
fn a_bool_constant_is_the_byte_zero_or_one() {
    for in_range in [
        ProgramValue::bool_constant(false),
        ProgramValue::bool_constant(true),
        // A symbolic `Bool` carrier is kept in range by rule C1.
        ProgramValue::Bool(crate::kernel::RetainedBool::byte_variable(Variable(15))),
    ] {
        assert_eq!(
            narrow_constant_out_of_range(&in_range),
            None,
            "{in_range:?}"
        );
        assert_eq!(value_mismatch(&in_range), None, "{in_range:?}");
    }
    let out_of_range = crate::kernel::test_terms::bool_literal_value(MachineIntegerType::UInt8, 2);
    assert!(narrow_constant_out_of_range(&out_of_range).is_some());
    assert!(value_mismatch(&out_of_range).is_some());
    // A narrow value's constant is native: a 32-bit word in an 8- or 16-bit
    // value, a `Bool` among them, is a width mismatch, whatever its bits.
    let c = OldMachineTerm::constant;
    for word in [
        crate::kernel::test_terms::bool_literal_value(MachineIntegerType::Int32, 1),
        ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(c(127))),
        ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_written_word(c(255))),
        ProgramValue::Int16(crate::kernel::RetainedInt16::from_written_word(c(
            -32768i32 as u32,
        ))),
        ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_written_word(c(65535))),
    ] {
        assert!(value_mismatch(&word).is_some(), "{word:?}");
    }
}

/// The same order questions decide alike over `int32`, `int64` and
/// `uint64`: a chain, a chain to a constant bound, and a chain with a gap.
#[test]
fn order_chains_decide_alike_at_every_width() {
    type Less = fn(OldMachineTerm, OldMachineTerm) -> crate::kernel::StoredConditionTerm;
    let widths: [(Less, fn(u64) -> OldMachineTerm); 3] = [
        (StoredConditionTerm::signed_less_than, |n| {
            OldMachineTerm::constant(n as u32)
        }),
        (
            crate::kernel::StoredConditionTerm::int64_signed_less_than,
            |n| OldMachineTerm::int64_constant(n as i64),
        ),
        (
            StoredConditionTerm::uint64_less_than,
            OldMachineTerm::uint64_constant,
        ),
    ];
    for (base, (less, constant)) in widths.into_iter().enumerate() {
        let v = |n: u64| OldMachineTerm::var(Variable(997_000 + 100 * base as u64 + n));
        let mut facts = PureFactContext::new();
        for i in 0..3 {
            facts = facts.assume_condition_field(less(v(i), v(i + 1)), true);
        }
        facts = facts.assume_condition_field(less(v(3), constant(100)), true);
        // A second chain with a gap: v(10) < v(11), v(12) < v(13).
        facts = facts
            .assume_condition_field(less(v(10), v(11)), true)
            .assume_condition_field(less(v(12), v(13)), true);
        assert_eq!(
            facts.decide_boolean_operand(less(v(0), v(3)).producer_view()),
            Some(true),
            "chain at {base}"
        );
        assert_eq!(
            facts.decide_boolean_operand(less(v(0), constant(100)).producer_view()),
            Some(true),
            "bound at {base}"
        );
        assert_eq!(
            facts.decide_boolean_operand(less(v(3), v(0)).producer_view()),
            Some(false),
            "reversed at {base}"
        );
        assert_eq!(
            facts.decide_boolean_operand(less(v(10), v(13)).producer_view()),
            None,
            "gap at {base}"
        );
    }
}

/// Only the 32- and 64-bit formats have format-carrying operator nodes
/// (`design/machine-integers.md`, "Stage 3"; every operator of either
/// 32-bit format since "Every format its own nodes", step 4): the width
/// audit refuses a `Binary` or `Unary` node at any other format, whatever
/// its operands.
#[test]
fn a_format_carrying_operator_at_a_format_without_such_nodes_is_refused() {
    let x = boxed(OldMachineTerm::var(Variable(1)));
    // A narrow format has native sign-free operators (`narrow_tests`), but
    // no division; the 128-bit formats have no operators yet.
    for (format, op) in [
        (MachineIntegerType::Int8, MachineBinaryOp::Divide),
        (MachineIntegerType::UInt16, MachineBinaryOp::Remainder),
        (MachineIntegerType::Int128, MachineBinaryOp::Add),
        (MachineIntegerType::UInt128, MachineBinaryOp::Add),
    ] {
        let found = CarrierWidth::native(format);
        let binary = OldMachineTerm::written_binary(format, op, *(x.clone()), *(x.clone()));
        assert_eq!(
            term_width(&binary),
            Err(WidthMismatch {
                site: "format-carrying binary operator",
                expected: CarrierWidth::Bits64,
                found,
            }),
            "{format:?}"
        );
        let unary = OldMachineTerm::written_unary(format, MachineUnaryOp::BitwiseNot, (*x).clone());
        if format.format().bits() > 64 {
            assert_eq!(
                term_width(&unary),
                Err(WidthMismatch {
                    site: "format-carrying unary operator",
                    expected: CarrierWidth::Bits64,
                    found,
                }),
                "{format:?}"
            );
        } else {
            // A narrow complement is a native node of its width.
            assert_eq!(term_width(&unary), Ok(Some(found)), "{format:?}");
        }
        // The refusal reaches a condition that reads the node, so the
        // per-context audit of an assumed fact rejects it too.
        let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::LessThan,
            [
                crate::kernel::MachineOperandView::Old(boxed(binary).as_ref()),
                crate::kernel::MachineOperandView::Old(
                    boxed(OldMachineTerm::int64_constant(0)).as_ref(),
                ),
            ],
        );
        assert!(condition_variable_widths(&condition).is_err(), "{format:?}");
    }
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let binary = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::ShiftRight,
            *(x.clone()),
            *(boxed(OldMachineTerm::constant(3))),
        );
        assert_eq!(term_width(&binary), Ok(Some(CarrierWidth::Bits64)));
    }
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        let binary = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::ShiftRight,
            *(x.clone()),
            *(boxed(OldMachineTerm::constant(3))),
        );
        assert_eq!(term_width(&binary), Ok(Some(CarrierWidth::Bits32)));
    }
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        let sum = OldMachineTerm::written_binary(
            format,
            MachineBinaryOp::Add,
            *(x.clone()),
            *(x.clone()),
        );
        assert_eq!(term_width(&sum), Ok(Some(CarrierWidth::Bits32)));
        let complement =
            OldMachineTerm::written_unary(format, MachineUnaryOp::BitwiseNot, (*x).clone());
        assert_eq!(term_width(&complement), Ok(Some(CarrierWidth::Bits32)));
    }
}

#[test]
fn stored_shift_overflow_checks_the_left_width_and_allows_a_wide_count() {
    use crate::kernel::{KernelTerm, KernelTermImport, OverflowOperation};
    let _session = crate::kernel::VerificationSession::enter();
    let width = MachineIntegerType::Int32;
    let mut import = KernelTermImport::default();
    let left = import.machine(width, &OldMachineTerm::constant(3));
    let right = import.machine(
        MachineIntegerType::Int64,
        &OldMachineTerm::int64_constant(5),
    );
    for (op, operands, expected) in [
        (
            OverflowOperation::ShiftLeft,
            [left.clone(), right.clone()],
            None,
        ),
        (
            OverflowOperation::ShiftLeft,
            [right.clone(), left.clone()],
            Some("32-bit shift overflow"),
        ),
        (
            OverflowOperation::Multiply,
            [left, right],
            Some("32-bit comparison"),
        ),
    ] {
        let root = KernelTerm::boolean_overflow_raw(width, op, operands);
        let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
        assert_eq!(
            stored_condition_width_mismatch(&stored).map(|mismatch| mismatch.site),
            expected
        );
        assert!(!root.has_cached_native_argument());
    }
}
