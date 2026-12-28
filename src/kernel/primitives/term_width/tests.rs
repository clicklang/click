use super::*;
use crate::kernel::test_terms::{
    FromTestRoot, binary, int32_literal, int64_literal, machine_cast, machine_variable,
    uint64_literal,
};
use crate::kernel::{CompareRelation, MachineCastSpelling};
use MachineIntegerType as Ty;

fn width(root: &KernelTerm) -> WidthResult {
    term_width(MachineOperandView::Shared(root))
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
            let mismatch = WidthMismatch {
                site,
                expected,
                found,
            };
            let stored = crate::kernel::StoredMemoryValue::from(format.retain(root.clone()));
            assert_eq!(stored.store_width_mismatch(), Some(mismatch.to_string()));
            assert_eq!(
                value_width_mismatch(&format.retain(root.clone())),
                Some(mismatch)
            );
            assert!(!root.has_cached_machine_leaf());
        }
    }
    assert_eq!(KernelTermExport::float_export_count(), exports);
}

#[test]
fn operator_families_imply_their_carrier() {
    let x = machine_variable(Ty::Int32, Variable(1));
    assert_eq!(width(&x), Ok(None));
    assert_eq!(
        width(&binary(
            Ty::Int32,
            MachineBinaryOp::Add,
            x.clone(),
            int32_literal(1)
        )),
        Ok(Some(CarrierWidth::Bits32))
    );
    assert_eq!(
        width(&binary(
            Ty::UInt64,
            MachineBinaryOp::Add,
            x,
            uint64_literal(1)
        )),
        Ok(Some(CarrierWidth::Bits64))
    );
    assert_eq!(
        width(&KernelTerm::machine_cast_shared(
            MachineCastSpelling::Int64From32,
            Ty::Int32,
            Ty::Int64,
            int32_literal(7)
        )),
        Ok(Some(CarrierWidth::Bits64))
    );
    assert_eq!(
        width(&machine_cast(Ty::UInt64, Ty::UInt128, uint64_literal(7))),
        Ok(Some(CarrierWidth::Bits128))
    );
}

#[test]
fn an_operand_of_the_wrong_width_is_reported_where_it_meets_its_operator() {
    let mixed = binary(
        MachineIntegerType::Int64,
        MachineBinaryOp::Add,
        int32_literal(1),
        int64_literal(2),
    );
    assert_eq!(
        width(&mixed),
        Err(WidthMismatch {
            site: "64-bit operator",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32,
        })
    );
    let arms = KernelTerm::machine_if_shared(
        Ty::Int32,
        [
            StoredConditionTerm::variable(Variable(3)).kernel_operand(),
            int32_literal(0),
            uint64_literal(0).with_machine_observation_type(Ty::Int32),
        ],
    );
    assert!(width(&arms).is_err());
}

#[test]
fn a_value_tag_and_its_term_agree_on_the_carrier() {
    assert_eq!(
        value_width_mismatch(&ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_root(
                int32_literal(0).with_machine_observation_type(Ty::UInt64)
            )
        )),
        Some(WidthMismatch {
            site: "ProgramValue::UInt64",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32,
        })
    );
    assert_eq!(value_width_mismatch(&ProgramValue::uint64_literal(0)), None);
    // A native narrow value has its own carrier.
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
    let signed = binary(
        MachineIntegerType::Int64,
        MachineBinaryOp::Add,
        crate::kernel::test_terms::int32_var(variable),
        int64_literal(1),
    );
    let unsigned = binary(
        MachineIntegerType::UInt64,
        MachineBinaryOp::Add,
        crate::kernel::test_terms::int32_var(variable),
        uint64_literal(1),
    );
    let values = [
        ProgramValue::Int64(RetainedInt64::from_test_root(signed)),
        ProgramValue::UInt64(RetainedUInt64::from_test_root(unsigned)),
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
fn nested_word_arguments_check_their_own_widths_without_opening_the_call() {
    use crate::kernel::WrittenWordSlot as Slot;
    let _session = crate::kernel::VerificationSession::enter();
    let malformed = machine_cast(Ty::UInt64, Ty::Int32, int32_literal(1));
    let nested = Slot::untyped_call(
        "inner".into(),
        [Slot::rewritten_argument(malformed).unwrap()],
    );
    let call = KernelTerm::written_word_call(Ty::Int32, "outer".into(), [nested]);
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        width(&call),
        Err(WidthMismatch {
            site: "MachineIntegerCast operand",
            expected: CarrierWidth::Bits64,
            found: CarrierWidth::Bits32
        })
    );
    assert!(!call.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn compound_widths_report_the_source_and_collect_selected_variable_widths_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let cast = KernelTerm::fixture_written_cast(Ty::UInt64, Ty::Int32, int32_literal(1));
    let choice = KernelTerm::fixture_written_choice(
        Ty::Int32,
        StoredConditionTerm::variable(Variable(1_048_152)),
        [int32_literal(1), uint64_literal(2)],
    );
    let id = Variable(1_048_153);
    let variable = machine_variable(Ty::Int32, id);
    let converted = KernelTerm::fixture_written_cast(Ty::Int32, Ty::UInt64, variable.clone());
    let selected = KernelTerm::fixture_written_choice(
        Ty::UInt64,
        StoredConditionTerm::variable(Variable(1_048_154)),
        [variable, uint64_literal(2)],
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        MachineOperandView::Shared(&cast).root_width(),
        Some(CarrierWidth::Bits32)
    );
    assert_eq!(MachineOperandView::Shared(&choice).root_width(), None);
    assert_eq!(
        MachineOperandView::Shared(&converted).root_width(),
        Some(CarrierWidth::Bits64)
    );
    assert_eq!(MachineOperandView::Shared(&selected).root_width(), None);
    for (input, site, expected, found) in [
        (
            &cast,
            "MachineIntegerCast operand",
            CarrierWidth::Bits64,
            CarrierWidth::Bits32,
        ),
        (
            &choice,
            "If arms",
            CarrierWidth::Bits32,
            CarrierWidth::Bits64,
        ),
    ] {
        assert_eq!(
            width(input),
            Err(WidthMismatch {
                site,
                expected,
                found
            })
        );
    }
    for (input, expected) in [
        (&converted, CarrierWidth::Bits32),
        (&selected, CarrierWidth::Bits64),
    ] {
        assert_eq!(width(input), Ok(Some(CarrierWidth::Bits64)));
        assert_eq!(
            collect_condition_variable_widths(|| width(input).err()),
            Ok(vec![(id, expected)])
        );
    }
    for input in [cast, choice, converted, selected] {
        assert!(!input.has_exported_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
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
        term_width(MachineOperandView::Shared(&valid)),
        Ok(Some(CarrierWidth::Bits32))
    );
    assert_eq!(
        term_width(MachineOperandView::Shared(&invalid)),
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
        term_width(MachineOperandView::Shared(&mismatch)),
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
    let c = |ty, bits| {
        let crate::kernel::WrittenWordSlot::Leaf(leaf, ..) =
            crate::kernel::WrittenWordSlot::rewritten_argument(int32_literal(bits)).unwrap()
        else {
            unreachable!()
        };
        KernelTerm::from_owned_machine_leaf(ty, leaf)
    };
    for word in [
        crate::kernel::test_terms::bool_literal_value(MachineIntegerType::Int32, 1),
        ProgramValue::Int8(
            crate::kernel::RetainedInt8::from_built_root(&c(Ty::Int8, 127)).unwrap(),
        ),
        ProgramValue::UInt8(
            crate::kernel::RetainedUInt8::from_built_root(&c(Ty::UInt8, 255)).unwrap(),
        ),
        ProgramValue::Int16(
            crate::kernel::RetainedInt16::from_built_root(&c(Ty::Int16, -32768i32 as u32)).unwrap(),
        ),
        ProgramValue::UInt16(
            crate::kernel::RetainedUInt16::from_built_root(&c(Ty::UInt16, 65535)).unwrap(),
        ),
    ] {
        assert!(value_mismatch(&word).is_some(), "{word:?}");
    }
}

/// The same order questions decide alike over `int32`, `int64` and
/// `uint64`: a chain, a chain to a constant bound, and a chain with a gap.
#[test]
fn order_chains_decide_alike_at_every_width() {
    for (base, format) in [Ty::Int32, Ty::Int64, Ty::UInt64].into_iter().enumerate() {
        let less = |a: KernelTerm, b: KernelTerm| {
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [&a, &b].map(MachineOperandView::Shared),
            )
        };
        let constant = |n| crate::kernel::test_terms::machine_literal(format, n);
        let v = |n: u64| machine_variable(format, Variable(997_000 + 100 * base as u64 + n));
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

#[test]
fn unsigned_wide_operators_require_wide_operands() {
    use crate::kernel::test_terms::machine_literal;
    use MachineIntegerType::{UInt64, UInt128};
    let x = machine_variable(UInt128, Variable(1));
    let y = machine_literal(UInt128, 1 << 127);
    for op in [
        MachineBinaryOp::Add,
        MachineBinaryOp::Subtract,
        MachineBinaryOp::Multiply,
        MachineBinaryOp::BitwiseAnd,
        MachineBinaryOp::BitwiseOr,
        MachineBinaryOp::BitwiseXor,
        MachineBinaryOp::ShiftLeft,
        MachineBinaryOp::ShiftRight,
    ] {
        assert_eq!(
            width(&binary(UInt128, op, x.clone(), y.clone())),
            Ok(Some(CarrierWidth::Bits128))
        );
        let wrong = machine_literal(UInt64, 1);
        assert!(width(&binary(UInt128, op, x.clone(), wrong.clone())).is_err());
        assert!(width(&binary(UInt128, op, wrong, y.clone())).is_err());
    }
    let complement =
        |arg| KernelTerm::machine_unary_shared(UInt128, MachineUnaryOp::BitwiseNot, arg);
    assert_eq!(width(&complement(x)), Ok(Some(CarrierWidth::Bits128)));
    assert_eq!(
        width(&complement(machine_literal(UInt64, 1))),
        Err(WidthMismatch {
            site: "128-bit operator",
            expected: CarrierWidth::Bits128,
            found: CarrierWidth::Bits64,
        })
    );
}

/// 128-bit division and checked signed products use mathematical terms.
#[test]
fn a_format_carrying_operator_at_a_format_without_such_nodes_is_refused() {
    let x = |format| machine_variable(format, Variable(1));
    // A narrow format has native sign-free operators (`narrow_tests`), but
    // no division.
    for (format, op) in [
        (MachineIntegerType::Int8, MachineBinaryOp::Divide),
        (MachineIntegerType::UInt16, MachineBinaryOp::Remainder),
        (MachineIntegerType::Int128, MachineBinaryOp::Add),
        (MachineIntegerType::UInt128, MachineBinaryOp::Divide),
    ] {
        let found = CarrierWidth::native(format);
        let binary = binary(format, op, x(format), x(format));
        assert_eq!(
            width(&binary),
            Err(WidthMismatch {
                site: "format-carrying binary operator",
                expected: CarrierWidth::Bits64,
                found,
            }),
            "{format:?}"
        );
        let unary = KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, x(format));
        if format == MachineIntegerType::Int128 {
            assert_eq!(
                width(&unary),
                Err(WidthMismatch {
                    site: "format-carrying unary operator",
                    expected: CarrierWidth::Bits64,
                    found,
                }),
                "{format:?}"
            );
        } else {
            // Both narrow and unsigned wide complements keep their own width.
            assert_eq!(width(&unary), Ok(Some(found)), "{format:?}");
        }
        // The refusal reaches a condition that reads the node, so the
        // per-context audit of an assumed fact rejects it too.
        let condition = crate::kernel::StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int64,
            CompareRelation::LessThan,
            [
                MachineOperandView::Shared(&binary),
                MachineOperandView::Shared(&int64_literal(0)),
            ],
        );
        assert!(condition_variable_widths(&condition).is_err(), "{format:?}");
    }
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let binary = binary(
            format,
            MachineBinaryOp::ShiftRight,
            x(format),
            int32_literal(3),
        );
        assert_eq!(width(&binary), Ok(Some(CarrierWidth::Bits64)));
    }
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        let binary = binary(
            format,
            MachineBinaryOp::ShiftRight,
            x(format),
            int32_literal(3),
        );
        assert_eq!(width(&binary), Ok(Some(CarrierWidth::Bits32)));
    }
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        let sum = binary(format, MachineBinaryOp::Add, x(format), x(format));
        assert_eq!(width(&sum), Ok(Some(CarrierWidth::Bits32)));
        let complement =
            KernelTerm::machine_unary_shared(format, MachineUnaryOp::BitwiseNot, x(format));
        assert_eq!(width(&complement), Ok(Some(CarrierWidth::Bits32)));
    }
}

#[test]
fn stored_shift_overflow_checks_the_left_width_and_allows_a_wide_count() {
    use crate::kernel::{KernelTerm, OverflowOperation};
    let _session = crate::kernel::VerificationSession::enter();
    let width = MachineIntegerType::Int32;
    let left = int32_literal(3);
    let right = int64_literal(5);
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
