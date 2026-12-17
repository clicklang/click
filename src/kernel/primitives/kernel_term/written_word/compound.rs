//! Typed fixtures for compound machine operands in retained call slots.

use super::*;

#[cfg(test)]
impl WrittenWordSlot {
    pub(in crate::kernel) fn fixture_match_arm(
        scrutinee: AlgebraicTerm,
        variant: &str,
        bindings: Vec<AlgebraicValue>,
        binding_names: BindingNames,
        body: KernelTerm,
    ) -> Self {
        Self::fixture_nested_matches([(scrutinee, variant, bindings, binding_names)], body)
    }

    pub(in crate::kernel::primitives::kernel_term) fn fixture_nested_matches<'a>(
        arms: impl IntoIterator<Item = (AlgebraicTerm, &'a str, Vec<AlgebraicValue>, BindingNames)>,
        mut body: KernelTerm,
    ) -> Self {
        let mut import = KernelTermImport::for_exact_field_inputs();
        for (scrutinee, variant, fields, names) in
            arms.into_iter().collect::<Vec<_>>().into_iter().rev()
        {
            let ty = body.ty().clone();
            let arm = KernelMatchArm::import(&mut import, variant, &fields, body, &names);
            body = KernelMatch::new(ty, import.algebraic(&scrutinee), vec![arm])
                .expect("machine match")
                .into_term();
        }
        Self::rewritten_argument(body).expect("machine match slot")
    }
}

impl KernelTerm {
    pub fn fixture_written_cast(
        from: MachineIntegerType,
        to: MachineIntegerType,
        value: KernelTerm,
    ) -> Self {
        Self::machine_cast_shared(
            MachineCastSpelling::Generic,
            from,
            to,
            value.with_machine_observation_type(from),
        )
    }

    pub fn fixture_written_choice(
        format: MachineIntegerType,
        guard: StoredConditionTerm,
        [yes, no]: [KernelTerm; 2],
    ) -> Self {
        Self::machine_if_shared(
            format,
            [
                guard.kernel_operand(),
                yes.with_machine_observation_type(format),
                no.with_machine_observation_type(format),
            ],
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{int32_fold_node, int32_literal, int32_variable};

    #[test]
    fn syntax_order_of_stored_matches_selects_the_scrutinee_before_the_body() {
        use crate::kernel::{AlgebraicTermNode, KernelMatch, machine_operand_syntax_cmp};
        use MachineIntegerType::Int32;
        let _session = crate::kernel::VerificationSession::enter();
        let make = |variable, body| {
            let mut value = KernelMatch::test_scrutinee(vec![]);
            value.node = AlgebraicTermNode::Variable(Variable(variable));
            let slot = WrittenWordSlot::fixture_match_arm(
                value,
                "Arm",
                vec![],
                Default::default(),
                int32_literal(body),
            );
            slot.opened(Int32)
        };
        let left = make(1_023_205, 2);
        let different = make(1_023_206, 1);
        let same = make(1_023_205, 1);
        let [a, b, c] = [&left, &different, &same].map(MachineOperandView::Shared);
        assert!(machine_operand_syntax_cmp(a, b).is_lt());
        for root in [&left, &different] {
            let KernelTermNode::Match(matched) = root.node() else {
                panic!("expected a match")
            };
            assert!(!root.has_exported_machine_leaf());
            assert!(!matched.arguments[1].has_exported_machine_leaf());
        }
        assert!(machine_operand_syntax_cmp(a, c).is_gt());
        assert!(!left.has_exported_machine_leaf() && !same.has_exported_machine_leaf());
    }

    #[test]
    fn syntax_order_of_different_operations_leaves_deep_arguments_unopened() {
        use crate::kernel::machine_operand_syntax_cmp;
        use MachineIntegerType::{Int32, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let work = [2, 256].map(|depth| {
            let cast = (0..depth).rev().fold(int32_literal(1), |root, index| {
                let (from, to) = if index % 2 == 0 {
                    (UInt32, Int32)
                } else {
                    (Int32, UInt32)
                };
                KernelTerm::fixture_written_cast(from, to, root)
            });
            let choice = KernelTerm::fixture_written_choice(
                Int32,
                StoredConditionTerm::variable(Variable(1_023_201)),
                [int32_literal(1), int32_literal(0)],
            );
            let [a, b] = [&cast, &choice].map(MachineOperandView::Shared);
            let (order, work) = crate::instrumentation::measure_deterministic_work(|| {
                [
                    machine_operand_syntax_cmp(a, b),
                    machine_operand_syntax_cmp(b, a),
                ]
            });
            assert_eq!(
                order,
                [std::cmp::Ordering::Greater, std::cmp::Ordering::Less]
            );
            assert!(!cast.has_exported_machine_leaf());
            assert!(!choice.has_exported_machine_leaf());
            work
        });
        assert_eq!(work[0], work[1]);
    }

    #[test]
    fn constant_selection_reads_only_the_chosen_branch_and_immediate_literal() {
        use KernelMachineLiteral as Literal;
        use MachineCastSpelling as Cast;
        use MachineIntegerType::{Int32, UInt64};

        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let read = |root: KernelTerm| {
            let value = root.machine_constant_reading().cloned();
            assert!(!root.has_exported_machine_leaf());
            value
        };
        // Preserve the high bits in the written input. Only arithmetic at
        // the declared source width selects its low word.
        let bits = (1u128 << 87) | u128::from(u32::MAX);
        let raw = KernelTerm::written_machine_literal(Int32, bits);
        assert_eq!(
            MachineOperandView::Shared(&raw).written_literal_bits(),
            Some((Int32, bits))
        );
        assert!(raw.machine_constant_reading().is_none());
        let low = raw.written_arithmetic_reading().unwrap().word32().unwrap();
        assert_eq!(low, u32::MAX);
        let literal = int32_literal(low);
        let choice = |guard: StoredConditionTerm, yes: KernelTerm, no: KernelTerm| {
            KernelTerm::machine_if_shared(UInt64, [guard.kernel_operand(), yes, no])
        };
        for (encoding, expected) in [
            (Cast::Int64From32, Literal::Int64(-1)),
            (Cast::Int64FromUInt32, Literal::Int64(i64::from(u32::MAX))),
            (Cast::UInt64From32, Literal::UInt64(u64::from(u32::MAX))),
            (Cast::UInt64FromInt32, Literal::UInt64(u64::MAX)),
        ] {
            let (source, target) = encoding.legacy_formats().unwrap();
            let cast = |root| KernelTerm::machine_cast_shared(encoding, source, target, root);
            let extended = cast(literal.clone());
            let unselected = choice(
                StoredConditionTerm::variable(Variable(997668)),
                extended.clone(),
                extended.clone(),
            );
            let selected = choice(StoredConditionTerm::constant(false), unselected, extended);
            assert_eq!(read(selected), Some(expected));
            let inner = KernelTerm::machine_if_shared(
                source,
                [
                    StoredConditionTerm::constant(true).kernel_operand(),
                    literal.clone(),
                    literal.clone(),
                ],
            );
            assert!(read(cast(inner)).is_none());
            assert!(read(cast(raw.clone())).is_none());
        }
        let unknown = choice(
            StoredConditionTerm::variable(Variable(997669)),
            raw.clone(),
            raw,
        );
        assert!(read(unknown).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn float_conversion_opens_choices_and_matches_but_keeps_integer_branches_opaque() {
        use MachineIntegerType::{Int32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let guard = StoredConditionTerm::variable(Variable(997666));
        let source = ProgramType::Float32;
        let value = WrittenWordSlot::untyped_call(
            "c_int32_to_float32".into(),
            [WrittenWordSlot::rewritten_argument(int32_variable(997667)).unwrap()],
        )
        .numeric_operand(source);
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let mut import = KernelTermImport::for_exact_field_inputs();
        let arm = KernelMatchArm::import(&mut import, "Arm", &[], value, &BindingNames::default());
        let matched = KernelMatch::new(
            KernelType::Program(source),
            import.algebraic(&scrutinee),
            vec![arm],
        )
        .unwrap()
        .into_term();
        let selection = KernelTerm::fixture_written_choice(
            Int32,
            guard.clone(),
            [int32_literal(7), int32_literal(9)],
        );
        let cast = KernelTerm::fixture_written_cast(Int32, UInt64, selection.clone());
        let opaque = WrittenWordSlot::rewritten_argument(cast.clone())
            .unwrap()
            .numeric_operand(source);
        let word = KernelTerm::conditional_raw(
            KernelType::Program(source),
            [guard.kernel_operand(), matched, opaque],
        );
        let call = KernelTerm::written_word_call(
            Int32,
            "c_float32_to_int32".into(),
            [WrittenWordSlot::Float(word.clone())],
        );
        let before = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::float_export_count(),
        );
        let opened = call.opened_written_machine().unwrap();
        let KernelTermNode::FloatConvert { operand, .. } = opened.node() else {
            panic!("conversion")
        };
        let KernelTermNode::If { arguments } = operand.node() else {
            panic!("conditional operand")
        };
        assert_eq!(arguments[0], guard.kernel_operand());
        let KernelTermNode::Match(matched) = arguments[1].node() else {
            panic!("match in true arm")
        };
        assert_eq!(matched.arms[0].variant, "Arm");
        assert_eq!(
            matched.arguments[1],
            KernelTerm::numeric_float_convert(
                ProgramType::Float32,
                ProgramType::Int32,
                int32_variable(997667)
            )
            .unwrap()
        );
        assert_eq!(operand, &word);
        let Some(WrittenWordSlot::Produced(other)) = arguments[2].node().written_word_slot() else {
            panic!("opaque integer branch");
        };
        assert_eq!(other.operand_root(), &cast);
        let KernelTermNode::MachineCast {
            source: Int32,
            destination: UInt64,
            operand,
            ..
        } = other.operand_root().node()
        else {
            panic!("retained cast")
        };
        assert_eq!(operand, &selection);
        assert!(!cast.has_exported_machine_leaf() && !selection.has_exported_machine_leaf());
        assert!(!call.node().written_call_has_native_output());
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count()
            ),
            before
        );
    }

    #[test]
    fn a_stored_fold_checks_bounds_before_value_widths_and_skips_opaque_match_arms() {
        use crate::kernel::test_terms::uint64_literal;
        use crate::kernel::{CarrierWidth, WidthMismatch, term_width};
        use MachineIntegerType::{Int32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let fold = |end: KernelTerm, initial| {
            int32_fold_node(
                int32_literal(0),
                end.with_machine_observation_type(Int32),
                initial,
                Variable(1_048_155),
                Variable(1_048_156),
                uint64_literal(4).with_machine_observation_type(Int32),
            )
        };
        let check = |root: KernelTerm| {
            let result = term_width(MachineOperandView::Shared(&root));
            assert!(!root.has_exported_machine_leaf());
            result
        };
        for (end, site) in [
            (uint64_literal(2), "RangeFold bounds"),
            (int32_literal(2), "RangeFold value"),
        ] {
            let input = fold(end, int32_literal(1));
            assert_eq!(
                check(input),
                Err(WidthMismatch {
                    site,
                    expected: CarrierWidth::Bits32,
                    found: CarrierWidth::Bits64
                })
            );
        }
        // The cast in the match arm would fail if it were inspected.
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let cast = KernelTerm::fixture_written_cast(UInt64, Int32, int32_literal(3));
        assert_eq!(
            check(cast.clone()),
            Err(WidthMismatch {
                site: "MachineIntegerCast operand",
                expected: CarrierWidth::Bits64,
                found: CarrierWidth::Bits32
            })
        );
        let matched = WrittenWordSlot::fixture_match_arm(
            scrutinee,
            "Arm",
            vec![],
            BindingNames::written(&[]),
            cast,
        )
        .opened(Int32);
        let parts = fold(int32_literal(2), matched);
        assert_eq!(check(parts), Ok(Some(CarrierWidth::Bits64)));
    }

    #[test]
    fn a_compound_stays_closed_until_its_head_matches_then_uses_its_own_width() {
        use MachineIntegerType::{Int32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let a = Variable(1_048_167);
        let i = Variable(1_048_168);
        let condition = StoredConditionTerm::variable(Variable(1_048_169));
        let body = KernelTerm::fixture_written_choice(
            Int32,
            condition.clone(),
            [int32_variable(a.0), int32_variable(i.0)],
        );
        let expression = int32_fold_node(
            int32_literal(3),
            int32_literal(9),
            int32_literal(0),
            a,
            i,
            body,
        );
        let input = KernelTerm::from_written_word_slot(
            UInt64,
            WrittenWordSlot::rewritten_argument(expression.clone()).unwrap(),
        );
        let view = MachineOperandView::Shared(&input);
        let exports = KernelTermExport::machine_export_count();
        assert!(view.cast().is_none());
        assert!(view.conditional_view().is_none());
        assert!(!expression.has_exported_machine_leaf());
        let (accumulator, item, [start, end, initial, body]) = view.fold().unwrap();
        assert_eq!((accumulator, item), (a, i));
        assert_eq!(
            [start, end, initial].map(|v| v.written_word32()),
            [Some(3), Some(9), Some(0)]
        );
        assert_eq!(expression.ty(), &KernelType::Program(Int32.program_type()));
        let (guard, [yes, no]) = body.conditional_view().unwrap();
        assert!(
            matches!(guard, BooleanOperandView::Shared(root) if root == &condition.kernel_operand())
        );
        assert_eq!(yes.variable(), Some(&a));
        assert_eq!(no.variable(), Some(&i));
        assert!(!expression.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn a_compound_opens_match_declarations_fold_bounds_and_cast_sources_in_order() {
        use MachineIntegerType::{Int32, UInt64};

        let _session = crate::kernel::VerificationSession::enter();
        let ty = crate::kernel::AlgebraicType::parameter("Item".into());
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer, ty.value_type()]);
        let index = KernelTerm::variable(KernelType::Integer, Variable(997661));
        let value = KernelTerm::variable(KernelType::Algebraic(ty), Variable(997665));
        let declaration = KernelMatchArm {
            variant: "Arm".into(),
            bindings: vec![index.clone(), value.clone()],
            binding_names: BindingNames::written(&["index".into(), "value".into()]),
        };
        let guard = StoredConditionTerm::variable(Variable(997662));
        let accumulator = Variable(997663);
        let item = Variable(997664);
        let body = KernelTerm::fixture_written_choice(
            Int32,
            guard.clone(),
            [int32_variable(accumulator.0), int32_variable(item.0)],
        );
        let fold = int32_fold_node(
            int32_literal(2),
            int32_literal(11),
            int32_literal(5),
            accumulator,
            item,
            body,
        );
        let matched = KernelMatch::new(
            KernelType::Program(ProgramType::Int32),
            KernelTermImport::for_exact_field_inputs().algebraic(&scrutinee),
            vec![(declaration, fold)],
        )
        .unwrap()
        .into_term();
        let outputs = || {
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::integer_export_count(),
                KernelTermExport::algebraic_export_count(),
                KernelMatch::scalar_output_count(),
            )
        };
        let before = outputs();
        let root = KernelTerm::fixture_written_cast(Int32, UInt64, matched);
        let slot = WrittenWordSlot::rewritten_argument(root.clone()).unwrap();
        let (Some(UInt64), MachineOperandView::Shared(selected)) = slot.argument() else {
            panic!("cast argument")
        };
        assert_eq!(selected, &root);
        assert!(std::ptr::eq(selected, slot.syntax_root().unwrap()));
        let KernelTermNode::MachineCast {
            source: Int32,
            destination: UInt64,
            operand,
            ..
        } = root.node()
        else {
            panic!("outer cast");
        };
        assert_eq!(operand.ty(), &KernelType::Program(ProgramType::Int32));
        let KernelTermNode::Match(matched) = operand.node() else {
            panic!("typed match");
        };
        assert_eq!(matched.arms[0].binding_names.get(0), Some("index"));
        assert_eq!(matched.arms[0].binding_names.get(1), Some("value"));
        assert_eq!(matched.arms[0].bindings, [index, value]);
        let KernelTermNode::Fold(fold) = matched.arguments[1].node() else {
            panic!("machine fold");
        };
        assert_eq!((fold.accumulator, fold.item), (accumulator, item));
        assert_eq!(
            fold.arguments[..3],
            [int32_literal(2), int32_literal(11), int32_literal(5)]
        );
        let KernelTermNode::If { arguments } = fold.arguments[3].node() else {
            panic!("conditional body");
        };
        assert_eq!(
            arguments,
            &[
                guard.kernel_operand(),
                int32_variable(accumulator.0),
                int32_variable(item.0)
            ]
        );
        assert!(!selected.has_exported_machine_leaf());
        assert_eq!(outputs(), before);
    }

    #[test]
    fn choice_arguments_keep_their_own_width_and_unchanged_sibling() {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let _session = crate::kernel::VerificationSession::enter();
        let from = int32_variable(997673);
        let to = int32_variable(997674);
        let wide = KernelTerm::machine_word(MachineIntegerType::UInt64, 1 << 47);
        let guard = StoredConditionTerm::variable(Variable(997675));
        let select = |root: &KernelTerm| {
            let choice = KernelTerm::fixture_written_choice(
                MachineIntegerType::UInt64,
                guard.clone(),
                [root.clone(), wide.clone()],
            );
            WrittenWordSlot::rewritten_argument(choice).unwrap()
        };
        let input = KernelTerm::written_word_call(
            MachineIntegerType::UInt8,
            "select".into(),
            [select(&from), select(&to)],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&input).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        let (
            _,
            [
                WrittenWordSlot::Produced(changed),
                WrittenWordSlot::Produced(sibling),
            ],
        ) = result.node().written_word_slots().unwrap()
        else {
            panic!("selection arguments")
        };
        let expected = KernelTerm::machine_if_shared(
            MachineIntegerType::UInt64,
            [
                guard.kernel_operand(),
                to.with_machine_observation_type(MachineIntegerType::UInt64),
                wide,
            ],
        );
        assert_eq!(changed.operand_root(), &expected);
        let (
            _,
            [
                WrittenWordSlot::Produced(first),
                WrittenWordSlot::Produced(second),
            ],
        ) = input.node().written_word_slots().unwrap()
        else {
            panic!("original selection arguments")
        };
        assert!(std::ptr::eq(sibling.operand_root(), second.operand_root()));
        let (_, words) = MachineOperandView::Shared(&input).word_call().unwrap();
        let (Some(MachineIntegerType::UInt64), MachineOperandView::Shared(selected)) =
            words.argument(1).unwrap()
        else {
            panic!("wide choice argument")
        };
        assert_eq!(selected, &expected);
        assert!(std::ptr::eq(selected, sibling.operand_root()));
        assert!(
            !first.operand_root().has_exported_machine_leaf()
                && !second.operand_root().has_exported_machine_leaf()
        );
        assert!(!input.node().written_call_has_native_output());
        assert!(!result.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn changing_one_arm_of_a_stored_choice_keeps_the_compound_output_cold() {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        let _session = crate::kernel::VerificationSession::enter();
        let from = int32_variable(997665);
        let to = int32_literal(19);
        let sibling = int32_literal(23);
        let guard = StoredConditionTerm::variable(Variable(997666));
        let format = MachineIntegerType::Int32;
        let root = KernelTerm::fixture_written_choice(
            format,
            guard.clone(),
            [from.clone(), sibling.clone()],
        );
        let before = KernelTermExport::machine_export_count();
        let other = int32_variable(997667);
        let mut absent = TermRewrite::for_bits_checked(&other, &to);
        assert_eq!(absent.shared_machine_operand(&root), Some(root.clone()));
        assert_eq!(absent.refusal(), None);
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(
            result,
            KernelTerm::machine_if_shared(format, [guard.kernel_operand(), to.clone(), sibling])
        );
        assert!(!root.has_exported_machine_leaf());
        assert!(!result.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }
}
