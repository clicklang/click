//! Checking-only simplification of retained machine operands. No lowering
//! path uses these fact-dependent readings.
use super::*;
use crate::kernel::machine_integer::comparison::condition_for_operand_views;
use crate::kernel::{
    KernelTerm, KernelTermNode, KernelType, MachineOperandView as V, SharedMachineIntegerTerm as S,
};

/// A constant at `format`, as a retained machine literal.
fn literal(format: MachineIntegerType, bits: u128) -> S {
    S::from_shared(format, KernelTerm::machine_word(format, bits)).expect("machine literal")
}

impl PureFactContext {
    /// The native simplifier's rules on a shared DAG. A query memo ensures that
    /// common children are inspected once under this fixed fact context.
    pub(in crate::kernel) fn simplify_machine_operand_under_assumptions(
        &self,
        operand: V<'_>,
        format: MachineIntegerType,
    ) -> S {
        fn walk(
            facts: &PureFactContext,
            operand: V<'_>,
            format: MachineIntegerType,
            preserve_written: bool,
            memo: &mut BTreeMap<(u64, MachineIntegerType, bool), S>,
        ) -> S {
            let V::Shared(root) = operand else {
                let V::Old(term) = operand else {
                    unreachable!()
                };
                return S::intern(format, facts.simplify_bitvector_under_assumptions(term));
            };
            let key = (root.id(), format, preserve_written);
            if let Some(value) = memo.get(&key) {
                return value.clone();
            }
            crate::instrumentation::record_deterministic_work(1);
            if let KernelTermNode::Fold(fold) = root.node()
                && let Some(result) = fold.trivial_int32_result()
            {
                let value = walk(facts, V::Shared(&result), format, preserve_written, memo);
                memo.insert(key, value.clone());
                return value;
            }
            let retain = |root: KernelTerm| {
                if preserve_written {
                    S::from_shared(format, root.with_machine_observation_type(format))
                        .expect("typed written argument")
                } else {
                    V::Shared(&root).retain(format)
                }
            };
            let node =
                |value: &S| KernelTerm::retained_machine_operand(value.ty(), value.operand_view());
            // The scalar classes hold 32-bit words: their constant says nothing
            // about the other bits of a wider or narrower observation.
            let word32 = matches!(
                format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            );
            let result = if word32
                && let Some(bits) = facts.equality_graph.direct_scalar_constant(operand)
            {
                literal(format, u128::from(bits))
            } else if let KernelTermNode::BoolCast { operand, .. } = root.node() {
                match facts.decide_boolean_operand(BooleanOperandView::Shared(operand)) {
                    Some(truth) => literal(format, u128::from(truth)),
                    None => retain(root.clone()),
                }
            } else if matches!(
                root.node(),
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::Call { .. }
            ) || root.captured_machine_application().is_some()
            {
                // Exact class substitution above may settle an opaque call.
                // Otherwise its written application stays intact through checking.
                retain(root.clone())
            } else if let Some(native) = root.machine_conversion_leaf() {
                S::intern(format, facts.simplify_bitvector_under_assumptions(native))
            } else if let Some(carrier) = facts.narrowed_cast_carrier_view(operand) {
                walk(
                    facts,
                    carrier.operand_view(),
                    format,
                    preserve_written,
                    memo,
                )
            } else {
                match root.node() {
                    KernelTermNode::Match(_) => retain(root.clone()),
                    KernelTermNode::MachineWordCall { name, arguments } => {
                        let arguments = arguments
                            .iter()
                            .map(|argument| {
                                if let KernelType::Program(ty) = argument.ty()
                                    && let Some(format) = MachineIntegerType::from_program_type(*ty)
                                {
                                    // A numeric observation can normalize a read within
                                    // the argument. The call retains its written producer.
                                    return node(&walk(
                                        facts,
                                        V::Shared(argument),
                                        format,
                                        true,
                                        memo,
                                    ));
                                }
                                argument.clone()
                            })
                            .collect();
                        S::from_shared(
                            format,
                            KernelTerm::machine_word_call(format, name.clone(), arguments),
                        )
                        .expect("typed word call")
                    }
                    KernelTermNode::Fold(fold) => {
                        // Only the bounds and seed see facts about outer variables.
                        // The same IDs in the callback can name its two binders.
                        let [start, end, initial, body] = &fold.arguments;
                        let [start, end, initial] = [start, end, initial].map(|child| {
                            node(&walk(
                                facts,
                                V::Shared(child),
                                MachineIntegerType::Int32,
                                preserve_written,
                                memo,
                            ))
                        });
                        let arguments = [start, end, initial, body.clone()];
                        let fold = crate::kernel::KernelFold {
                            index: fold.index,
                            accumulator: fold.accumulator,
                            item: fold.item,
                            arguments,
                            names: fold.names.clone(),
                        };
                        retain(fold.simplify_machine().unwrap_or_else(|| fold.into_term()))
                    }
                    KernelTermNode::If { arguments } => {
                        match facts
                            .decide_boolean_operand(BooleanOperandView::Shared(&arguments[0]))
                        {
                            Some(value) => walk(
                                facts,
                                V::Shared(&arguments[if value { 1 } else { 2 }]),
                                format,
                                preserve_written,
                                memo,
                            ),
                            None => {
                                let left = node(&walk(
                                    facts,
                                    V::Shared(&arguments[1]),
                                    format,
                                    preserve_written,
                                    memo,
                                ));
                                let right = node(&walk(
                                    facts,
                                    V::Shared(&arguments[2]),
                                    format,
                                    preserve_written,
                                    memo,
                                ));
                                retain(
                                    if crate::kernel::shared_machine_syntax_equal(&left, &right) {
                                        left
                                    } else {
                                        KernelTerm::machine_if_shared(
                                            format,
                                            [arguments[0].clone(), left, right],
                                        )
                                    },
                                )
                            }
                        }
                    }
                    KernelTermNode::MachineBinary {
                        format: op_format,
                        operator,
                        arguments: [a, b],
                    } => {
                        let a = walk(facts, V::Shared(a), *op_format, preserve_written, memo);
                        let count_format = V::Shared(b).binary_right_format(*operator, *op_format);
                        let b = walk(facts, V::Shared(b), count_format, preserve_written, memo);
                        let children = [node(&a), node(&b)];
                        let operator = KernelTerm::machine_binary_shared(
                            *op_format,
                            *operator,
                            children.clone(),
                        );
                        retain(crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(&operator, &children).unwrap_or(operator))
                    }
                    KernelTermNode::MachineUnary {
                        format: op_format,
                        operator,
                        operand: child,
                    } => {
                        let child =
                            walk(facts, V::Shared(child), *op_format, preserve_written, memo);
                        let child = node(&child);
                        let unary =
                            KernelTerm::machine_unary_shared(*op_format, *operator, child.clone());
                        retain(crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
                            &unary, std::slice::from_ref(&child),
                        ).unwrap_or(unary))
                    }
                    KernelTermNode::MachineCast {
                        encoding,
                        source,
                        destination,
                        operand: child,
                    } => {
                        if *encoding == MachineCastSpelling::UInt32From64
                            && let Some(bits) =
                                facts.wide_constant_from_equalities_view(V::Shared(child))
                        {
                            literal(format, u128::from(bits as u32))
                        } else {
                            let child =
                                walk(facts, V::Shared(child), *source, preserve_written, memo);
                            let child = node(&child);
                            retain(if *encoding == MachineCastSpelling::Generic {
                                child.checking_machine_cast(*source, *destination)
                            } else {
                                child.checking_legacy_machine_conversion(*source, *destination)
                            })
                        }
                    }
                    _ => retain(root.clone()),
                }
            };
            memo.insert(key, result.clone());
            result
        }
        walk(self, operand, format, false, &mut BTreeMap::new())
    }

    /// The same widened-narrowing rule as `narrowed_cast_carrier`, retaining
    /// the selected carrier and expressing its existing bounds as views.
    fn narrowed_cast_carrier_view(&self, term: V<'_>) -> Option<S> {
        let (_, narrowed) = term.narrow_widening32_operand()?;
        let (MachineCastSpelling::Generic, source, destination, value) = narrowed.cast()? else {
            return None;
        };
        let bits = destination.format().bits();
        let source_bits = source.format().bits();
        if !matches!(bits, 8 | 16)
            || destination.format().contains(source.format())
            || source_bits > 64
        {
            return None;
        }
        let (lo, hi) = if destination.format().is_signed() {
            (-(1i64 << (bits - 1)), (1i64 << (bits - 1)) - 1)
        } else {
            (0, (1i64 << bits) - 1)
        };
        let source_signed = source.format().is_signed();
        let needs_lower = source_signed && -(1i128 << (source_bits - 1)) < i128::from(lo);
        let source_max = if source_signed {
            (1i128 << (source_bits - 1)) - 1
        } else {
            (1i128 << source_bits) - 1
        };
        let needs_upper = source_max > i128::from(hi);
        let original = KernelTerm::retained_machine_operand(source, value);
        let carrier = if source_bits < 32 {
            original.checking_machine_cast(source, MachineIntegerType::Int32)
        } else {
            original
        };
        let bound = |format: MachineIntegerType, relation, n: i64| {
            let literal = if matches!(
                format,
                MachineIntegerType::Int64 | MachineIntegerType::UInt64
            ) {
                KernelTerm::machine_word(format, u128::from(n as u64))
            } else {
                KernelTerm::machine_word(format, u128::from(n as u32))
            };
            self.decide_boolean_operand(
                condition_for_operand_views(
                    format,
                    relation,
                    [V::Shared(&carrier), V::Shared(&literal)],
                )
                .producer_view(),
            ) == Some(true)
        };
        let format = if source_bits < 32 {
            MachineIntegerType::Int32
        } else {
            source
        };
        if needs_lower && !bound(format, CompareRelation::GreaterEqual, lo) {
            return None;
        }
        if needs_upper
            && !(bound(format, CompareRelation::LessEqual, hi)
                || (matches!(
                    source,
                    MachineIntegerType::UInt8 | MachineIntegerType::UInt16
                ) && bound(MachineIntegerType::UInt32, CompareRelation::LessEqual, hi)))
        {
            return None;
        }
        let carrier = if source_bits == 64 {
            carrier.checking_legacy_machine_conversion(source, MachineIntegerType::UInt32)
        } else {
            carrier
        };
        Some(V::Shared(&carrier).retain(MachineIntegerType::Int32))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{
        KernelTermExport, MachineBinaryOp as B, MachineIntegerType as T, Variable,
    };

    fn int32_variable(id: u64) -> KernelTerm {
        KernelTerm::variable(KernelType::Program(T::Int32.program_type()), Variable(id))
    }

    fn int32(bits: u32) -> KernelTerm {
        KernelTerm::machine_word(T::Int32, u128::from(bits))
    }

    fn int32_relation(
        relation: CompareRelation,
        left: &KernelTerm,
        right: &KernelTerm,
    ) -> StoredConditionTerm {
        StoredConditionTerm::word32_compare_views(
            T::Int32,
            relation,
            [V::Shared(left), V::Shared(right)],
        )
    }

    fn int32_binary(op: B, left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
        KernelTerm::machine_binary_shared(T::Int32, op, [left.clone(), right.clone()])
    }

    #[test]
    fn checking_an_opaque_mixed_call_keeps_its_original_application() {
        use crate::kernel::{ExecutionState, KernelTermImport, SharedPureApplication};

        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let cell = Address::symbolic(Variable(995_764));
        let read = crate::kernel::KernelMemoryRead::at(point.clone(), &cell)
            .scalar_operand(MachineIntegerType::UInt16, LoadKind::UInt16);
        let arguments = [
            PureFunctionArgument::SharedMachine(
                S::from_shared(MachineIntegerType::UInt16, read.clone()).expect("typed read"),
            ),
            PureFunctionArgument::Value(ProgramValue::UInt16(
                crate::kernel::RetainedUInt16::from_read(
                    crate::kernel::KernelMemoryRead::at(point.clone(), &cell)
                        .written_read(LoadKind::UInt16),
                )
                .expect("registered read"),
            )),
        ];
        for (argument, captured) in arguments.into_iter().zip([true, false]) {
            let application = SharedPureApplication::intern_fixture(
                "opaque_checked_scalar".into(),
                vec![
                    argument,
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                ],
            );
            let root = KernelTermImport::default().machine_call(format, &application);
            assert_eq!(root.captured_machine_application().is_some(), captured);
            let exports = KernelTermExport::machine_export_count();
            let value = PureFactContext::new()
                .simplify_machine_operand_under_assumptions(V::Shared(&root), format);
            assert_eq!(value.ty(), format);
            assert_eq!(value.shared_operand(), Some(&root));
            if !captured {
                let (read_point, address, kind) = V::Shared(&root.children()[0])
                    .written_read_point()
                    .expect("exact call argument read");
                assert!(read_point.written_read_key() == point.written_read_key());
                assert_eq!((address, kind), (cell.clone(), LoadKind::UInt16));
                assert!(!root.has_cached_machine_leaf());
            }
            assert!(!application.has_native_call_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn machine_fold_checks_outer_facts_only_outside_its_callback() {
        let _session = crate::kernel::VerificationSession::enter();
        let accumulator = Variable(1017103);
        let item = Variable(1017104);
        let var = |variable: Variable| {
            KernelTerm::variable(KernelType::Program(T::Int32.program_type()), variable)
        };
        let facts = PureFactContext::new()
            .assume_condition_field(
                int32_relation(CompareRelation::Equal, &var(accumulator), &int32(2)),
                true,
            )
            .assume_condition_field(
                int32_relation(CompareRelation::Equal, &var(item), &int32(3)),
                true,
            );
        let root = crate::kernel::KernelFold::new(
            crate::kernel::KernelFoldIndex::Int32,
            accumulator,
            item,
            [
                var(accumulator),
                var(item),
                var(item),
                int32_binary(B::Subtract, &var(accumulator), &var(item)),
            ],
        )
        .unwrap()
        .into_term();
        let value = facts.simplify_machine_operand_under_assumptions(V::Shared(&root), T::Int32);
        assert_eq!(value.operand_view().word32_constant(), Some(1));
    }

    #[test]
    fn conditional_simplification_keeps_conversion_arms_and_uses_guard_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        let guard = KernelTerm::variable(crate::kernel::KernelType::Bool, Variable(1017108));
        let condition = StoredConditionTerm::from_root(guard.clone()).unwrap();
        let yes = KernelTerm::bool_cast(T::Int32, guard.clone()).unwrap();
        let no = KernelTerm::integer_to_machine(T::Int32, KernelTerm::integer_literal(9.into()))
            .unwrap();
        let choice = KernelTerm::machine_if_shared(T::Int32, [guard, yes, no.clone()]);
        let empty = PureFactContext::new();
        let simplify = |facts: &PureFactContext| {
            facts.simplify_machine_operand_under_assumptions(V::Shared(&choice), T::Int32)
        };
        let unknown = simplify(&empty);
        assert_eq!(unknown.shared_operand(), Some(&choice));
        let false_path = empty
            .clone()
            .assume_condition_field(condition.clone(), false);
        let true_path = empty.assume_condition_field(condition, true);
        assert_eq!(simplify(&false_path).shared_operand(), Some(&no));
        assert_eq!(
            simplify(&true_path).operand_view().word32_constant(),
            Some(1)
        );
    }

    #[test]
    fn simplifying_bitwise_operands_with_zero_applies_the_checked_word_constructor() {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let a = int32_variable(1017191);
        let zero = int32(0);
        for (op, expected) in [
            (B::BitwiseAnd, zero.clone()),
            (B::BitwiseOr, a.clone()),
            (B::BitwiseXor, a.clone()),
        ] {
            let root = int32_binary(op, &a, &zero);
            let exports = KernelTermExport::machine_export_count();
            let simplified =
                facts.simplify_machine_operand_under_assumptions(V::Shared(&root), T::Int32);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(
                simplified
                    .operand_view()
                    .same_predicate_operand(V::Shared(&expected)),
                "{op:?}"
            );
        }
    }

    #[test]
    fn checking_a_typed_word_call_simplifies_arguments_at_their_own_formats() {
        use crate::kernel::ExecutionState;

        let _session = crate::kernel::VerificationSession::enter();
        let x = Variable(1017182);
        let variable = KernelTerm::variable(KernelType::Program(T::Int32.program_type()), x);
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let cell = Address::symbolic(Variable(1017183));
        let sibling = crate::kernel::KernelMemoryRead::at(point.clone(), &cell)
            .scalar_operand(T::UInt16, LoadKind::UInt16);
        let nested =
            KernelTerm::machine_word_call(T::Int16, "inner".into(), vec![variable.clone()]);
        let root = KernelTerm::machine_word_call(
            T::UInt64,
            "outer".into(),
            vec![nested.clone(), sibling.clone()],
        );
        let facts = PureFactContext::new().assume_condition_field(
            int32_relation(CompareRelation::Equal, &variable, &int32(7)),
            true,
        );

        let exports = KernelTermExport::machine_export_count();
        let value = facts.simplify_machine_operand_under_assumptions(V::Shared(&root), T::UInt64);
        let result = value.written_root().expect("retained written call");
        let KernelTermNode::MachineWordCall { name, arguments } = result.node() else {
            panic!("expected a typed word call");
        };
        assert_eq!(value.ty(), T::UInt64);
        assert_eq!(name, "outer");
        let [inner, retained_read] = arguments.as_slice() else {
            panic!("expected the two original slots");
        };
        assert_eq!(retained_read, &sibling);
        assert_eq!(
            retained_read.ty(),
            &KernelType::Program(T::UInt16.program_type())
        );
        let (read_point, address, kind) = V::Shared(retained_read)
            .written_read_point()
            .expect("exact call argument read");
        assert!(read_point.written_read_key() == point.written_read_key());
        assert_eq!((address, kind), (cell, LoadKind::UInt16));
        assert_eq!(inner.ty(), &KernelType::Program(T::Int16.program_type()));
        let KernelTermNode::MachineWordCall { name, arguments } = inner.node() else {
            panic!("expected a nested typed word call");
        };
        assert_eq!(name, "inner");
        let [argument] = arguments.as_slice() else {
            panic!("expected the original nested slot");
        };
        assert_eq!(argument.ty(), &KernelType::Program(T::Int32.program_type()));
        assert_eq!(V::Shared(argument).word32_constant(), Some(7));
        for term in [&root, result, &nested, inner] {
            assert!(!term.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn simplifying_a_shift_reuses_its_independently_typed_count() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |format: T, id| {
            KernelTerm::variable(
                crate::kernel::KernelType::Program(format.program_type()),
                Variable(id),
            )
        };
        for (format, count_format) in [(T::Int32, T::UInt64), (T::UInt64, T::Int32)] {
            let count = variable(count_format, 1017181);
            let shift = KernelTerm::machine_binary_shared(
                format,
                B::ShiftRight,
                [variable(format, 1017180), count.clone()],
            );
            let before = KernelTermExport::machine_export_count();
            let result = PureFactContext::new()
                .simplify_machine_operand_under_assumptions(V::Shared(&shift), format);
            let (_, B::ShiftRight, [_, V::Shared(actual)]) =
                result.operand_view().binary().unwrap()
            else {
                panic!("expected a retained shift");
            };
            assert_eq!(actual, &count);
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    /// Expected values are the native simplifier's answers for the same
    /// cases and contexts before it was removed: `None` keeps the input.
    #[test]
    fn shared_checking_simplification_folds_operands_known_from_facts() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = int32_variable(1017101);
        let y = int32_variable(1017102);
        let narrow = KernelTerm::retained_machine_operand(T::Int32, V::Shared(&x))
            .checking_machine_cast(T::Int32, T::Int8)
            .checking_machine_cast(T::Int8, T::Int32);
        let sum = int32_binary(B::Add, &x, &y);
        let guard = int32_relation(CompareRelation::Equal, &x, &int32(5));
        let cases = [
            int32_binary(B::Add, &x, &int32(0)),
            sum.clone(),
            int32_binary(B::Multiply, &int32_binary(B::Add, &x, &int32(2)), &y),
            KernelTerm::machine_binary_shared(T::UInt32, B::Divide, [x.clone(), y.clone()]),
            int32_binary(B::ShiftLeft, &x, &int32(1)),
            KernelTerm::machine_unary_shared(
                T::Int32,
                crate::kernel::MachineUnaryOp::BitwiseNot,
                x.clone(),
            ),
            narrow,
            KernelTerm::machine_if_shared(
                T::Int32,
                [
                    guard.kernel_operand(),
                    int32_binary(B::Add, &x, &int32(1)),
                    y.clone(),
                ],
            ),
        ];
        #[derive(Clone, Copy)]
        enum Expected {
            Unchanged,
            X,
            Word(u32),
        }
        use Expected::{Unchanged as U, Word as W, X};
        let empty = PureFactContext::new();
        let exact = empty
            .clone()
            .assume_condition_field(guard.clone(), true)
            .assume_condition_field(int32_relation(CompareRelation::Equal, &y, &int32(3)), true);
        let bounded = empty
            .clone()
            .assume_condition_field(
                int32_relation(CompareRelation::GreaterEqual, &x, &int32((-128i32) as u32)),
                true,
            )
            .assume_condition_field(
                int32_relation(CompareRelation::LessEqual, &x, &int32(127)),
                true,
            );
        let compound = empty.clone().assume_condition_field(
            int32_relation(CompareRelation::Equal, &sum, &int32(9)),
            true,
        );
        let table: [(&str, PureFactContext, [Expected; 8]); 4] = [
            ("empty", empty, [X, U, U, U, U, U, U, U]),
            (
                "exact",
                exact,
                [W(5), W(8), W(21), W(1), W(10), W(!5), W(5), W(6)],
            ),
            ("bounded", bounded, [X, U, U, U, U, U, X, U]),
            ("compound", compound, [X, W(9), U, U, U, U, U, U]),
        ];
        for (name, facts, expected) in table {
            for (index, (term, expected)) in cases.iter().zip(expected).enumerate() {
                let exports = KernelTermExport::machine_export_count();
                let actual =
                    facts.simplify_machine_operand_under_assumptions(V::Shared(term), T::Int32);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let view = actual.operand_view();
                let matches = match expected {
                    U => view.same_predicate_operand(V::Shared(term)),
                    X => view.same_predicate_operand(V::Shared(&x)),
                    W(bits) => view.word32_constant() == Some(bits),
                };
                assert!(matches, "{name} case {index}: {term:?} => {actual:?}");
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        use super::*;
        include!(
            "../../../scaling_tests/kernel/assumptions/condition_reasoning/shared_simplification.rs"
        );
    }
}
