//! Scoped rewriting of retained fold payloads.
use super::*;

impl TermRewrite<'_> {
    pub(crate) fn retained_fold(
        &mut self,
        fold: &KernelFold,
    ) -> Result<KernelFold, RewriteRefusal> {
        let result = self.retained_fold_in(fold);
        self.refusal_observed.set(true);
        result
    }

    pub(super) fn retained_fold_in(
        &mut self,
        fold: &KernelFold,
    ) -> Result<KernelFold, RewriteRefusal> {
        let result = if fold.result_type() == &KernelType::Integer {
            self.retained_integer_fold(fold)
        } else {
            self.retained_machine_fold(fold)
        };
        if let Some(refusal) = self.refusal_status() {
            return Err(refusal);
        }
        result.ok_or(RewriteRefusal::UnsupportedScope)
    }

    fn retained_machine_fold(&mut self, fold: &KernelFold) -> Option<KernelFold> {
        self.ensure_replacement_carriers();
        if !self.source_variables_reserved {
            let mut variables = self.new_carrier_variables();
            variables.program_values.insert(fold.accumulator);
            variables.program_values.insert(fold.item);
            for child in &fold.arguments {
                collect_machine_operand_carriers(child, &mut variables);
                if variables.exhausted() {
                    break;
                }
            }
            self.reserve_source_variables(variables);
        }
        if self.checked_work_exhausted() {
            return None;
        }
        // The first three children are outside the body binders.
        let start = self.shared_machine_operand(&fold.arguments[0])?;
        let end = self.shared_machine_operand(&fold.arguments[1])?;
        let initial = self.shared_machine_operand(&fold.arguments[2])?;
        let saved_scope_id = self.scope_id;
        let saved_shadowed = self.integer_shadowed;
        let mut changes = Vec::new();
        let result = (|| {
            let accumulator = self.rewrite_program_binder(fold.accumulator, &mut changes)?;
            let item = self.rewrite_program_binder(fold.item, &mut changes)?;
            let body = if self.conditions.is_some() {
                fold.arguments[3].clone()
            } else {
                self.shared_machine_operand(&fold.arguments[3])?
            };
            Some(KernelFold {
                index: fold.index,
                accumulator,
                item,
                arguments: [start, end, initial, body],
                names: fold.names.clone(),
            })
        })();
        self.restore_scope(&changes, saved_scope_id, saved_shadowed);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{
        int32_add, int32_index, int32_literal, int32_read, int32_value, int32_var, machine_if,
    };

    #[test]
    fn mixed_integer_call_replay_preserves_slots_inside_fold_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let source = int32_var(Variable(225));
        let item = Variable(226);
        let replacement = int32_var(item);
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_indexed_cell_read();
        let read = int32_read(point.clone(), Address::symbolic(Variable(227)));
        let application = SharedPureApplication::retained_slot_fixture(
            "mixed_integer_body".into(),
            &[
                crate::kernel::ApplicationSlot::scalar_fixture(int32_value(source.clone())),
                crate::kernel::ApplicationSlot::new(PureFunctionArgument::from(int32_index(
                    replacement.clone(),
                ))),
                crate::kernel::ApplicationSlot::scalar_fixture(int32_value(read)),
            ],
            crate::kernel::DeclaredResultType::none(),
        );
        let body =
            SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(application.clone()));
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(228),
            item,
            [
                KernelTerm::int32_literal(0),
                KernelTerm::int32_literal(4),
                KernelTerm::integer_literal(0.into()),
                body.root().clone(),
            ],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let mut replay = TermRewrite::for_bits_checked(&source, &replacement);
        let result = replay.retained_fold(&fold).unwrap();
        assert_ne!(result.item, item);
        let rewritten = result.arguments[3].integer_application().unwrap();
        assert_ne!(rewritten.payload_id(), application.payload_id());
        assert!(!rewritten.has_written_scalar_argument_output(0));
        assert!(!rewritten.has_written_scalar_argument_output(2));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let boxed = rewritten
            .written_machine_argument(0)
            .unwrap()
            .producer_root()
            .unwrap();
        assert_eq!(MachineOperandView::Shared(&boxed).variable(), Some(&item));
        let Some(PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(bound))) =
            rewritten.descriptor_argument(1)
        else {
            panic!("shared machine argument at original index");
        };
        assert_eq!(bound.operand_view().variable(), Some(&result.item));
        let actual_read = rewritten
            .written_machine_argument(2)
            .unwrap()
            .producer_root()
            .unwrap();
        let source_read = application
            .written_machine_argument(2)
            .unwrap()
            .producer_root()
            .unwrap();
        assert_eq!(actual_read.id(), source_read.id());
        let (actual_point, _, _) = MachineOperandView::Shared(&actual_read)
            .written_read_point()
            .unwrap();
        assert!(actual_point.written_read_key() == point.written_read_key());

        let mut checked = TermRewrite::for_bits_checked(&source, &replacement);
        let refused =
            crate::instrumentation::with_run_work_limit(1, || checked.retained_fold(&fold));
        assert_eq!(refused, Err(RewriteRefusal::WorkExhausted));
    }

    #[test]
    fn machine_fold_rewrites_free_inputs_and_renames_only_a_captured_binder() {
        let _session = VerificationSession::enter();
        let source = int32_var(Variable(31));
        let accumulator = Variable(32);
        let item = Variable(33);
        let initial = int32_var(accumulator);
        let fold = KernelFold::new(
            KernelFoldIndex::Int32,
            accumulator,
            item,
            [
                source.clone(),
                int32_literal(9),
                initial.clone(),
                int32_add(source.clone(), initial.clone()),
            ],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        for replacement in [int32_literal(7), initial.clone()] {
            let mut rewrite = TermRewrite::for_bits(&source, &replacement);
            let actual = rewrite.retained_fold(&fold).unwrap();
            assert_eq!(actual.accumulator != accumulator, replacement == initial);
            assert_ne!(actual.accumulator, item);
            assert_eq!(actual.item, item);
            assert_eq!(actual.index, KernelFoldIndex::Int32);
            assert_eq!(
                actual.arguments,
                [
                    replacement.clone(),
                    int32_literal(9),
                    initial.clone(),
                    int32_add(replacement.clone(), int32_var(actual.accumulator)),
                ]
            );
            assert!(rewrite.scope.program_values.is_empty());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn common_fold_pointer_transport_preserves_state_and_condition_scope() {
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let source = Variable(55);
        let replacement = Address::symbolic(Variable(56));
        let point = ProgramPoint::at(&crate::kernel::intern_memory_ref(&memory));
        let fold = |initial: KernelTerm, body| {
            KernelFold::new(
                KernelFoldIndex::Int32,
                Variable(57),
                Variable(58),
                [int32_literal(0), int32_literal(9), initial, body],
            )
            .unwrap()
        };
        let read = int32_read(point.clone(), Address::symbolic(source));
        let input = fold(read.clone(), read);
        let exports = KernelTermExport::machine_export_count();
        let mut transport = TermRewrite::for_pointer_variable(source, &replacement);
        let result = transport.retained_fold(&input).unwrap();
        let expected = int32_read(point.clone(), replacement.clone());
        assert_eq!(result, fold(expected.clone(), expected));
        let (state, pointer, kind) = result.arguments[3].borrowed_read_descriptor().unwrap();
        assert_eq!(state, &point);
        assert_eq!(pointer, &replacement);
        assert_eq!(kind, LoadKind::Int32);

        let condition = StoredConditionTerm::variable(Variable(59));
        let conditional = machine_if(&condition, int32_literal(1), int32_literal(2));
        let input = fold(conditional.clone(), conditional.clone());
        let conditions = HashMap::from([(condition, true)]);
        let native_conditions = HashMap::new();
        let mut rewrite = TermRewrite::for_decided_guards(&native_conditions, &conditions);
        let result = rewrite.retained_fold(&input).unwrap();
        assert_eq!(result, fold(int32_literal(1), conditional));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_integer_fold_rewrites_endpoints_outside_the_body_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let from = Variable(40);
        let accumulator = Variable(41);
        let item = Variable(42);
        let var = |id| KernelTerm::variable(KernelType::Integer, id);
        let body = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![var(from), var(accumulator)],
        )
        .unwrap();
        let fold = KernelFold::new(
            KernelFoldIndex::Integer,
            accumulator,
            item,
            [var(from), var(accumulator), var(from), body],
        )
        .unwrap();
        let replacement = IntegerTerm::Variable(accumulator);
        let renamings = BTreeMap::new();
        let mut rewrite = TermRewrite::for_integer_variables(from, &replacement, false, &renamings);
        let rewritten = rewrite.retained_fold(&fold).unwrap();
        let [start, end, initial, body] = rewritten.arguments;
        assert_eq!(
            [start, end, initial],
            [var(accumulator), var(accumulator), var(accumulator)]
        );
        assert_ne!(rewritten.accumulator, accumulator);
        assert_eq!(rewritten.item, item);
        let expected = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![var(accumulator), var(rewritten.accumulator)],
        )
        .unwrap();
        assert_eq!(body, expected);
    }

    #[test]
    fn common_integer_fold_rewrite_matches_native_ranges_capture_and_refusal() {
        for index in [
            KernelFoldIndex::Int32,
            KernelFoldIndex::UInt64,
            KernelFoldIndex::Integer,
        ] {
            let bounds = if index == KernelFoldIndex::Integer {
                [
                    KernelTerm::integer_literal(0.into()),
                    KernelTerm::integer_literal(9.into()),
                ]
            } else {
                let format = if index == KernelFoldIndex::Int32 {
                    MachineIntegerType::Int32
                } else {
                    MachineIntegerType::UInt64
                };
                [0, 9].map(|v| int32_literal(v).with_machine_observation_type(format))
            };
            let variable = KernelTerm::variable(KernelType::Integer, Variable(40));
            let fold = KernelFold::new(
                index,
                Variable(41),
                Variable(42),
                [
                    bounds[0].clone(),
                    bounds[1].clone(),
                    variable.clone(),
                    variable,
                ],
            )
            .unwrap();
            let native = fold
                .integer_compatibility(&mut KernelTermExport::default())
                .unwrap();
            let replacement = IntegerTerm::Variable(Variable(41));
            let renamings = BTreeMap::new();
            let mut old =
                TermRewrite::for_integer_variables(Variable(40), &replacement, false, &renamings);
            let expected = old.integer_shared(&native.clone().into());
            assert_eq!(old.refusal(), None);
            let mut new =
                TermRewrite::for_integer_variables(Variable(40), &replacement, false, &renamings);
            let actual = new.retained_fold(&fold).unwrap();
            assert_eq!(
                actual
                    .integer_compatibility(&mut KernelTermExport::default())
                    .unwrap(),
                expected
            );
            let from: SharedIntegerTerm = IntegerTerm::Variable(Variable(40)).into();
            let to: SharedIntegerTerm = replacement.clone().into();
            let mut refusing = TermRewrite::for_integer_exact(&from, &to);
            assert_eq!(
                refusing.retained_fold(&fold),
                Err(RewriteRefusal::UnsupportedScope)
            );
        }
    }
}

#[cfg(test)]
mod exact_binder_tests {
    use super::*;

    fn arm_match(binding: Variable, body: IntegerTerm) -> IntegerTerm {
        IntegerTerm::AlgebraicMatch {
            scrutinee: Box::new(KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Integer,
            ])),
            arms: vec![AlgebraicIntegerMatchArm {
                variant: "Arm".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::var(binding))],
                binding_names: Default::default(),
                body: body.into(),
            }],
        }
    }

    #[test]
    fn an_exact_rewrite_enters_an_arm_body_unless_it_mentions_the_binding() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = IntegerTerm::var(Variable(977_001));
        let y = IntegerTerm::var(Variable(977_002));
        let binding = Variable(977_003);
        let term = arm_match(
            binding,
            IntegerTerm::add(IntegerTerm::var(binding), x.clone()),
        );
        let from: SharedIntegerTerm = x.clone().into();
        let to: SharedIntegerTerm = y.clone().into();
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        let rewritten = rewrite.integer(&term);
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(
            rewritten,
            arm_match(
                binding,
                IntegerTerm::add(IntegerTerm::var(binding), y.clone())
            )
        );
        // The replacement mentions the arm's binding: refused, naming it.
        let capturing: SharedIntegerTerm = IntegerTerm::var(binding).into();
        let mut rewrite = TermRewrite::for_integer_exact(&from, &capturing);
        rewrite.integer(&term);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert_eq!(
            rewrite.exact_binder_mention(),
            Some("a match arm's binding")
        );
    }

    #[test]
    fn an_exact_rewrite_refuses_a_fold_whose_index_it_mentions() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = IntegerTerm::var(Variable(977_011));
        let item = Variable(977_013);
        let fold = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::constant_i64(2).into(),
            },
            IntegerTerm::constant_i64(0),
            Variable(977_012),
            item,
            IntegerTerm::add(IntegerTerm::var(item), x.clone()),
        );
        let from: SharedIntegerTerm = x.into();
        let to: SharedIntegerTerm = IntegerTerm::var(item).into();
        let mut rewrite = TermRewrite::for_integer_exact(&from, &to);
        rewrite.integer(&fold);
        assert_eq!(rewrite.refusal(), Some(RewriteRefusal::UnsupportedScope));
        assert_eq!(rewrite.exact_binder_mention(), Some("the fold's index"));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/retained_folds.rs");
}
