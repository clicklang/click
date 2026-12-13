//! Boolean pure-call production retains numeric operands and exact opaque
//! descriptors. Compatibility readers borrow a single selected call adapter.
use super::*;

impl KernelTermImport {
    pub(crate) fn boolean_call_operand(&mut self, argument: PureFunctionArgument) -> KernelTerm {
        let root = self.argument(&argument);
        // An opaque shared word and a boxed word can hold the same bits.
        // Keep the supplied carrier when the scalar root alone loses it.
        if matches!(argument, PureFunctionArgument::SharedMachine(_))
            && (root.requires_native_argument_input()
                || root.written_argument().is_some()
                || matches!(root.node(), KernelTermNode::MachineWordCall { .. }))
        {
            return KernelTerm::native_descriptor(argument);
        }
        root
    }

    pub(crate) fn boolean_call(&mut self, application: &SharedPureApplication) -> KernelTerm {
        let arguments = (0..application.arity())
            .map(|index| {
                // A stored field preserves the producer's exact descriptor,
                // including the distinction between boxed and shared words.
                if !self.exact_field_inputs
                    && let Some(root) = application.common_argument(index)
                {
                    return root;
                }
                KernelTerm::written_call_argument(application, index)
            })
            .collect();
        KernelTerm::checked_call(KernelType::Bool, application.name().into(), arguments)
    }
}
impl KernelTermExport {
    /// Read only a call field's exact argument descriptors. The field can
    /// belong to a different producer than an equal standalone condition.
    pub(in crate::kernel) fn written_boolean_call(
        root: &KernelTerm,
    ) -> Result<SharedPureApplication, &'static str> {
        let KernelTermNode::Call { name, arguments } = root.node() else {
            return Err("expected Boolean call");
        };
        if root.ty() != &KernelType::Bool {
            return Err("expected Boolean call");
        }
        if let Some(source) = root.written_boolean_application() {
            return Ok(source.clone());
        }
        Ok(SharedPureApplication::intern(
            name.clone(),
            arguments
                .iter()
                .map(|arg| Self::default().argument(arg))
                .collect::<Result<Vec<_>, _>>()?,
        ))
    }
}

impl KernelTerm {
    pub(crate) fn boolean_call_machine_argument(&self) -> Option<SharedMachineIntegerTerm> {
        let KernelType::Program(ty) = self.ty() else {
            return None;
        };
        let format = MachineIntegerType::from_program_type(*ty)?;
        if self.requires_native_argument_input() || self.written_argument().is_some() {
            return None;
        }
        Some(MachineOperandView::Shared(self).retain(format))
    }

    pub(crate) fn boolean_call_argument_descriptor(
        &self,
    ) -> Result<PureFunctionArgument, &'static str> {
        if let Some(machine) = self.boolean_call_machine_argument() {
            Ok(PureFunctionArgument::SharedMachine(machine))
        } else {
            KernelTermExport::default().argument(self)
        }
    }

    /// A call assembled from one producer's complete, ordered argument list
    /// already has its exact application. Retained replacements may instead
    /// belong to another call or occupy a different slot.
    pub(crate) fn written_boolean_application(&self) -> Option<&SharedPureApplication> {
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        let mut slots = arguments.iter().map(|root| match root.node() {
            KernelTermNode::CallArgument(slot)
            | KernelTermNode::ImportedScalar(KernelImportedScalar {
                source: ImportedScalarSource::Call { argument: slot, .. },
                ..
            }) => Some(slot),
            _ => None,
        });
        let first = slots.next()??;
        let application = &first.application;
        (first.index == 0
            && name == application.name()
            && arguments.len() == application.arity()
            && slots.enumerate().all(|(index, slot)| {
                slot.is_some_and(|slot| {
                    slot.index == index + 1
                        && slot.application.payload_id() == application.payload_id()
                })
            }))
        .then_some(application)
    }

    pub(crate) fn cached_boolean_call_identity(&self) -> Option<Arc<PureApplicationIdentity>> {
        match self.0.machine_leaf.0.get()? {
            MachineLeaf::BooleanApplication(identity) => Some(identity.clone()),
            _ => None,
        }
    }

    pub(crate) fn retain_boolean_call_identity(
        &self,
        identity: Arc<PureApplicationIdentity>,
    ) -> Arc<PureApplicationIdentity> {
        let leaf = self
            .0
            .machine_leaf
            .0
            .get_or_init(|| MachineLeaf::BooleanApplication(identity));
        let MachineLeaf::BooleanApplication(identity) = leaf else {
            unreachable!("logical Boolean call");
        };
        identity.clone()
    }

    pub(crate) fn boolean_call_application(&self) -> Option<SharedPureApplication> {
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        if self.ty() != &KernelType::Bool {
            return None;
        }
        if let Some(application) = self.written_boolean_application() {
            return Some(application.clone());
        }
        let descriptors = arguments
            .iter()
            .map(|operand| {
                operand
                    .boolean_call_argument_descriptor()
                    .expect("Boolean call argument")
            })
            .collect();
        Some(SharedPureApplication::intern(name.clone(), descriptors))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn nested_boolean_call_keys_match_native_order_and_preserve_word_width() {
        let _session = crate::kernel::VerificationSession::enter();
        let inner = KernelTerm::checked_call(KernelType::Bool, "key_inner".into(), vec![]);
        let outer = KernelTerm::checked_call(
            KernelType::Bool,
            "key_outer".into(),
            vec![inner.clone(), inner.clone()],
        );
        let application = SharedPureApplication::intern("key_inner".into(), vec![]);
        let described = |width| {
            let word = PureFunctionArgument::Value(ProgramValue::from_written_bool(
                OldMachineTerm::bool_cast_stored(
                    width,
                    StoredConditionTerm::from_written_call(&application),
                ),
            ));
            SharedPureApplication::intern("key_outer".into(), vec![word.clone(), word])
        };
        let written = described(MachineIntegerType::UInt8);
        let wide = described(MachineIntegerType::UInt32);
        let retained = StoredConditionTerm::from_root(outer.clone()).unwrap();
        assert_eq!(
            outer.condition_storage_key().call_identity(),
            written.identity()
        );
        assert_eq!(retained, StoredConditionTerm::from_written_call(&written));
        assert_eq!(
            retained.cmp(&StoredConditionTerm::from_written_call(&wide)),
            written.cmp(&wide)
        );
        assert_ne!(wide, written);
        assert!(
            BooleanOperandView::Shared(&outer)
                .syntax_equal(StoredConditionTerm::from_written_call(&written).producer_view())
        );
        for root in [&inner, &outer] {
            assert!(matches!(
                root.0.machine_leaf.0.get(),
                Some(MachineLeaf::BooleanApplication(_))
            ));
        }
        assert_eq!(outer.boolean_call_application().unwrap(), written);
    }

    #[test]
    fn exporting_a_call_argument_retains_its_boolean_connective() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "nested_guard".into(), vec![]);
        let variable = KernelTerm::variable(KernelType::Bool, Variable(994021));
        let equal = KernelTerm::boolean_equal_raw([call.clone(), variable.clone()]);
        let conditional = KernelTerm::boolean_if_raw([call, equal.clone(), variable]);
        for guard in [equal, conditional] {
            let outer = KernelTerm::checked_call(
                KernelType::Bool,
                "outer_guard".into(),
                vec![guard.clone()],
            );
            let application = outer.boolean_call_application().unwrap();
            let [PureFunctionArgument::Value(ProgramValue::Bool(word))] = application.arguments()
            else {
                panic!("expected a Boolean word argument");
            };
            let (format, root) = word.cast_operand().expect("written Boolean cast");
            assert_eq!(format, MachineIntegerType::UInt8);
            assert_eq!(root, &guard);
            let value = StoredConditionTerm::from_root(root.clone()).expect("Boolean guard");

            assert!(
                value
                    .producer_view()
                    .syntax_equal(BooleanOperandView::Shared(&guard))
            );

            for truth in [true, false] {
                let proposition = Proposition::condition_is(value.clone(), truth);

                let Proposition::ConditionIs(field, actual) = proposition else {
                    unreachable!()
                };
                assert_eq!(actual, truth);
                assert_eq!(field.root(), Some(&guard));
            }
        }
    }

    #[test]
    fn written_boolean_call_order_matches_exported_numeric_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(994019));
        let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
        let read = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            address.shared(),
            LoadKind::Int32,
        );
        let variable =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(994020));
        let sum = KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [read.clone(), variable.clone()],
        );
        let arguments = [
            variable,
            read,
            sum,
            KernelTerm::checked_call(KernelType::Bool, "nested_key".into(), vec![]),
        ];
        let roots = arguments.map(|argument| {
            KernelTerm::checked_call(KernelType::Bool, "written_key".into(), vec![argument])
        });
        let written = roots
            .each_ref()
            .map(|root| KernelTermExport::written_boolean_call(root).unwrap());
        for (left, expected) in roots.iter().zip(&written) {
            for (right, other) in roots.iter().zip(&written) {
                let a = BooleanOperandView::Shared(left);
                let b = BooleanOperandView::Shared(right);
                assert_eq!(a.cmp_written(b), expected.cmp(other));
                assert_eq!(
                    a.cmp_written(StoredConditionTerm::from_written_call(other).producer_view()),
                    expected.cmp(other)
                );
            }
        }
    }

    #[test]
    fn pointer_substitution_folds_comparisons_used_as_boolean_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let one = KernelTermImport::default()
            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(1));
        let comparison = KernelTerm::boolean_comparison_raw(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [one.clone(), one],
        );
        let call = KernelTerm::checked_call(KernelType::Bool, "guard".into(), vec![comparison]);
        let result = crate::kernel::reasoning::substitute_pointer_variable_in_common_condition(
            &call,
            Variable(999972),
            &Address::null(),
        )
        .unwrap();
        let KernelTermNode::Call { arguments, .. } = result.node() else {
            panic!("expected Boolean call");
        };
        assert_eq!(arguments, &[KernelTerm::boolean_literal(true)]);
    }

    #[test]
    fn substituting_an_opaque_shared_word_keeps_its_argument_carrier() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{uint32_var, word_call};
        let variable = Variable(999970);
        let opaque = |word| word_call(MachineIntegerType::UInt32, "opaque_word", vec![word]);
        let shared = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::UInt32,
            opaque(uint32_var(variable)),
        )
        .expect("typed word call");
        let application = SharedPureApplication::intern(
            "opaque_guard".into(),
            vec![PureFunctionArgument::SharedMachine(shared)],
        );
        let root = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
        let seven = OldMachineTerm::uint32_constant(7);
        let mapped = crate::kernel::reasoning::substitute_bitvector_variable_in_common_condition(
            &root,
            variable,
            &crate::kernel::proof::term_rewrite::written_replacement_root(&seven),
        )
        .unwrap();
        let KernelTermNode::Call { arguments, .. } = mapped.node() else {
            panic!("expected Boolean call");
        };
        let PureFunctionArgument::SharedMachine(mapped) =
            KernelTermExport::default().argument(&arguments[0]).unwrap()
        else {
            panic!("expected an opaque shared word");
        };
        assert_eq!(mapped.ty(), MachineIntegerType::UInt32);
        assert_eq!(
            mapped.value(),
            &OldMachineTerm::PureFunctionApplication {
                name: "opaque_word".into(),
                arguments: vec![seven],
            }
        );
    }

    #[test]
    fn repeated_boolean_call_admission_keeps_the_first_producer() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = || {
            let pointer = Pointer::new(
                Address::symbolic(Variable(999403)),
                ProgramType::Int32Pointer,
            );
            let application = SharedPureApplication::intern(
                "repeated_boolean_call".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
            );
            let root = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
            StoredConditionTerm::from_root(root).unwrap()
        };
        for truth in [false, true] {
            let first = call();
            let query = call();
            assert_ne!(first.root(), query.root());
            let context = crate::kernel::PureFactContext::new()
                .assume_proposition(Proposition::ConditionIs(first.clone(), truth));
            let premise = Proposition::ConditionIs(query.clone(), truth);
            let repeated = context
                .clone()
                .assume_proposition(premise.clone())
                .assume_shared_proposition(Arc::new(premise))
                .assume_proposition(Proposition::Not(Box::new(Proposition::ConditionIs(
                    query.clone(),
                    !truth,
                ))));
            assert!(
                context
                    .condition_facts
                    .shares_root_with(&repeated.condition_facts)
            );
            assert!(
                matches!(repeated.condition_facts.stored_premise(&query, truth),
                Some(Proposition::ConditionIs(source, _)) if source.root() == first.root())
            );

            let opposite = repeated.assume_proposition(Proposition::ConditionIs(query, !truth));
            assert!(opposite.contains_assumed_exact(&Proposition::condition_is(
                crate::kernel::StoredConditionTerm::constant(false),
                true
            )));
        }
    }

    #[test]
    fn exact_boolean_call_arguments_borrow_the_machine_carrier_and_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let cell = Address::symbolic(Variable(999_408));
        let read = OldMachineTerm::read_named(point.clone(), cell.clone(), LoadKind::UInt16);
        let work = [2, 256].map(|arity| {
            let sibling = OldMachineTerm::PureFunctionApplication {
                name: "large_word".into(),
                arguments: vec![OldMachineTerm::var(Variable(999_409)); arity],
            };
            let application = SharedPureApplication::intern(
                "read_guard".into(),
                vec![
                    PureFunctionArgument::Value(ProgramValue::UInt16(
                        crate::kernel::RetainedUInt16::from_written_word(read.clone()),
                    )),
                    PureFunctionArgument::Value(crate::kernel::int32(sibling)),
                ],
            );
            let exports = KernelTermExport::machine_export_count();
            let (argument, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTerm::written_call_argument(&application, 0)
            });
            assert_eq!(argument.ty(), &KernelType::Program(ProgramType::UInt16));
            let read = argument
                .written_machine_slot()
                .unwrap()
                .producer_root()
                .unwrap();
            assert!(MachineOperandView::Shared(&read).reads_written_cell(
                &point,
                cell.shared(),
                LoadKind::UInt16
            ));
            let guarded = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
            assert_eq!(&guarded.children()[0], &argument);
            assert_eq!(
                guarded.written_boolean_application().unwrap().payload_id(),
                application.payload_id()
            );
            assert!(!application.has_written_scalar_argument_output(0));
            assert!(!application.has_written_scalar_argument_output(1));
            assert!(!application.has_native_call_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            work
        });
        assert_eq!(work[0], work[1]);
    }

    #[test]
    fn boolean_calls_preserve_exact_descriptors_and_semantic_identity() {
        let _session = crate::kernel::VerificationSession::enter();
        // Two producers of one logical pointer: distinct handles.
        let pointer = || {
            Pointer::new(
                Address::symbolic(Variable(999401)),
                ProgramType::Int32Pointer,
            )
        };
        let applications = [pointer(), pointer()].map(|pointer| {
            SharedPureApplication::intern(
                "boolean_exact_arguments".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
            )
        });
        assert_eq!(applications[0], applications[1]);
        let roots = applications
            .each_ref()
            .map(|application| KernelTermImport::default().boolean_call(application));
        assert_ne!(roots[0], roots[1]);
        let facts = crate::kernel::ConditionFacts::default().with_inserted(
            StoredConditionTerm::from_written_call(&applications[0]),
            false,
        );
        let exact_roots = applications.each_ref().map(|application| {
            KernelTermImport::for_exact_field_inputs().boolean_call(application)
        });
        for (root, application) in exact_roots.iter().zip(&applications) {
            let query = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert_eq!(facts.stored_value(&query), Some(false));
            assert_eq!(
                root.written_boolean_application().unwrap().payload_id(),
                application.payload_id()
            );
            let exported = KernelTermExport::written_boolean_call(root).unwrap();
            let reimported = KernelTermImport::for_exact_field_inputs().boolean_call(&exported);
            assert_eq!(&reimported, root);
            let arms = [1, 0].map(|value| {
                KernelTermImport::default()
                    .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(value))
            });
            let [yes, no] = arms;
            let guarded =
                KernelTerm::machine_if_shared(MachineIntegerType::Int32, [root.clone(), yes, no]);
            assert_eq!(&guarded.children()[0], root);
            assert!(root.0.machine_leaf.0.get().is_none());
        }
        // Capture the admitted producer when another written call has the same fact key.
        let mut context = crate::kernel::PureFactContext::new();
        let admitted = StoredConditionTerm::from_root(roots[0].clone()).unwrap();
        context.condition_facts = context.condition_facts.with_inserted(admitted, false);
        let query = Proposition::ConditionIs(
            StoredConditionTerm::from_root(roots[1].clone()).unwrap(),
            false,
        );
        let (_, used) = crate::kernel::assumptions::collect_consulted_premises(|| {
            crate::kernel::assumptions::record_consulted_premises(&context, &query)
        });
        assert!(
            matches!(used.as_slice(), [Proposition::ConditionIs(source, false)]
            if source.root() == Some(&roots[0]))
        );

        for (root, application) in roots.iter().zip(&applications) {
            let query = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert_eq!(facts.stored_value(&query), Some(false));

            assert_eq!(
                format!("{:?}", query),
                format!("BoolApplication({application:?})")
            );
            assert!(root.old_boolean_argument().is_none());
        }
        assert!(
            BooleanOperandView::Shared(&roots[0])
                .syntax_equal(BooleanOperandView::Shared(&roots[1]))
        );
        let renamed = KernelTerm::checked_call(
            KernelType::Bool,
            "other_boolean_call".into(),
            exact_roots[0].children().to_vec(),
        );
        let query = StoredConditionTerm::from_root(renamed.clone()).unwrap();
        assert!(renamed.written_boolean_application().is_none());
        assert_eq!(facts.stored_value(&query), None);

        assert!(matches!(
            renamed.0.machine_leaf.0.get(),
            Some(MachineLeaf::BooleanApplication(_))
        ));

        // Fresh producers keep this check independent of the explicit reads above.
        let applications = applications.map(|application| {
            SharedPureApplication::intern(
                "stored_boolean_exact_arguments".into(),
                application.arguments().to_vec(),
            )
        });
        let stored = applications
            .each_ref()
            .map(StoredConditionTerm::from_written_call);
        assert_eq!(stored[0], stored[1]);
        for (condition, application) in stored.iter().zip(&applications) {
            let root = condition.root().expect("stored Boolean call");

            let output = condition
                .producer_view()
                .written_call()
                .expect("written Boolean call");

            assert_eq!(output.payload_id(), application.payload_id());
            let KernelTermNode::Call { arguments, .. } = root.node() else {
                panic!("expected call")
            };
            assert!(std::ptr::eq(
                arguments[0].written_argument().unwrap(),
                &application.arguments()[0]
            ));
        }
        let nested = applications.each_ref().map(|application| {
            StoredConditionTerm::from_root(KernelTerm::boolean_equal_raw([
                KernelTermImport::for_exact_field_inputs().boolean_call(application),
                KernelTerm::boolean_literal(false),
            ]))
            .unwrap()
        });
        assert_eq!(nested[0], nested[1]);
        for (condition, standalone) in nested.iter().zip(&stored) {
            let root = condition
                .root()
                .expect("stored equality over a Boolean call");
            assert!(!root.has_cached_native_argument());
            let KernelTermNode::BoolEqual { arguments } = root.node() else {
                panic!("expected equality")
            };
            assert_eq!(Some(&arguments[0]), standalone.root());
        }
        let observed = roots.map(|guard| {
            SharedMachineIntegerTerm::observe_shared(
                MachineIntegerType::Int32,
                KernelTerm::machine_if_shared(
                    MachineIntegerType::Int32,
                    [
                        guard,
                        KernelTermImport::default()
                            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(1)),
                        KernelTermImport::default()
                            .machine(MachineIntegerType::Int32, &OldMachineTerm::constant(0)),
                    ],
                ),
            )
            .unwrap()
        });
        assert_eq!(observed[0], observed[1]);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../../scaling_tests/kernel/primitives/kernel_term/boolean/call.rs");
}
