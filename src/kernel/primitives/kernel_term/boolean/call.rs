//! Boolean pure-call production retains numeric operands and exact opaque
//! descriptors. Compatibility readers borrow a single selected call adapter.
use super::*;

impl KernelTermImport {
    pub(crate) fn boolean_call(&mut self, application: &SharedPureApplication) -> KernelTerm {
        if self.exact_field_inputs {
            // A stored Boolean call must reproduce each producer's argument
            // descriptor, including the distinction between a boxed and shared word.
            let arguments = (0..application.arguments().len())
                .map(|index| KernelTerm::written_call_argument(application, index))
                .collect();
            return KernelTerm::checked_call(
                KernelType::Bool,
                application.name().into(),
                arguments,
            );
        }
        self.boolean_call_with_retained(application, &[])
    }

    pub(crate) fn boolean_call_with_retained(
        &mut self,
        application: &SharedPureApplication,
        retained: &[Option<KernelTerm>],
    ) -> KernelTerm {
        let arguments = application
            .arguments()
            .iter()
            .enumerate()
            .map(|(index, _)| {
                retained
                    .get(index)
                    .and_then(Clone::clone)
                    .unwrap_or_else(|| {
                        if let Some(root) = application.common_argument(index) {
                            root
                        } else {
                            KernelTerm::written_call_argument(application, index)
                        }
                    })
            })
            .collect();
        KernelTerm::checked_call(KernelType::Bool, application.name().into(), arguments)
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
            && arguments.len() == application.arguments().len()
            && slots.enumerate().all(|(index, slot)| {
                slot.is_some_and(|slot| {
                    slot.index == index + 1
                        && slot.application.payload_id() == application.payload_id()
                })
            }))
        .then_some(application)
    }

    pub(in crate::kernel::primitives) fn boolean_application_key(
        &self,
    ) -> Option<&SharedPureApplication> {
        if self.ty() != &KernelType::Bool {
            return None;
        }
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        let leaf = self.0.machine_leaf.0.get_or_init(|| {
            let mut export = KernelTermExport::default();
            let arguments = arguments
                .iter()
                .map(|argument| {
                    if let Some(machine) = argument.boolean_call_machine_argument() {
                        PureFunctionArgument::SharedMachine(machine)
                    } else {
                        export.argument(argument).expect("Boolean call argument")
                    }
                })
                .collect();
            MachineLeaf::BooleanApplication {
                application: SharedPureApplication::intern(name.clone(), arguments),
                output: OnceLock::new(),
            }
        });
        match leaf {
            MachineLeaf::BooleanApplication { application, .. } => Some(application),
            MachineLeaf::Old(OldMachineTerm::BoolCast { value, .. }) => match value.as_ref() {
                OldConditionTerm::BoolApplication(application) => Some(application),
                _ => None,
            },
            _ => None,
        }
    }

    pub(crate) fn old_boolean_call(&self) -> Option<&OldConditionTerm> {
        self.boolean_application_key()?;
        let OldMachineTerm::BoolCast { value, .. } = self.0.machine_leaf.0.get()?.old_term() else {
            unreachable!("Boolean call descriptor");
        };
        Some(value)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
        let facts = [(
            OldConditionTerm::BoolApplication(applications[0].clone()),
            false,
        )]
        .into_iter()
        .collect::<crate::kernel::ConditionFacts>();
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
            assert!(root.0.machine_leaf.0.get().is_none());
            assert!(root.cached_condition_output().is_none());
        }
        for (root, application) in roots.iter().zip(&applications) {
            let query = StoredConditionTerm::from_root(root.clone()).unwrap();
            assert_eq!(facts.stored_value(&query), Some(false));
            assert!(root.cached_condition_output().is_none());
            assert_eq!(
                format!("{:?}", KernelTermExport::condition(root).unwrap()),
                format!(
                    "{:?}",
                    OldConditionTerm::BoolApplication(application.clone())
                )
            );
            assert!(std::ptr::eq(
                root.old_boolean_call().unwrap(),
                root.old_boolean_call().unwrap()
            ));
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
        assert!(renamed.cached_condition_output().is_none());
        assert!(matches!(renamed.0.machine_leaf.0.get(),
            Some(MachineLeaf::BooleanApplication { output, .. }) if output.get().is_none()));

        let stored = applications.each_ref().map(|application| {
            StoredConditionTerm::from(OldConditionTerm::BoolApplication(application.clone()))
        });
        assert_eq!(stored[0], stored[1]);
        for (condition, application) in stored.iter().zip(&applications) {
            let root = condition.root().expect("stored Boolean call");
            let KernelTermNode::Call { arguments, .. } = root.node() else {
                panic!("expected call")
            };
            assert!(std::ptr::eq(
                arguments[0].written_argument().unwrap(),
                &application.arguments()[0]
            ));
        }
        let nested = applications.each_ref().map(|application| {
            StoredConditionTerm::from(OldConditionTerm::BoolEqual(
                Box::new(OldConditionTerm::BoolApplication(application.clone())),
                Box::new(OldConditionTerm::Constant(false)),
            ))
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
