//! Algebraic calls retain each argument root. The selected machine carrier
//! also records the original producer, which can differ between arguments
//! with the same arithmetic identity. Keep it through import and replay.
use super::*;

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub struct KernelAlgebraicCall {
    pub(crate) algebraic_type: AlgebraicType,
    pub name: String,
    pub arguments: Vec<KernelTerm>,
    pub(crate) shared_machine_arguments: Vec<Option<SharedMachineIntegerTerm>>,
}

impl KernelAlgebraicCall {
    pub(crate) fn into_term(self) -> KernelTerm {
        KernelTerm::intern(
            KernelType::Algebraic(self.algebraic_type.clone()),
            KernelTermNode::AlgebraicCall(self),
        )
    }
}
impl KernelTerm {
    /// Admission of an exact pure argument, as for
    /// `PureFunctionArgument::is_well_formed`. A call can take another call
    /// whose pointer arm has no native spelling. Visit those inputs once per
    /// producer. A constructor or match still needs its checked schema.
    pub(in crate::kernel) fn well_formed_pure_argument(&self) -> bool {
        use KernelTermNode as Node;
        let admit = |root: &KernelTerm| {
            let valid = match root.ty() {
                KernelType::Algebraic(ty) => match root.node() {
                    Node::Variable(_) | Node::AlgebraicCall(_) => ty.has_consistent_root_schema(),
                    _ => root
                        .algebraic_native_term()
                        .is_some_and(AlgebraicTerm::is_well_formed),
                },
                KernelType::ArrayRef(element) => match root.node() {
                    Node::ArrayReference { pointer, .. } => {
                        *element != ProgramType::Void
                            && matches!(pointer.ty(), KernelType::Program(ty) if ty.is_pointer())
                    }
                    _ => root
                        .written_argument()
                        .is_some_and(PureFunctionArgument::is_well_formed),
                },
                KernelType::Program(_) | KernelType::Integer | KernelType::Bool => true,
                KernelType::Sequence(_) => false,
            };
            valid.then_some(()).ok_or(())
        };
        self.fold_selected(
            |_| None,
            |root| matches!(root.node(), Node::AlgebraicCall(_)),
            admit,
            |root, _| admit(root),
        )
        .is_ok()
    }

    pub fn algebraic_call(
        ty: AlgebraicType,
        name: String,
        arguments: Vec<(KernelTerm, Option<SharedMachineIntegerTerm>)>,
    ) -> Self {
        let (arguments, shared_machine_arguments) = arguments
            .into_iter()
            .map(|(root, selected)| {
                let selected = selected.or_else(|| {
                    let KernelType::Program(ty) = root.ty() else {
                        return None;
                    };
                    let format = MachineIntegerType::from_program_type(*ty)?;
                    let value = SharedMachineIntegerTerm::from_shared(format, root.clone())?;
                    (value.producer() == &root).then_some(value)
                });
                (root, selected)
            })
            .unzip();
        KernelAlgebraicCall {
            algebraic_type: ty,
            name,
            arguments,
            shared_machine_arguments,
        }
        .into_term()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    #[test]
    fn algebraic_calls_keep_the_same_exact_producer_from_program_and_shared_inputs() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
        let word = roots::folded_add(roots::int32_var(Variable(999701)), roots::int32_literal(1));
        let pointer = Pointer::new(
            Address::symbolic(Variable(999702)),
            ProgramType::Int32Pointer,
        );
        let arguments = [
            PureFunctionArgument::from(roots::int32_value(word.clone())),
            PureFunctionArgument::from(roots::shared_machine(MachineIntegerType::Int32, word)),
        ];
        assert_eq!(arguments[0], arguments[1]);
        let sources = arguments.map(|arg| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "algebraic_argument_forms".into(),
                arguments: vec![
                    arg,
                    PureFunctionArgument::from(ProgramValue::Pointer(pointer.clone())),
                ],
            },
        });
        let roots = sources
            .each_ref()
            .map(|source| KernelTermImport::default().algebraic(source));
        assert_eq!(roots[0], roots[1]);
        assert!(roots[0].algebraic_syntax_equal(&roots[1]));
        let KernelTermNode::AlgebraicCall(call) = roots[0].node() else {
            panic!("expected a retained call")
        };
        let selected = call.shared_machine_arguments[0].as_ref().unwrap();
        assert_eq!(selected.ty(), MachineIntegerType::Int32);
        assert_eq!(selected.producer(), &call.arguments[0]);
        assert!(call.shared_machine_arguments[1].is_none());
        let mut changed = call.clone();
        changed.arguments[0] = crate::kernel::test_terms::int32_literal(12);
        changed.shared_machine_arguments[0] = Some(crate::kernel::test_terms::shared_machine(
            MachineIntegerType::Int32,
            changed.arguments[0].clone(),
        ));
        let other = changed.into_term();
        assert_ne!(roots[0], other);
        assert!(!roots[0].algebraic_syntax_equal(&other));
        for (root, source) in roots.iter().zip(&sources) {
            let output = KernelTermExport::default().algebraic(root).unwrap();
            assert_eq!(&output, source);
            assert_eq!(format!("{output:?}"), format!("{source:?}"));
        }
    }

    #[test]
    fn nested_algebraic_equality_preserves_program_values() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = TypeParameterName::intern("NestedParameter").algebraic_type();
        let mut parameter = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(999714)),
        };
        for _ in 0..4 {
            parameter = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::PureFunctionApplication {
                    name: "parameter_call".into(),
                    arguments: vec![PureFunctionArgument::from(ProgramValue::Parameter(
                        Box::new(parameter),
                    ))],
                },
            };
        }
        let values = [
            ProgramValue::Parameter(Box::new(parameter)),
            ProgramValue::bool_constant(true),
            crate::kernel::test_terms::bool_literal_value(
                crate::kernel::MachineIntegerType::Int32,
                7,
            ),
            ProgramValue::Bool(crate::kernel::RetainedBool::byte_variable(Variable(999713))),
            ProgramValue::UInt16(
                crate::kernel::RetainedUInt16::from_built_root(
                    &KernelTerm::from_owned_machine_leaf(
                        MachineIntegerType::UInt16,
                        roots::int32_literal(0xffff).written_operand_leaf().unwrap(),
                    ),
                )
                .unwrap(),
            ),
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(999712)),
            crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x7fc01234)),
            crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(1 << 63)),
        ];
        let ty = KernelMatch::test_scrutinee(
            values
                .iter()
                .map(|v| AlgebraicValueType::Program(v.program_type()))
                .collect(),
        )
        .algebraic_type;
        let equality = crate::kernel::StoredConditionTerm::algebraic_equal(
            &AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: values
                        .iter()
                        .cloned()
                        .map(AlgebraicValue::Program)
                        .collect(),
                },
            },
            &AlgebraicTerm {
                algebraic_type: ty,
                node: AlgebraicTermNode::PureFunctionApplication {
                    name: "numeric_arguments".into(),
                    arguments: values.into_iter().map(PureFunctionArgument::from).collect(),
                },
            },
        );
        let written = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            equality.clone(),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let root = written.root().expect("shared nested numeric equality");
        assert!(!root.has_cached_native_argument());
        assert_eq!(
            KernelTermExport::stored_condition(&root.children()[0]).unwrap(),
            equality
        );
        assert_eq!(root.children()[1], KernelTerm::boolean_literal(false));
    }

    #[test]
    fn nested_equality_keeps_pointer_fields_and_mixed_call_arguments() {
        let _session = crate::kernel::VerificationSession::enter();
        let model = KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32Pointer),
            AlgebraicValueType::Integer,
        ]);
        let pointers = [(); 2].map(|()| {
            Pointer::new(
                Address::symbolic(Variable(999710)),
                ProgramType::Int32Pointer,
            )
        });
        assert_eq!(pointers[0], pointers[1]);
        assert_ne!(pointers[0].shared(), pointers[1].shared());
        let integer: SharedIntegerTerm = IntegerTerm::Variable(Variable(999711)).into();
        let difference =
            IntegerTerm::Subtract(integer.clone(), IntegerTerm::constant_i64(3).into());
        let [field, argument] = pointers
            .each_ref()
            .map(|ptr| ProgramValue::Pointer(ptr.clone()));
        let term = |node| {
            Box::new(AlgebraicTerm {
                node,
                algebraic_type: model.algebraic_type.clone(),
            })
        };
        let written = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            crate::kernel::StoredConditionTerm::algebraic_equal(
                &term(AlgebraicTermNode::Constructor {
                    variant: "Arm".into(),
                    fields: vec![
                        AlgebraicValue::Program(field),
                        AlgebraicValue::Integer(difference.clone()),
                    ],
                }),
                &term(AlgebraicTermNode::PureFunctionApplication {
                    name: "ptr_and_integer".into(),
                    arguments: vec![
                        PureFunctionArgument::from(argument),
                        PureFunctionArgument::Integer(integer.clone()),
                    ],
                }),
            ),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let root = written.root().expect("shared enclosing equality");
        let KernelTermNode::BoolEqual { arguments } = root.node() else {
            panic!("expected Boolean equality")
        };
        let [left, right] = BooleanOperandView::Shared(&arguments[0])
            .written_algebraic_equality()
            .unwrap();
        let AlgebraicTermNode::Constructor { fields, .. } = &left.node else {
            panic!("expected constructor")
        };
        let [
            AlgebraicValue::Program(ProgramValue::Pointer(field)),
            AlgebraicValue::Integer(restored),
        ] = fields.as_slice()
        else {
            panic!("expected pointer and Integer fields")
        };
        let AlgebraicTermNode::PureFunctionApplication { arguments, .. } = &right.node else {
            panic!("expected call")
        };
        let [
            crate::kernel::program_argument!(ProgramValue::Pointer(argument)),
            PureFunctionArgument::Integer(number),
        ] = arguments.as_slice()
        else {
            panic!("expected pointer and integer arguments")
        };
        assert_eq!(restored, &difference);
        assert_eq!(field.shared(), pointers[0].shared());
        assert_eq!(argument.shared(), pointers[1].shared());
        assert_eq!(number.root(), integer.root());
    }

    #[test]
    fn algebraic_calls_keep_retained_match_argument_observation_types() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut native = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(
            ProgramType::Int32Pointer,
        )]);
        let ty = native.algebraic_type.clone();
        let scrutinee = KernelTermImport::default().algebraic(&native);
        let pointer = Pointer::new(
            Address::symbolic(Variable(999703)),
            ProgramType::Int32Pointer,
        );
        native.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
        };
        let matched = KernelMatch::fixture(
            KernelType::Algebraic(ty.clone()),
            scrutinee.clone(),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![KernelTermImport::default().argument(
                        &PureFunctionArgument::from(ProgramValue::Pointer(Pointer::new(
                            Address::symbolic(Variable(999704)),
                            ProgramType::Int32Pointer,
                        ))),
                    )],
                    binding_names: Default::default(),
                },
                KernelTermImport::default().algebraic(&native),
            )],
        )
        .unwrap()
        .into_term();
        let call = KernelTerm::algebraic_call(
            ty,
            "matched_algebraic_argument".into(),
            vec![(matched, None)],
        );
        let guard = KernelTerm::algebraic_equal_raw([call, scrutinee]);
        let [left, right] = guard.children() else {
            panic!("algebraic equality")
        };
        let mut export = KernelTermExport::default();
        let expected_guard = StoredConditionTerm::algebraic_equal(
            &export.algebraic(left).unwrap(),
            &export.algebraic(right).unwrap(),
        );
        let format = MachineIntegerType::Int32;
        let branches = [roots::int32_literal(1), roots::int32_literal(2)];
        let root = KernelTerm::machine_if_shared(
            format,
            [guard, branches[0].clone(), branches[1].clone()],
        );
        let observed = SharedMachineIntegerTerm::observe_shared(format, root).unwrap();
        let expected = SharedMachineIntegerTerm::observe_shared(
            format,
            roots::machine_if(&expected_guard, branches[0].clone(), branches[1].clone()),
        )
        .unwrap();
        assert_eq!(observed, expected);
    }
}
