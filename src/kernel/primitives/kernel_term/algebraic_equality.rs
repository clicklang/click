//! Native algebraic syntax equality over common constructor and match fields.
//! Producer metadata remains exact; only this observation uses native value equality.
use super::*;

impl KernelTerm {
    pub(crate) fn try_algebraic_equal(arguments: [Self; 2]) -> Result<Self, &'static str> {
        let [left, right] = &arguments;
        if !matches!(left.ty(), KernelType::Algebraic(_)) || left.ty() != right.ty() {
            return Err("algebraic equality requires two operands of the same datatype");
        }
        Ok(Self::intern(
            KernelType::Bool,
            KernelTermNode::AlgebraicEqual { arguments },
        ))
    }

    pub(crate) fn algebraic_equal_raw(arguments: [Self; 2]) -> Self {
        Self::try_algebraic_equal(arguments).expect("algebraic equality operands")
    }

    pub(crate) fn algebraic_syntax_equal(&self, other: &Self) -> bool {
        self.algebraic_syntax_equal_while(other, || true)
            .expect("unbounded syntax comparison")
    }

    pub(crate) fn algebraic_syntax_equal_while(
        &self,
        other: &Self,
        mut visit: impl FnMut() -> bool,
    ) -> Option<bool> {
        fn expand(root: KernelTerm) -> KernelTerm {
            let Some(argument @ PureFunctionArgument::Algebraic(_)) = root.written_argument()
            else {
                return root;
            };
            KernelTermImport::default().argument(argument)
        }
        let mut pending = vec![(self.clone(), other.clone())];
        let mut seen = std::collections::HashSet::new();
        use crate::kernel::execution_value::storage_keys::ArgumentKey;
        while let Some((left, right)) = pending.pop() {
            if !visit() {
                return None;
            }
            crate::instrumentation::record_deterministic_work(1);
            if left.ty() != right.ty() {
                return Some(false);
            }
            if left == right || !seen.insert((left.id(), right.id())) {
                continue;
            }
            if let (KernelTermNode::ImportedScalar(_), KernelTermNode::ImportedScalar(_)) =
                (left.node(), right.node())
            {
                // The type check above includes the carrier. Compare the
                // complete stored spelling independently of allocation.
                if left.scalar_storage_key() != right.scalar_storage_key() {
                    return Some(false);
                }
                continue;
            }
            if let (Some(a), Some(b)) = (left.written_argument(), right.written_argument()) {
                if a != b {
                    return Some(false);
                }
                continue;
            }
            let left = expand(left);
            let right = expand(right);
            if let KernelType::Program(ty) = left.ty()
                && MachineIntegerType::from_program_type(*ty).is_some()
            {
                if !crate::kernel::machine_operand_syntax_cmp(
                    MachineOperandView::Shared(&left),
                    MachineOperandView::Shared(&right),
                )
                .is_eq()
                {
                    return Some(false);
                }
                continue;
            }
            if left.ty() == &KernelType::Bool {
                if !BooleanOperandView::Shared(&left)
                    .syntax_equal(BooleanOperandView::Shared(&right))
                {
                    return Some(false);
                }
                continue;
            }
            match (left.node(), right.node()) {
                (
                    KernelTermNode::Package {
                        operation: a,
                        operand: x,
                    },
                    KernelTermNode::Package {
                        operation: b,
                        operand: y,
                    },
                ) if a == b => pending.push((x.clone(), y.clone())),
                (KernelTermNode::TypeValue(a), KernelTermNode::TypeValue(b)) if a == b => {}
                (KernelTermNode::Variable(a), KernelTermNode::Variable(b)) if a == b => {}
                (KernelTermNode::IntegerLiteral(a), KernelTermNode::IntegerLiteral(b))
                    if a == b => {}
                (KernelTermNode::If { arguments: a }, KernelTermNode::If { arguments: b }) => {
                    pending.extend(a.iter().cloned().zip(b.iter().cloned()))
                }
                (KernelTermNode::AlgebraicRead(a), KernelTermNode::AlgebraicRead(b)) => {
                    let (am, aa) = a.parts();
                    let (bm, ba) = b.parts();
                    if am != bm || !aa.syntax_equal(ba) {
                        return Some(false);
                    }
                }
                (KernelTermNode::AlgebraicCall(a), KernelTermNode::AlgebraicCall(b))
                    if a.name == b.name
                        && a.arguments.len() == b.arguments.len()
                        && same_carriers(
                            &a.shared_machine_arguments,
                            &b.shared_machine_arguments,
                        ) =>
                {
                    // SharedMachine arguments compare as native arguments do
                    // ([`same_carriers`]); the others compare structurally.
                    pending.extend(
                        a.arguments
                            .iter()
                            .zip(&b.arguments)
                            .zip(&a.shared_machine_arguments)
                            .filter(|(_, carrier)| carrier.is_none())
                            .map(|((a, b), _)| (a.clone(), b.clone())),
                    );
                }
                (KernelTermNode::Constructor(a), KernelTermNode::Constructor(b))
                    if a.variant == b.variant && a.fields.len() == b.fields.len() =>
                {
                    pending.extend(a.fields.iter().cloned().zip(b.fields.iter().cloned()));
                }
                (KernelTermNode::Match(a), KernelTermNode::Match(b))
                    if a.arms.len() == b.arms.len() && a.arguments.len() == b.arguments.len() =>
                {
                    for (a, b) in a.arms.iter().zip(&b.arms) {
                        if a.variant != b.variant || a.bindings.len() != b.bindings.len() {
                            return Some(false);
                        }
                        pending.extend(a.bindings.iter().cloned().zip(b.bindings.iter().cloned()));
                    }
                    pending.extend(a.arguments.iter().cloned().zip(b.arguments.iter().cloned()));
                }
                (
                    KernelTermNode::IntegerOperation {
                        operator: a,
                        arguments: aa,
                    },
                    KernelTermNode::IntegerOperation {
                        operator: b,
                        arguments: ba,
                    },
                ) if a == b && aa.len() == ba.len() => {
                    pending.extend(aa.iter().cloned().zip(ba.iter().cloned()));
                }
                (
                    KernelTermNode::Call {
                        name: a,
                        arguments: aa,
                    },
                    KernelTermNode::Call {
                        name: b,
                        arguments: ba,
                    },
                ) if a == b && aa.len() == ba.len() => {
                    pending.extend(aa.iter().cloned().zip(ba.iter().cloned()))
                }
                (KernelTermNode::Fold(a), KernelTermNode::Fold(b))
                    if a.index == b.index && a.accumulator == b.accumulator && a.item == b.item =>
                {
                    pending.extend(a.arguments.iter().cloned().zip(b.arguments.iter().cloned()))
                }
                // An array argument includes the selected read domain, the
                // complete pointer and its element type. Distinct pointer
                // allocations may carry precisely the same argument.
                _ if matches!(left.ty(), KernelType::ArrayRef(_))
                    || (left.pointer_payload().is_some() && right.pointer_payload().is_some())
                    || left.requires_native_argument_input()
                    || right.requires_native_argument_input()
                    || left.written_argument().is_some()
                    || right.written_argument().is_some() =>
                {
                    if ArgumentKey::shared(&left) != ArgumentKey::shared(&right) {
                        return Some(false);
                    }
                }
                _ => return Some(false),
            }
        }
        Some(true)
    }
}

/// Shared arguments can have distinct producers for the same word.
/// Compare the stored carrier and scalar key when their identities differ.
fn same_carriers(
    left: &[Option<SharedMachineIntegerTerm>],
    right: &[Option<SharedMachineIntegerTerm>],
) -> bool {
    use crate::kernel::execution_value::storage_keys::ProgramStorageKey;
    left.len() == right.len()
        && left.iter().zip(right).all(|pair| match pair {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a == b
                    || ProgramStorageKey::machine(a.ty(), a.arithmetic_root())
                        == ProgramStorageKey::machine(b.ty(), b.arithmetic_root())
            }
            _ => false,
        })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    fn constructor(pointer: Pointer) -> AlgebraicTerm {
        let mut value = KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32.ptr()),
            AlgebraicValueType::Program(ProgramType::Int32),
        ]);
        value.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![
                AlgebraicValue::Program(ProgramValue::Pointer(pointer)),
                AlgebraicValue::Program(roots::int32_value(roots::folded_add(
                    roots::int32_var(Variable(999671)),
                    roots::int32_literal(1),
                ))),
            ],
        };
        value
    }

    #[test]
    fn algebraic_equality_requires_the_same_declaration_even_for_matching_names() {
        let _session = crate::kernel::VerificationSession::enter();
        let mut import = KernelTermImport::default();
        let empty = import.algebraic(&KernelMatch::test_scrutinee(vec![]));
        let field = import.algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32),
        ]));
        assert!(KernelTerm::try_algebraic_equal([empty, field]).is_err());
        let yes = KernelTerm::boolean_literal(true);
        assert!(KernelTerm::try_algebraic_equal([yes.clone(), yes]).is_err());
    }

    #[test]
    fn common_algebraic_equality_preserves_native_identity_and_exact_payloads() {
        let _session = crate::kernel::VerificationSession::enter();
        // Two producers of one logical pointer: distinct handles.
        let pointer = || {
            Pointer::new(
                Address::symbolic(Variable(999670)),
                ProgramType::Int32.ptr(),
            )
        };
        let a = constructor(pointer());
        let b = constructor(pointer());
        let ar = KernelTermImport::default().algebraic(&a);
        let br = KernelTermImport::default().algebraic(&b);
        assert_ne!(ar, br);
        let exports = KernelTermExport::machine_export_count();
        assert!(ar.algebraic_syntax_equal(&br));
        let conditions = [
            crate::kernel::StoredConditionTerm::algebraic_equal(&a, &b),
            crate::kernel::StoredConditionTerm::algebraic_equal(&b, &a),
        ];
        let roots = conditions
            .each_ref()
            .map(StoredConditionTerm::kernel_operand);
        assert!(matches!(
            roots[0].node(),
            KernelTermNode::AlgebraicEqual { .. }
        ));
        assert!(
            BooleanOperandView::Shared(&roots[0])
                .syntax_equal(BooleanOperandView::Shared(&roots[1]))
        );
        assert!(BooleanOperandView::Shared(&roots[0]).syntax_equal(conditions[1].operand_view()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for (root, condition) in roots.iter().zip(&conditions) {
            assert_eq!(
                format!("{:?}", KernelTermExport::stored_condition(root).unwrap()),
                format!("{condition:?}")
            );
        }
        let mut different = a.clone();
        different.algebraic_type = AlgebraicType::fixture(
            "OtherType".into(),
            different.algebraic_type.arguments().to_vec(),
            different.algebraic_type.shared_variants(),
            different.algebraic_type.schemas.clone(),
        );
        assert!(!ar.algebraic_syntax_equal(&KernelTermImport::default().algebraic(&different)));
        different = a;
        if let AlgebraicTermNode::Constructor { variant, .. } = &mut different.node {
            *variant = "OtherVariant".into();
        }
        assert!(!ar.algebraic_syntax_equal(&KernelTermImport::default().algebraic(&different)));
    }

    #[test]
    fn stored_constructor_equality_keeps_boolean_call_argument_spelling() {
        let _session = crate::kernel::VerificationSession::enter();
        let word = roots::int32_var(Variable(999674));
        let arguments = [
            crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_value(word.clone())),
            crate::kernel::ApplicationSlot::new(PureFunctionArgument::from(roots::shared_machine(
                MachineIntegerType::Int32,
                word,
            ))),
        ];
        let conditions = arguments.map(|arg| {
            let mut model =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Bool)]);
            let variable = model.clone();
            let application = SharedPureApplication::retained_slot_fixture(
                "constructor_boolean_field".into(),
                &[arg],
                crate::kernel::DeclaredResultType::none(),
            );
            let field = StoredConditionTerm::from_written_call(&application);
            model.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(ProgramValue::of_stored_bool(field))],
            };
            StoredConditionTerm::algebraic_equal(&model, &variable)
        });
        assert_eq!(conditions[0], conditions[1]);
        let facts =
            crate::kernel::ConditionFacts::default().with_inserted(conditions[0].clone(), false);
        for condition in &conditions {
            let root = condition.root().expect("shared constructor equality");
            assert_eq!(facts.stored_value(condition), Some(false));

            let exported = KernelTermExport::stored_condition(root).unwrap();
            for written in [condition, &exported] {
                let [left, _] = written.operand_view().written_algebraic_equality().unwrap();
                let AlgebraicTermNode::Constructor { fields, .. } = &left.node else {
                    panic!("expected constructor")
                };
                let [AlgebraicValue::Program(ProgramValue::Bool(word))] = fields.as_slice() else {
                    panic!("expected Boolean field")
                };
                let (_, condition) = word.cast_operand().expect("written Boolean cast");
                let call = crate::kernel::BooleanOperandView::Shared(condition)
                    .written_call()
                    .expect("Boolean call");
                assert_eq!(call.arity(), 1);
                let arg = call
                    .argument(0)
                    .machine_input()
                    .expect("Boolean call argument");
                assert_eq!(arg.ty(), MachineIntegerType::Int32);
                assert_eq!(arg.producer(), &roots::int32_var(Variable(999674)));
            }
        }
    }

    #[test]
    fn nested_algebraic_equalities_keep_each_operands_schema() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = KernelMatch::test_scrutinee(vec![]);
        let mut other = variable.clone();
        other.algebraic_type.schemas = AlgebraicSchemas::new(Default::default());
        assert_eq!(variable, other);
        let call = AlgebraicTerm {
            algebraic_type: variable.algebraic_type.clone(),
            node: AlgebraicTermNode::PureFunctionApplication {
                name: "pair".into(),
                arguments: vec![
                    PureFunctionArgument::algebraic(variable.clone()),
                    PureFunctionArgument::algebraic(other.clone()),
                ],
            },
        };
        for node in [
            AlgebraicTermNode::Constructor {
                variant: "Wrap".into(),
                fields: vec![AlgebraicValue::Algebraic(call)],
            },
            variable.node.clone(),
            AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![],
            },
            AlgebraicTermNode::PureFunctionApplication {
                name: "unit_value".into(),
                arguments: vec![],
            },
        ] {
            let operand = |model: &AlgebraicTerm| AlgebraicTerm {
                node: node.clone(),
                algebraic_type: model.algebraic_type.clone(),
            };
            let written = crate::kernel::StoredConditionTerm::boolean_equal_raw(
                crate::kernel::StoredConditionTerm::algebraic_equal(
                    &operand(&variable),
                    &operand(&other),
                ),
                crate::kernel::StoredConditionTerm::constant(false),
            );
            let root = written.root().expect("shared nested algebraic equality");
            assert!(!root.has_cached_native_argument());
            let KernelTermNode::BoolEqual { arguments } = root.node() else {
                panic!("expected Boolean equality")
            };
            let [left, right] = BooleanOperandView::Shared(&arguments[0])
                .written_algebraic_equality()
                .unwrap();
            if let AlgebraicTermNode::Constructor { fields, .. } = &left.node
                && let [AlgebraicValue::Algebraic(call)] = fields.as_slice()
            {
                let AlgebraicTermNode::PureFunctionApplication { arguments, .. } = &call.node
                else {
                    panic!("expected nested call");
                };
                let [
                    PureFunctionArgument::Algebraic(first),
                    PureFunctionArgument::Algebraic(second),
                ] = arguments.as_slice()
                else {
                    panic!("expected two algebraic arguments");
                };
                assert_eq!(
                    first.algebraic_type.schemas,
                    variable.algebraic_type.schemas
                );
                assert_eq!(second.algebraic_type.schemas, other.algebraic_type.schemas);
            }
            assert_eq!(left.node, node);
            assert_eq!(right.node, node);
            assert_eq!(left.algebraic_type.schemas, variable.algebraic_type.schemas);
            assert_eq!(right.algebraic_type.schemas, other.algebraic_type.schemas);
        }
    }

    #[test]
    fn stored_algebraic_equalities_preserve_top_level_calls_matches_and_conditionals() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = KernelMatch::test_scrutinee(vec![]);
        let operands = [
            AlgebraicTermNode::PureFunctionApplication {
                name: "algebraic_equality_operand".into(),
                arguments: vec![PureFunctionArgument::algebraic(variable.clone())],
            },
            AlgebraicTermNode::Match {
                scrutinee: Box::new(variable.clone()),
                arms: vec![AlgebraicResultMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                    body: variable.clone(),
                }],
            },
            AlgebraicTermNode::If {
                condition: crate::kernel::StoredConditionTerm::constant(false),
                then_term: Box::new(variable.clone()),
                else_term: Box::new(variable.clone()),
            },
        ]
        .map(|node| AlgebraicTerm {
            node,
            algebraic_type: variable.algebraic_type.clone(),
        });
        for left in &operands {
            for right in &operands {
                let stored = StoredConditionTerm::algebraic_equal(left, right);
                let root = stored.root().expect("shared equality");
                assert_eq!(
                    stored.operand_view().written_algebraic_equality(),
                    Some([left, right])
                );
                assert_eq!(KernelTermExport::stored_condition(root).unwrap(), stored);
            }
        }
    }

    #[test]
    fn common_algebraic_equality_keeps_operand_order_and_legacy_views() {
        let a = KernelMatch::test_scrutinee(vec![]);
        let mut b = a.clone();
        b.node = AlgebraicTermNode::Variable(Variable(999673));
        let condition = crate::kernel::StoredConditionTerm::algebraic_equal(&a, &b);
        let reversed = crate::kernel::StoredConditionTerm::algebraic_equal(&b, &a);
        assert_ne!(condition, reversed);
        let root = condition.kernel_operand();
        let reverse = reversed.kernel_operand();
        assert!(
            !BooleanOperandView::Shared(&root).syntax_equal(BooleanOperandView::Shared(&reverse))
        );
        let native = condition.operand_view();
        let retained = BooleanOperandView::Shared(&root);
        assert!(retained.syntax_equal(native));
        assert!(native.syntax_equal(retained));
    }

    #[test]
    fn common_algebraic_equality_observation_matches_native_guard_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(999672)),
            ProgramType::Int32.ptr(),
        );
        let native = crate::kernel::StoredConditionTerm::algebraic_equal(
            &constructor(pointer.clone()),
            &constructor(pointer),
        );
        let condition = native.kernel_operand();
        let format = MachineIntegerType::Int32;
        let branches = [roots::int32_literal(1), roots::int32_literal(2)];
        let common = KernelTerm::machine_if_shared(
            format,
            [condition, branches[0].clone(), branches[1].clone()],
        );
        let exports = KernelTermExport::machine_export_count();
        let observed = SharedMachineIntegerTerm::observe_shared(format, common).unwrap();
        let native = SharedMachineIntegerTerm::observe_shared(
            format,
            roots::machine_if(&native, branches[0].clone(), branches[1].clone()),
        )
        .unwrap();
        assert_eq!(observed, native);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!("../../../scaling_tests/kernel/primitives/kernel_term/algebraic_equality.rs");
}
