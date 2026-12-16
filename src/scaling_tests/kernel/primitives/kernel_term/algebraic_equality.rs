#[test]
fn common_algebraic_equality_visits_shared_constructor_pairs_once() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let key = AlgebraicValueType::Algebraic {
            name: "EqualityTree".into(),
            arguments: vec![],
        };
        let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
            AlgebraicVariantType {
                name: "Leaf".into(),
                fields: vec![AlgebraicValueType::Program(ProgramType::Int32Pointer)],
            },
            AlgebraicVariantType {
                name: "Branch".into(),
                fields: vec![key.clone(), key.clone()],
            },
        ]
        .into();
        let ty = AlgebraicType {
            rigid: false,
            name: "EqualityTree".into(),
            arguments: vec![],
            variants: variants.clone(),
            schemas: std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from(
                [(key, variants)],
            ))),
        };
        // Two producers of one logical pointer: distinct handles.
        let pointer = || {
            Pointer::new(
                Address::symbolic(Variable(999674)),
                ProgramType::Int32Pointer,
            )
        };
        let mut roots = [pointer(), pointer()].map(|pointer| {
            KernelTermImport::default().algebraic(&AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Leaf".into(),
                    fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
                },
            })
        });
        for _ in 0..size {
            roots = roots.map(|root| {
                KernelConstructor {
                    algebraic_type: ty.clone(),
                    variant: "Branch".into(),
                    fields: vec![root.clone(), root],
                }
                .into_term()
            });
        }
        assert_ne!(roots[0], roots[1]);
        let exports = (
            KernelTermExport::algebraic_export_count(),
            KernelTermExport::machine_export_count(),
        );
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            roots[0].algebraic_syntax_equal(&roots[1])
        });
        assert!(equal);
        assert!(work <= 5 * size + 20, "size={size} work={work}");
        assert_eq!(
            exports,
            (
                KernelTermExport::algebraic_export_count(),
                KernelTermExport::machine_export_count()
            )
        );
    }
}

#[test]
fn exact_call_carrier_equality_and_hash_are_constant_in_carrier_depth_once_keyed() {
    let format = MachineIntegerType::Int32;
    let mut repeated = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
        // Exact carriers differing only in a pointer's declared object
        // class, at the bottom of `size` nested exact calls.
        let pairs = [false, true].map(|qualified| {
            let pointer = Pointer::new(
                Address::symbolic(Variable(999750)),
                ProgramType::Int32Pointer,
            )
            .with_declared_object_class(qualified.then_some(
                crate::kernel::effective_type::CAccessClass::Scalar(
                    crate::kernel::effective_type::CScalarClass::Int,
                ),
            ));
            let exact = |application: SharedPureApplication| {
                SharedMachineIntegerTerm::from_shared(
                    format,
                    KernelTermImport::default().machine_call(format, &application),
                )
                .unwrap()
            };
            let mut carrier = exact(SharedPureApplication::intern_fixture(
                "carrier_pointer".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))],
            ));
            for _ in 0..size {
                carrier = exact(SharedPureApplication::intern_fixture(
                    "step".into(),
                    vec![PureFunctionArgument::from(carrier)],
                ));
            }
            let root = KernelTermImport::default().algebraic(&AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::PureFunctionApplication {
                    name: "wrap_word".into(),
                    arguments: vec![PureFunctionArgument::from(carrier.clone())],
                },
            });
            (root, PureFunctionArgument::from(carrier))
        });
        let [(left, left_argument), (right, right_argument)] = pairs;
        let roots = [left, right];
        assert_ne!(roots[0], roots[1]);
        // Carriers that differ only in declaration metadata are one Click
        // call identity, as their native keys are equal.
        let (
            PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(left_carrier)),
            PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(right_carrier)),
        ) = (&left_argument, &right_argument)
        else {
            panic!("machine word carriers");
        };
        assert_eq!(left_carrier.id(), right_carrier.id());
        let (equal, first) = crate::instrumentation::measure_deterministic_work(|| {
            use crate::kernel::execution_value::storage_keys::ArgumentKey;
            let keyed = ArgumentKey::native(&left_argument) == ArgumentKey::native(&right_argument);
            keyed && roots[0].algebraic_syntax_equal(&roots[1])
        });
        assert!(equal);
        // Keying each carrier is linear in its depth, once per session.
        assert!(first <= 20 * size + 50, "size={size} first={first}");
        let (equal, again) = crate::instrumentation::measure_deterministic_work(|| {
            roots[0].algebraic_syntax_equal(&roots[1])
        });
        assert!(equal);
        // The arguments themselves compare and hash by the keyed word.
        let ((equal, hashes), argument_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let hash = |argument: &PureFunctionArgument| {
                    use std::hash::{Hash, Hasher};
                    let mut state = std::collections::hash_map::DefaultHasher::new();
                    argument.hash(&mut state);
                    state.finish()
                };
                (
                    left_argument == right_argument,
                    [hash(&left_argument), hash(&right_argument)],
                )
            });
        assert!(equal);
        assert_eq!(hashes[0], hashes[1]);
        repeated.push((again, argument_work));
    }
    assert!(
        repeated.iter().all(|work| *work == repeated[0]),
        "repeated comparison or argument equality and hashing grows with carrier depth: \
         {repeated:?}"
    );
}
