use super::*;
use crate::kernel::{
    CppBindingContract, CppObjectConversion, InstanceIntroduction, ReferenceBindingKind,
    VerificationSession,
};

fn binding(kind: ReferenceBindingKind) -> ReferenceBindingContract {
    ReferenceBindingContract::Cpp(CppBindingContract {
        conversion: CppObjectConversion::new("Derived", "Base"),
        kind,
    })
}

fn consumed_instance(binder: InstanceId, name: &str) -> ResourceSpec {
    ResourceSpec::instance(
        binder,
        name.into(),
        ResourceFieldSchema::new(vec![]).unwrap(),
        ResourceSpec::composite(ResourceAccessMode::Own, "cell".into(), vec![], vec![]),
        ResourceTransferRole::Consume,
        ResourceStateSource::Entry,
    )
    .unwrap()
}

fn owned(identity: InstanceId, family: &str) -> ResourceInstance {
    ResourceInstance::new(
        identity,
        family.into(),
        vec![].into(),
        ResourceFieldSchema::new(vec![("value".into(), ResourceFieldType::Integer)]).unwrap(),
        vec![AlgebraicValue::Integer(IntegerTerm::constant_i64(0))].into(),
    )
    .unwrap()
}

/// A reference binding's acquisition names each held instance by its binder,
/// and its release reads them back from the view it consumes: one binding
/// lookup per binder the contract declares and one instance lookup per
/// consumed binder, however many other instances the caller holds. The work
/// grows with the class's held resources alone.
#[test]
fn reference_binding_holds_cost_the_binders_the_contract_declares() {
    let _session = VerificationSession::enter();
    let id = |n: u64| InstanceId::from_variable(Variable(n));
    let mut by_held = Vec::new();
    for held in [1u64, 4, 16] {
        let mut samples = Vec::new();
        for unrelated in [16u64, 64, 256] {
            let mut acquire = FunctionContractInterface::new(ProgramType::Void, vec![]);
            let mut bindings = ResourceBindings::new();
            let mut context = ResourceContext::new();
            for index in 0..unrelated {
                context = context.unchecked_with_fact(ResourceFact::own(Resource::Instance(
                    owned(id(900_000 + index), "noise"),
                )));
            }
            for index in 0..held {
                acquire.resource_requires.push(consumed_instance(
                    id(1_000 + index),
                    &format!("held{index}"),
                ));
                bindings.insert_instance(id(1_000 + index), id(2_000 + index));
                context = context.unchecked_with_fact(ResourceFact::own(Resource::Instance(
                    owned(id(2_000 + index), "cell"),
                )));
            }
            let caller = ExecutionState::new().with_resource_context(context.clone());
            let (acquired, acquire_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    reference_binding_holds(
                        &binding(ReferenceBindingKind::AcquireMutable),
                        &acquire,
                        Some(&bindings),
                        &caller,
                    )
                });
            let Some(ReferenceBindingHolds::Acquired(holds)) = acquired else {
                panic!("the acquisition names its held instances");
            };
            assert_eq!(holds.len() as u64, held);
            assert_eq!(holds[0], (std::sync::Arc::from("held0"), id(2_000)));

            let point = caller.program_point().id();
            let view = owned(id(3_000), "Base").introduced(
                InstanceIntroduction::at(
                    point,
                    &crate::kernel::model_fields::ModelMint::Produced {
                        callee: "binding".into(),
                        by_proof_step: false,
                    },
                    None,
                )
                .with_binding(BindingProvenance::Holds(holds.clone())),
            );
            let caller = ExecutionState::new().with_resource_context(
                context.unchecked_with_fact(ResourceFact::own(Resource::Instance(view))),
            );
            let mut release = FunctionContractInterface::new(ProgramType::Void, vec![]);
            release
                .resource_requires
                .push(consumed_instance(id(4_000), "object_resource"));
            let mut bindings = ResourceBindings::new();
            bindings.insert_instance(id(4_000), id(3_000));
            let (released, release_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    reference_binding_holds(
                        &binding(ReferenceBindingKind::ReleaseMutable),
                        &release,
                        Some(&bindings),
                        &caller,
                    )
                });
            let Some(ReferenceBindingHolds::Released(restored)) = released else {
                panic!("the release reads what its acquisition retained");
            };
            assert_eq!(restored, holds);
            samples.push((acquire_work, release_work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0] == pair[1]),
            "held {held}: work grew with unrelated instances: {samples:?}"
        );
        by_held.push(samples[0]);
    }
    assert_eq!(
        by_held
            .iter()
            .map(|(acquire, _)| *acquire)
            .collect::<Vec<_>>(),
        [1, 4, 16],
        "acquisition work is one per held binder: {by_held:?}"
    );
    assert!(
        by_held.iter().all(|(_, release)| *release == by_held[0].1),
        "release work is one per consumed binder: {by_held:?}"
    );
}
