use super::*;
use crate::kernel::VerificationSession;

fn call(name: &str, arguments: Vec<PureFunctionArgument>) -> Address {
    Address::new(
        AddressBase::PureFunctionApplication(SharedPureApplication::intern(name.into(), arguments)),
        AddressOffset::constant(0),
    )
}
fn word(id: u64) -> KernelTerm {
    crate::kernel::test_terms::int32_var(Variable(id))
}
fn argument(id: u64) -> PureFunctionArgument {
    PureFunctionArgument::SharedMachine(crate::kernel::test_terms::int32_index(word(id)))
}
fn pointer_argument(p: Address) -> PureFunctionArgument {
    PureFunctionArgument::Value(ProgramValue::Pointer(Pointer::new(
        p,
        ProgramType::Int32Pointer,
    )))
}
fn equal_pointer_arguments(graph: &mut EqualityGraph, p: &Address, q: &Address) {
    graph.add_pointer_equality(
        &Pointer::new(p.clone(), ProgramType::Int32Pointer),
        &Pointer::new(q.clone(), ProgramType::Int32Pointer),
    );
}

fn equal(a: &Address, b: &Address) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::written_address_equal(&a.clone(), &b.clone()),
        true,
    )
}

#[test]
fn pointer_calls_follow_late_model_aliases_and_displaced_addresses() {
    let _session = VerificationSession::enter();
    let ty = super::algebraic_tests::model_type(
        "Handle",
        AlgebraicValueType::Program(ProgramType::Int32Pointer),
    );
    let a = super::algebraic_tests::variable(&ty, 10);
    let b = super::algebraic_tests::variable(&ty, 11);
    let f = |x| call("handle", vec![PureFunctionArgument::algebraic(x)]);
    let (left, right) = (f(a.clone()), f(b.clone()));
    let mut graph = EqualityGraph::default();
    let shifted = |p: &Address| p.with_offset(AddressOffset::constant(8));
    assert!(!graph.are_equal(&shifted(&left), &shifted(&right)));
    graph.add_algebraic_equality(&a, &b);
    assert!(graph.are_equal(&left, &right));
    assert!(graph.are_equal(&shifted(&left), &shifted(&right)));
    assert!(!graph.are_equal(&left, &shifted(&right)));
    assert!(!graph.are_equal(
        &left,
        &call("other", vec![PureFunctionArgument::algebraic(b)])
    ));
}

#[test]
fn pointer_calls_keep_sorts_order_states_and_noninjectivity() {
    let _session = VerificationSession::enter();
    let mut graph = EqualityGraph::default();
    let p = Address::symbolic(Variable(30));
    let q = Address::symbolic(Variable(31));
    let memory = SymbolicMemory::new().with_block(p.base.clone(), 4);
    let changed = memory
        .clone()
        .store(p.clone(), crate::kernel::test_terms::int32_value(word(32)));
    let array = |memory: &SymbolicMemory, pointer, element_type| PureFunctionArgument::ArrayRef {
        point: Some(crate::kernel::ProgramPoint::of_memory(memory)),
        pointer: ProgramValue::Pointer(Pointer::new(pointer, ProgramType::Int32Pointer)),
        element_type,
    };
    let a = call(
        "select",
        vec![array(&memory, p.clone(), ProgramType::Int32)],
    );
    let b = call(
        "select",
        vec![array(&memory, q.clone(), ProgramType::Int32)],
    );
    assert!(!graph.are_equal(&a, &b));
    graph.add_equality(&p, &q);
    assert!(!graph.are_equal(&a, &b));
    equal_pointer_arguments(&mut graph, &p, &q);
    assert!(graph.are_equal(&a, &b));
    assert!(!graph.are_equal(
        &a,
        &call(
            "select",
            vec![array(&changed, q.clone(), ProgramType::Int32)]
        )
    ));
    assert!(!graph.are_equal(
        &a,
        &call("select", vec![array(&memory, q, ProgramType::UInt32)])
    ));
    let a = call("pair", vec![argument(33), argument(34)]);
    let b = call("pair", vec![argument(34), argument(33)]);
    assert!(!graph.are_equal(&a, &b));
    assert!(!graph.are_equal(
        &call("typed", vec![argument(33)]),
        &call(
            "typed",
            vec![PureFunctionArgument::SharedMachine(
                crate::kernel::test_terms::shared_machine(
                    crate::kernel::MachineIntegerType::UInt32,
                    crate::kernel::test_terms::uint32_var(Variable(33))
                )
            )]
        )
    ));
    assert!(!graph.are_equal(&a, &call("pair", vec![argument(33)])));
    graph.add_equality(&a, &b);
    assert!(!graph.are_int32_equal(&word(33), &word(34)));
}

#[test]
fn pointer_call_evidence_stays_scoped() {
    let _session = VerificationSession::enter();
    let (a, b) = (
        call("get", vec![argument(50)]),
        call("get", vec![argument(51)]),
    );
    let p = Address::symbolic(Variable(52));
    let premise = Proposition::condition_is(
        crate::kernel::test_terms::root_condition::int32_equal(word(50), word(51)),
        true,
    );
    let held = equal(&p, &a);
    let goal = equal(&p, &b);
    let base = PureFactContext::new().assume_proposition(held.clone());
    assert!(!base.contains_known(&goal));
    let child = base.clone().assume_proposition(premise.clone());
    assert!(child.contains_known(&goal));
    assert!(!base.contains_known(&goal));
    assert!(
        !PureFactContext::new()
            .assume_proposition(premise)
            .contains_known(&goal)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/pointer_call_tests.rs");
}

#[test]
fn pointer_call_address_equality_does_not_merge_result_domains() {
    let _session = VerificationSession::enter();
    let a = call("left", vec![argument(61)]);
    let b = call("right", vec![argument(61)]);
    let left = Pointer::new(a.clone(), ProgramType::Int32Pointer);
    let right = Pointer::new(b.clone(), ProgramType::Int32Pointer);
    let context = PureFactContext::new().assume_proposition(equal(&a, &b));
    assert!(!context.pointer_provenance_match(&left, &right));
    let complete = context.clone().assume_condition_field(
        StoredConditionTerm::reduced_pointer_equal(&left.clone(), &right.clone()),
        true,
    );
    assert!(complete.pointer_provenance_match(&left, &right));
    assert!(!context.pointer_provenance_match(&left, &right));
}
