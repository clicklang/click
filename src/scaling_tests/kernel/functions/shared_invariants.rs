use super::*;
use crate::kernel::{
    ResourceChildField, ResourceChildSpec, ResourceFieldType, VerificationSession,
};

fn shared_definitions() -> (
    ResourceFieldSchema,
    CompositeResourceDefinition,
    CompositeResourceDefinition,
) {
    let schema = ResourceFieldSchema::new(vec![(
        "value".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let definition = |name| {
        CompositeResourceDefinition::new(
            name,
            vec![program_parameter("p", ProgramType::Int32)],
            None,
            false,
            vec![],
            vec![],
        )
        .with_instance_schema(Some(schema.clone()))
    };
    let binder = InstanceId::from_variable(Variable(90));
    let argument = || crate::kernel::program_expression::variable("p");
    let invariant = definition("invariant").with_children(vec![ResourceChildSpec {
        name: "cell".into(),
        resource: "leaf".into(),
        binding: binder,
        arguments: vec![SpecExpression::ProgramExpression(argument())],
        field_bindings: vec![ResourceChildField::Parent(0)],
    }]);
    // Compute the same fixed-footprint information as Surface before it
    // admits a `shares` clause. Raw definitions have conservative defaults.
    let mut definitions = [invariant, definition("leaf").with_sealed(true)];
    crate::kernel::propagate_body_reach(&mut definitions);
    let [invariant, leaf] = definitions;
    (schema, invariant, leaf)
}

fn input(
    name: &str,
    binder: InstanceId,
    schema: &ResourceFieldSchema,
    access: InstanceAccess,
    prepared: &crate::kernel::PreparedCompositeResourceDefinitions,
) -> ResourceSpec {
    ResourceSpec::instance(
        binder,
        name.into(),
        schema.clone(),
        ResourceSpec::declared(
            ResourceFamily::Composite,
            ResourceAccessMode::Own,
            name.into(),
            vec![crate::kernel::program_expression::variable("p")],
            vec![ProgramType::Int32],
            ResourceTransferRole::Borrow,
            ResourceStateSource::Current,
        )
        .unwrap(),
        ResourceTransferRole::Borrow,
        ResourceStateSource::Current,
    )
    .unwrap()
    .with_instance_access(access, prepared)
    .unwrap()
}

/// Exercise the actual opening and closing operations without C parsing
/// or proof search. Reverse field order so projection must use equations.
fn shared_opening_work(width: usize) -> impl Fn(u32, usize) -> (usize, usize, usize, usize) {
    let (leaf_schema, template, leaf) = shared_definitions();
    let schema = ResourceFieldSchema::new(
        (0..width)
            .map(|i| {
                (
                    format!("value{i}"),
                    ResourceFieldType::Program(ProgramType::Int32),
                )
            })
            .collect(),
    )
    .unwrap();
    let children = (0..width)
        .map(|i| ResourceChildSpec {
            name: format!("cell{i}"),
            binding: InstanceId::from_variable(Variable(90 + i as u64)),
            field_bindings: vec![ResourceChildField::Parent(width - 1 - i)],
            ..template.children[0].clone()
        })
        .collect();
    let invariant = template
        .with_children(children)
        .with_instance_schema(Some(schema.clone()));
    let prepared = crate::kernel::PreparedCompositeResourceDefinitions::new(vec![
        invariant.clone(),
        leaf.clone(),
    ]);
    let binder = invariant.children[0].binding;
    let receiver = input(
        "leaf",
        binder,
        &leaf_schema,
        InstanceAccess::Atomic,
        &prepared,
    );
    let library = ProgramFunction::new(ProgramType::Int32, "op", vec![], ProgramStatement::Skip)
        .with_resource_summary(vec![receiver.clone()], vec![receiver]);
    let function =
        ProgramFunction::new(ProgramType::Int32, "client", vec![], ProgramStatement::Skip)
            .with_composite_resource_definitions(vec![invariant.clone(), leaf]);
    let make_instance = move |i: u32| {
        ResourceInstance::new(
            InstanceId::from_variable(Variable(1000 + u64::from(i))),
            "invariant".into(),
            vec![int32(i).into()].into(),
            schema.clone(),
            vec![int32(0).into(); width].into(),
        )
        .unwrap()
    };
    let target = make_instance(0).identity();
    move |unrelated: u32, previous: usize| {
        let definitions = function.composite_resource_definitions();
        let facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        let mut ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        for i in 0..=unrelated {
            let instance = make_instance(i);
            let fact = ResourceFact::own(Resource::Instance(instance.clone()));
            resources = resources.unchecked_with_fact(fact.clone());
            let (support, _) = resources.unique_owned_occurrence_for_fact(&fact).unwrap();
            ledger = ledger
                .borrow_shared_input(holder, support, &instance)
                .unwrap();
        }
        let stranger = ledger.fresh_participant().unwrap();
        let mut state = ExecutionState::new()
            .with_resource_context(resources)
            .with_borrow_ledger(Some(ledger))
            .with_borrow_participant(Some(holder));
        let mut budget = ExecutionBudget::for_new_execution();
        let exchange = |state: &ExecutionState, budget: &mut ExecutionBudget| {
            let parent = state.owned_resource_instance(target).unwrap();
            assert!(state.resource_instance_fields(target).is_none());
            let stale = state.clone().with_borrow_participant(Some(stranger));
            assert!(stale.check_shared_input(parent).is_err());
            let mut open =
                open_shared_instance(state, parent, &invariant, definitions, &facts, budget)
                    .unwrap()
                    .state;
            let opening = open.shared_opening.unwrap();
            let mut map = ResourceBindings::new();
            let child = open
                .resource_path_identity(target, &[format!("cell{}", width - 1)])
                .unwrap();
            map.insert_instance(binder, child);
            let (spent, selected) = crate::instrumentation::measure_deterministic_work(|| {
                opening
                    .perform(open.resources(), library.contract_interface(), &map)
                    .unwrap()
            });
            assert_eq!(spent.updated, Some(width - 1));
            assert!(
                spent
                    .perform(open.resources(), library.contract_interface(), &map)
                    .is_err()
            );
            open.shared_opening = Some(spent);
            let closed = close_shared_instance(&open, parent, &invariant, definitions, &facts)
                .unwrap()
                .state;
            assert!(closed.retired_resource_instance(target).is_none());
            assert_ne!(
                parent.fields(),
                closed.owned_resource_instance(target).unwrap().fields()
            );
            (closed, selected)
        };
        let (((), total), _) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..previous {
                    state = exchange(&state, &mut budget).0;
                }
            })
        });
        let (((_, selected), work), persistent) =
            crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| exchange(&state, &mut budget))
            });
        (work, persistent, total, selected)
    }
}

#[test]
fn shared_opening_uses_current_loan() {
    let _session = VerificationSession::enter();
    let run = shared_opening_work(1);
    let sizes = [1, 16, 64, 256];
    for samples in [sizes.map(|n| run(n, 1)), sizes.map(|n| run(1, n as usize))] {
        for pair in samples.windows(2) {
            assert!(
                pair[1].0 <= 2 * pair[0].0 && pair[1].1 <= 2 * pair[0].1,
                "an opening walked unrelated inputs or earlier openings: {samples:?}"
            );
        }
        for (n, (_, _, total, _)) in sizes.into_iter().zip(samples) {
            assert!(
                total <= samples[0].2 * n as usize * 2,
                "repeated openings: {samples:?}"
            );
        }
    }
}

#[test]
fn shared_opening_scales_with_exposed_fields_and_selects_one_child() {
    let _session = VerificationSession::enter();
    let samples = [4, 16, 64].map(|width| shared_opening_work(width)(2, 1));
    for pair in samples.windows(2) {
        assert!(
            pair[0].0 > 0 && pair[1].0 <= 7 * pair[0].0,
            "opening and closing grew faster than the model: {samples:?}"
        );
        assert!(
            pair[0].3 > 0 && pair[1].3 <= 2 * pair[0].3,
            "selecting one atomic input walked its siblings: {samples:?}"
        );
    }
}

/// Outstanding siblings share the same invariant. Joining the oldest
/// cannot take back the youngest's share. Returning the whole family
/// rejoins each fork once, including when the parent joins in FIFO order.
#[test]
fn shared_worker_scales_with_the_selected_loan() {
    use crate::kernel::threads::{JoinRuntimeAssumption, ThreadContext};
    let _session = VerificationSession::enter();
    let (schema, invariant, leaf) = shared_definitions();
    let prepared = crate::kernel::PreparedCompositeResourceDefinitions::new(vec![
        invariant.clone(),
        leaf.clone(),
    ]);
    let shared = input(
        "invariant",
        InstanceId::from_variable(Variable(91)),
        &schema,
        InstanceAccess::Shared,
        &prepared,
    );
    let worker = program_function(
        ProgramType::Int32,
        "worker",
        vec![program_parameter("p", ProgramType::Int32)],
        program_return(crate::kernel::program_expression::int32_literal(0)),
    )
    .with_composite_resource_definitions(vec![invariant, leaf])
    .with_resource_summary(vec![shared.clone()], vec![shared])
    .with_contract(
        vec![],
        vec![],
        vec![],
        vec![
            FunctionContractClaim::body_safety(),
            FunctionContractClaim::ensure_resource(0, 0),
        ],
        true,
    )
    .with_resource_derived_mutable_frame()
    .with_divergence(true);
    let environment = ExecutionEnvironment::new().with_function_instance_binders(&worker);
    let worker = crate::kernel::program_recursive_function_contract_hypothesis(worker).unwrap();
    let target = InstanceId::from_variable(Variable(1000));
    let facts = PureFactContext::new();
    let run = |n: usize| {
        let mut resources = ResourceContext::new_with_equalities(&facts);
        let mut ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        for i in 0..=n {
            let instance = ResourceInstance::new(
                InstanceId::from_variable(Variable(1000 + i as u64)),
                if i == 0 {
                    "invariant".into()
                } else {
                    "other".into()
                },
                vec![int32(i as u32).into()].into(),
                schema.clone(),
                vec![int32(0).into()].into(),
            )
            .unwrap();
            let fact = ResourceFact::own(Resource::Instance(instance.clone()));
            resources = resources.unchecked_with_fact(fact.clone());
            let (support, _) = resources.unique_owned_occurrence_for_fact(&fact).unwrap();
            ledger = ledger
                .borrow_shared_input(holder, support, &instance)
                .unwrap();
        }
        let state = ExecutionState::new()
            .with_population_creation_tracking()
            .with_resource_context(resources)
            .with_borrow_ledger(Some(ledger))
            .with_borrow_participant(Some(holder));
        let mut context = ThreadContext::new(state).unwrap();
        let mut budget = ExecutionBudget::for_new_execution();
        let check = |context: &ThreadContext| {
            let state = context.parent();
            state
                .check_shared_input(state.owned_resource_instance(target).unwrap())
                .unwrap();
            assert!(state.resource_instance_fields(target).is_none());
        };
        let mut handles = Vec::new();
        let spawn = |context: &ThreadContext, budget: &mut ExecutionBudget| {
            context
                .spawn(&worker, None, int32(0), &facts, &environment, budget)
                .unwrap()
                .unwrap()
        };
        let join = |context: &ThreadContext, handle| {
            context
                .join(handle, JoinRuntimeAssumption::ValidJoinSucceeds, &facts)
                .unwrap()
                .0
        };
        for _ in 0..n {
            let (next, handle) = spawn(&context, &mut budget);
            context = next;
            handles.push(handle);
        }
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let (next, handle) = spawn(&context, &mut budget);
                handles.push(handle);
                context = join(&next, handles[0]);
                check(&context);
            })
        });
        let ((), recovery) = crate::instrumentation::measure_deterministic_work(|| {
            for handle in handles.into_iter().skip(1) {
                context = join(&context, handle);
                check(&context);
            }
        });
        (work, persistent, recovery)
    };
    let sizes = [2, 8, 32];
    let samples = sizes.map(run);
    for (n, (work, persistent, recovery)) in sizes.into_iter().zip(samples) {
        assert!(
            work > 0 && work <= samples[0].0 * 2 && persistent <= samples[0].1 * 3,
            "launch and first join walked unrelated loans or workers: {samples:?}"
        );
        assert!(
            recovery <= samples[0].2 * n,
            "recovering all shares grew faster than the number of forks: {samples:?}"
        );
    }
}

#[test]
fn opening_refreshes_selected_ranges_without_walking_the_retained_frame() {
    let sample = |selected: u64, unrelated: u64| {
        let _session = VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let ranges = |first: u64, count: u64| {
            (first..first + count).fold(ResourceContext::new(), |frame, id| {
                frame.unchecked_with_fact(ResourceFact::own_memory(
                    MemoryRange::new_with_element_width(
                        Address::new(AddressBase::Heap(id), AddressOffset::constant(0)),
                        &KernelTerm::int32_literal(0),
                        &KernelTerm::int32_literal(1),
                        if id % 2 == 0 { 1 } else { 4 },
                    ),
                ))
            })
        };
        let state = ExecutionState::new().with_resource_context(ranges(1000, unrelated));
        let body = ranges(1, selected);
        let mut boundaries = Vec::new();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            refresh_memory(
                &state,
                &body,
                &[],
                Variable(999_991),
                &assumptions,
                &mut boundaries,
            )
        });
        assert!(result.unwrap().memory().has_call_memory_havoc());
        assert_eq!(boundaries.len() as u64, selected);
        work
    };
    let frame = [4, 16, 64].map(|n| sample(2, n));
    let body = [4, 16, 64].map(|n| sample(n, 2));
    assert!(frame[0] > 0 && frame[2] <= 2 * frame[0] + 32, "{frame:?}");
    assert!(body[2] <= 24 * body[0] + 32, "{body:?}");
}

#[test]
fn a_variable_payload_keeps_the_frame_without_enumerating_it() {
    use crate::kernel::{MemorySegment, program_expression as c, test_terms as t};
    let samples = [4, 16, 64, 256].map(|size| {
        let _session = VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let cell = |id| Address::new(AddressBase::Heap(id), AddressOffset::constant(0));
        let segment = |name, end| {
            ResourceSpec::owned_memory(MemorySegment::new(
                c::variable(name),
                c::int32_literal(0),
                end,
            ))
        };
        let mut definitions = [CompositeResourceDefinition::new(
            "buffer",
            vec![
                program_parameter("length", ProgramType::Int32.ptr()),
                program_parameter("data", ProgramType::Int32.ptr()),
            ],
            None,
            false,
            vec![
                segment("length", c::int32_literal(1)),
                segment("data", c::load(c::variable("length"))),
            ],
            vec![],
        )];
        crate::kernel::propagate_body_reach(&mut definitions);
        let buffer = ResourceFact::own_composite(
            "buffer".into(),
            vec![t::int32_pointer(cell(1)), t::int32_pointer(cell(2))],
        );
        let frame = (0..size).fold(ResourceContext::new(), |frame, index| {
            frame.unchecked_with_fact(ResourceFact::own_memory(t::int32_literal_range(
                cell(1000 + index),
                0,
                1,
            )))
        });
        let state = ExecutionState::new().with_resource_context(frame);
        let unit = OwnedFootprintDerivation::new(&definitions, &state, &assumptions)
            .unit_footprint(&buffer)
            .unwrap();
        assert!(!unit.complete);
        assert_eq!(unit.required.len(), 1);
        assert_eq!(unit.required[0].base(), &cell(1));

        let body = ResourceContext::new().unchecked_with_fact(buffer);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            refresh_memory(
                &state,
                &body,
                &definitions,
                Variable(999_992),
                &assumptions,
                &mut Vec::new(),
            )
        });
        let after = result.unwrap();
        let kept = CallKeptRanges::recorded_on(after.memory()).unwrap();
        assert!(kept.holds_access(&cell(1000 + size / 2), 4, &assumptions));
        assert!(!kept.holds_access(&cell(1), 4, &assumptions));
        assert!(!kept.holds_access(&cell(2), 4, &assumptions));
        work
    });
    assert!(
        samples[0] > 0 && samples[3] <= 2 * samples[0] + 32,
        "{samples:?}"
    );
}

/// Ordinary wrappers expose the fixed cell before a mutually recursive
/// suffix. Projection visits each wrapper once and stops at the cycle.
#[test]
fn required_bytes_survive_wrapping_a_recursive_payload() {
    use crate::kernel::{MemorySegment, program_expression as c, test_terms as t};
    let samples = [2, 8, 32, 128].map(|depth| {
        let _session = VerificationSession::enter();
        let name = |i: usize| format!("wrapper_{i:03}");
        let mut definitions = (0..depth + 2)
            .map(|i| {
                let next = if i == depth + 1 { depth } else { i + 1 };
                let mut clauses = Vec::new();
                if i == depth - 1 {
                    clauses.push(ResourceSpec::owned_memory(MemorySegment::new(
                        c::variable("p"),
                        c::int32_literal(0),
                        c::int32_literal(1),
                    )));
                }
                clauses.push(ResourceSpec::composite(
                    ResourceAccessMode::Own,
                    name(next),
                    vec![c::variable("p")],
                    vec![ProgramType::Int32.ptr()],
                ));
                CompositeResourceDefinition::new(
                    name(i),
                    vec![program_parameter("p", ProgramType::Int32.ptr())],
                    None,
                    false,
                    clauses,
                    vec![],
                )
            })
            .collect::<Vec<_>>();
        crate::kernel::propagate_body_reach(&mut definitions);
        let definitions =
            crate::kernel::PreparedCompositeResourceDefinitions::new(definitions).definitions();
        assert!(
            definitions
                .iter()
                .all(CompositeResourceDefinition::owned_footprint_reaches_unnamed_memory)
        );
        let cell = Address::new(AddressBase::Heap(1), AddressOffset::constant(0));
        let head = ResourceFact::own_composite(name(0), vec![t::int32_pointer(cell.clone())]);
        let state = ExecutionState::new();
        let assumptions = PureFactContext::new();
        let (unit, work) = crate::instrumentation::measure_deterministic_work(|| {
            OwnedFootprintDerivation::new(&definitions, &state, &assumptions)
                .unit_footprint(&head)
                .unwrap()
        });
        assert!(!unit.complete);
        assert_eq!(unit.required.len(), 1);
        assert_eq!(unit.required[0].base(), &cell);
        work
    });
    assert!(
        samples[3] > 8 * samples[0] && samples.windows(2).all(|pair| pair[1] <= 5 * pair[0] + 64),
        "{samples:?}"
    );
}
