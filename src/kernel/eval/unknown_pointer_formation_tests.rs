use super::*;

fn pointer(id: u64) -> Pointer {
    Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32.ptr())
}

/// A pointer to a block of its own, or a caller's argument: every argument
/// is in one block, at a symbolic offset.
fn named(argument: bool, id: u64) -> Pointer {
    if !argument {
        return pointer(id);
    }
    let offset = crate::kernel::test_terms::int32_var_offset(Variable(id), 4);
    Pointer::new(
        Address::new(AddressBase::ExternalArgument, offset),
        ProgramType::Int32.ptr(),
    )
}

fn view(value: &Pointer, start: u32, end: u32) -> ResourceFact {
    ResourceFact::view_memory(MemoryRange::from_pointer_value(
        value,
        &int32_literal(start),
        &int32_literal(end),
        4,
    ))
}

fn permits(
    value: &Pointer,
    bytes: u32,
    facts: &PureFactContext,
    resources: &ResourceContext,
) -> bool {
    permits_at(
        value,
        &value.address().offset_by_bytes(bytes),
        facts,
        resources,
    )
}

fn permits_at(
    value: &Pointer,
    position: &Address,
    facts: &PureFactContext,
    resources: &ResourceContext,
) -> bool {
    subobject_formation_guards(
        value,
        position,
        &ExecutionFacts::new(),
        &[],
        facts,
        resources,
    )
    .is_ok_and(|guards| {
        guards.iter().all(|guard| {
            facts.decide_boolean_operand(guard.condition.producer_view()) == Some(guard.value)
        })
    })
}

#[test]
fn formation_requires_the_original_domain_and_includes_one_past() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_100);
    let q = pointer(930_101);
    let root = PureFactContext::new();
    let resources = ResourceContext::new().unchecked_with_fact(view(&q, 0, 2));
    assert!(permits(&p, 0, &root, &ResourceContext::new()));
    assert!(!permits(&p, 4, &root, &ResourceContext::new()));
    let numeric = root.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&p.address().clone(), &q.address().clone()),
        true,
    );
    assert!(!permits(&p, 4, &numeric, &resources));
    let equality = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(&p.clone(), &q.clone()),
        true,
    );
    let full = numeric.clone().assume_proposition(equality.clone());
    assert!(permits(&p, 4, &full, &resources));
    assert!(permits(&p, 8, &full, &resources));
    assert!(!permits(&p, 12, &full, &resources));
    assert!(!permits(
        &p,
        4,
        &root,
        &ResourceContext::new().unchecked_with_fact(view(&p, 1, 1))
    ));
    let empty_coverage = p
        .opaque_coverage_fact(&MemoryRange::from_pointer_value(
            &p,
            &int32_literal(1u32),
            &int32_literal(1u32),
            4,
        ))
        .unwrap();
    assert!(!permits(
        &p,
        4,
        &root.assume_proposition(empty_coverage),
        &ResourceContext::new()
    ));
}

#[test]
fn member_coverage_does_not_follow_numeric_aliases() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_200);
    let q = pointer(930_201);
    let coverage = q
        .opaque_coverage_fact(&MemoryRange::from_pointer_value(
            &q,
            &int32_literal(0u32),
            &int32_literal(3u32),
            4,
        ))
        .unwrap();
    let aliased = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&p.address().clone(), &q.address().clone()),
        true,
    );
    let numeric = aliased.clone().assume_proposition(coverage);
    let empty = ResourceContext::new();
    assert!(!permits(&p, 8, &numeric, &empty));
    let equality = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(&p.clone(), &q.clone()),
        true,
    );
    let full = numeric.clone().assume_proposition(equality.clone());
    assert!(permits(&p, 12, &full, &empty));
    assert!(!permits(&p, 16, &full, &empty));
    let uncovered = aliased.assume_proposition(equality);
    assert!(!permits(&p, 8, &uncovered, &empty));
    let member = p
        .clone()
        .with_bounds(Some(SubobjectBounds::constant(p.address().clone(), 4)));
    assert!(!permits(&member, 8, &full, &empty));
}

/// A parameter names its bounds apart from its address. A pointer equality
/// carries coverage between two such names, admitted before or after it, and
/// an address equality does not.
#[test]
fn coverage_follows_a_pointer_equality_to_a_bounds_name_beside_its_address() {
    let p = pointer(930_300);
    let q = pointer(930_301).with_bounds_owner(Some(Address::symbolic(Variable(930_302))));
    let coverage = |value: &Pointer| {
        value
            .opaque_coverage_fact(&MemoryRange::from_pointer_value(
                value,
                &int32_literal(0u32),
                &int32_literal(3u32),
                4,
            ))
            .unwrap()
    };
    let equality = Proposition::condition_is(
        StoredConditionTerm::written_pointer_equal(&p.clone(), &q.clone()),
        true,
    );
    let addresses = Proposition::condition_is(
        StoredConditionTerm::address_equal(&p.address().clone(), &q.address().clone()),
        true,
    );
    for (covered, used) in [(&p, &q), (&q, &p)] {
        for equality_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut order = [equality.clone(), coverage(covered)];
            if !equality_first {
                order.reverse();
            }
            let facts = order
                .into_iter()
                .fold(PureFactContext::new(), PureFactContext::assume_proposition);
            assert!(facts.opaque_pointer_covers(used, used.address(), 12));
            assert!(!facts.opaque_pointer_covers(used, used.address(), 16));
        }
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new()
            .assume_proposition(addresses.clone())
            .assume_proposition(coverage(covered));
        assert!(!facts.opaque_pointer_covers(used, used.address(), 4));
    }
}

/// Reads look a cell up by the name that represents its pointer's class. More
/// coverage facts about one side of an equality do not choose that name.
#[test]
fn coverage_facts_do_not_change_the_name_a_pointer_class_is_represented_by() {
    let p = pointer(930_310);
    let q = pointer(930_311);
    let representative = |ranges: u32| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new();
        for start in 0..ranges {
            facts = facts.assume_proposition(
                p.opaque_coverage_fact(&MemoryRange::from_pointer_value(
                    &p,
                    &int32_literal(start),
                    &int32_literal(start + 1),
                    4,
                ))
                .unwrap(),
            );
        }
        for bytes in [0, 4, 8] {
            facts
                .equality_graph
                .register_address(&q.address().offset_by_bytes(bytes));
        }
        let facts = facts.assume_proposition(Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&p, &q),
            true,
        ));
        let class = facts.equality_graph.canonical_pointer(p.address());
        class.unwrap().representative
    };
    let expected = representative(1);
    assert_eq!(expected, q.address().base);
    assert_eq!(representative(16), expected);
}

/// A symbolic index is found from the pointer it is formed from, or from the
/// position without the index.
#[test]
fn coverage_through_an_equal_pointer_reaches_a_symbolic_index() {
    use crate::kernel::test_terms::{int32_variable, root_condition::signed_less_than};
    for argument in [false, true] {
        let p =
            named(argument, 930_650).with_bounds_owner(Some(Address::symbolic(Variable(930_651))));
        let q = named(argument, 930_652);
        let [index, length] = [930_653, 930_654].map(int32_variable);
        let position = p.address().offset_by_typed_elements(
            MachineOperandView::Shared(&index),
            4,
            false,
            false,
        );
        let formed = Pointer::new(position.clone(), ProgramType::Int32.ptr())
            .with_bounds_owner(p.bounds_owner().cloned());
        for end in [length, int32_literal(9u32)] {
            let _session = crate::kernel::VerificationSession::enter();
            let range = MemoryRange::from_pointer_value(&q, &int32_literal(0u32), &end, 4);
            let equal = Proposition::condition_is(
                StoredConditionTerm::written_pointer_equal(&p.clone(), &q.clone()),
                true,
            );
            let unbounded = PureFactContext::new()
                .assume_proposition(q.opaque_coverage_fact(&range).unwrap())
                .assume_proposition(equal)
                .assume_condition_field(
                    signed_less_than(index.clone(), int32_literal(0u32)),
                    false,
                );
            assert!(!unbounded.opaque_pointer_covers(&p, &position, 4));
            let bounded = unbounded
                .assume_condition_field(signed_less_than(index.clone(), end.clone()), true);
            assert!(bounded.opaque_pointer_covers(&p, &position, 4));
            assert!(bounded.opaque_pointer_covers(&formed, &position, 4));
        }
    }
}

/// Whatever order coverage and equalities at a distance arrive in, and on
/// either side of a fork, the index offers a covering fact exactly when the
/// stated range of another pointer known equal contains the access.
#[test]
fn coverage_through_equal_pointers_matches_an_independent_model() {
    const NAMES: usize = 4;
    #[derive(Clone)]
    struct Model {
        facts: PureFactContext,
        /// The group of each pointer, and its place from the group's origin.
        places: Vec<(usize, i64)>,
        ranges: Vec<(usize, i64, i64, Proposition)>,
    }
    let mut seed = 23_u64;
    let mut next = |bound: u64| {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        (seed >> 33) % bound
    };
    let mut covered = 0;
    for round in 0..2 {
        let argument = round % 2 == 1;
        let _session = crate::kernel::VerificationSession::enter();
        let names = (0..NAMES as u64)
            .map(|index| {
                named(argument, 930_700 + index)
                    .with_bounds_owner(Some(Address::symbolic(Variable(930_800 + index))))
            })
            .collect::<Vec<_>>();
        let moved = |index: usize, elements: i64| {
            Pointer::new(
                names[index].address().offset_by_bytes(elements as u32 * 4),
                ProgramType::Int32.ptr(),
            )
            .with_bounds_owner(names[index].bounds_owner().cloned())
        };
        let mut forks = vec![Model {
            facts: PureFactContext::new(),
            places: (0..NAMES).map(|index| (index, 0)).collect(),
            ranges: Vec::new(),
        }];
        for step in 0..10 {
            if step == 4 {
                forks.push(forks[0].clone());
            }
            for fork in &mut forks {
                let (a, b) = (next(NAMES as u64) as usize, next(NAMES as u64) as usize);
                let (group, at) = fork.places[a];
                if next(3) == 0 && group != fork.places[b].0 {
                    let distance = next(4) as i64;
                    let equality = StoredConditionTerm::written_pointer_equal(
                        &names[a].clone(),
                        &moved(b, distance),
                    );
                    fork.facts = std::mem::take(&mut fork.facts)
                        .assume_proposition(Proposition::condition_is(equality, true));
                    let (kept, place) = fork.places[b];
                    let shift = place + distance - at;
                    for entry in &mut fork.places {
                        if entry.0 == group {
                            *entry = (kept, entry.1 + shift);
                        }
                    }
                } else {
                    let start = next(6) as i64;
                    let end = start + next(4) as i64;
                    let range = MemoryRange::from_pointer_value(
                        &names[a],
                        &int32_literal(start as u32),
                        &int32_literal(end as u32),
                        4,
                    );
                    let fact = names[a].opaque_coverage_fact(&range).unwrap();
                    fork.facts = std::mem::take(&mut fork.facts).assume_proposition(fact.clone());
                    fork.ranges.push((a, start, end, fact));
                }
                for (index, name) in names.iter().enumerate() {
                    let (group, place) = fork.places[index];
                    for at in (0..8i64).step_by(2) {
                        let count = 1 + next(3) as i64;
                        let covering = fork
                            .ranges
                            .iter()
                            .filter(|(owner, start, end, _)| {
                                let (other, origin) = fork.places[*owner];
                                other == group
                                    && origin + start <= place + at
                                    && place + at + count <= origin + end
                            })
                            .collect::<Vec<_>>();
                        let expected = !covering.is_empty();
                        let position = name.address().offset_by_bytes(at as u32 * 4);
                        let bytes = count as u32 * 4;
                        let place = format!("step {step}, pointer {index}, {count} at {at}");
                        let candidates = fork.facts.equality_graph.nearby_coverage_facts(
                            name.bounds_owner().unwrap(),
                            name.address(),
                            &position,
                            bytes,
                        );
                        assert!(candidates.len() <= 8, "{place}: {candidates:?}");
                        // Facts under the pointer's own name are found first.
                        let own = covering.iter().any(|(owner, ..)| *owner == index);
                        assert!(
                            own || expected
                                == covering.iter().any(|(.., fact)| candidates.contains(fact)),
                            "{place}"
                        );
                        // The check itself cannot place every argument at a
                        // distance from another, so it may refuse there.
                        let covers = fork.facts.opaque_pointer_covers(name, &position, bytes);
                        assert!(covers == expected || expected && argument, "{place}");
                        covered += usize::from(expected);
                    }
                }
            }
        }
    }
    assert!(covered > 20, "{covered}");
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/eval/unknown_pointer_formation_tests.rs");
}

#[test]
fn allocation_bounds_require_positive_ownership_and_grant_no_read_permission() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_400);
    let allocation =
        ResourceFact::own_designated_allocation(p.clone(), &AllocationSize::int32(12u32));
    let root = PureFactContext::new();
    let coverage = allocation.allocation_bounds_fact(&root).unwrap();
    let context = root.clone().assume_proposition(coverage);
    assert!(permits(&p, 12, &context, &ResourceContext::new()));
    assert!(!permits(&p, 16, &context, &ResourceContext::new()));
    let resources = ResourceContext::new().unchecked_with_fact(allocation.clone());
    assert!(!resources.permits_memory_read(p.address(), 4, &context));
    let empty = ResourceFact::own_quantity(allocation.resource().clone(), 0u32);
    assert!(empty.allocation_bounds_fact(&root).is_none());
}

#[test]
fn slice_entry_span_keeps_the_selected_count_producer() {
    let _session = crate::kernel::VerificationSession::enter();
    let count = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::UInt64),
        "contract_slice_count".into(),
        vec![],
    );
    let data = pointer(930_451).with_element_count(crate::kernel::test_terms::uint64_literal(0));
    let slice = data.with_replaced_element_count(count.clone());
    let exports = KernelTermExport::machine_export_count();
    let (span, coverage) =
        crate::kernel::api::contract_certification::slice_parameter_entry_facts(slice.shared())
            .unwrap();
    let covered =
        SubobjectBounds::covered_wide_range(&coverage.expect("opaque slice coverage")).unwrap();
    assert_eq!(covered.retained_bounds().1.root(), Some(&count));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!count.has_cached_native_argument());
    let input = ExecutionValue::Shared(KernelTerm::shared_pointer_value(slice.shared().clone()));
    let function = program_function(
        ProgramType::Void,
        "slice_metadata",
        vec![program_parameter("p", ProgramType::Int32.slice().ptr())],
        program_skip(),
    );
    let entry = crate::kernel::program_function_contract_entry(
        &ExecutionState::new(),
        &function,
        &[ProgramExpression::value(input)],
    )
    .unwrap();
    assert!(entry.facts().iter().any(|fact| {
        if fact.proposition() != &span { return false; }
        let Proposition::ConditionIs(condition, true) = fact.proposition() else { return false };
        matches!(condition.operand_view().comparison(),
            Some((MachineIntegerType::UInt64, CompareRelation::LessEqual, [MachineOperandView::Shared(root), _])) if root == &count)
    }));
}

#[test]
fn slice_entry_bounds_allow_formation_without_read_authority() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_450);
    // A slice parameter is one wide pointer whose count is 2.
    let slice = p
        .clone()
        .with_element_count(crate::kernel::test_terms::uint64_literal(2));
    let state = ExecutionState::new().with_local("data", ProgramValue::Pointer(slice.clone()));
    let function = program_function(
        ProgramType::Void,
        "slice_metadata",
        vec![program_parameter("p", ProgramType::Int32.slice().ptr())],
        program_skip(),
    );
    let entry = crate::kernel::program_function_contract_entry(
        &state,
        &function,
        &[ProgramExpression::value(ProgramValue::Pointer(slice))],
    )
    .unwrap();
    let context = entry
        .facts()
        .iter()
        .fold(PureFactContext::new(), |facts, fact| {
            facts.assume_proposition(fact.proposition().clone())
        });
    let resources = ResourceContext::new();
    assert!(permits(&p, 8, &context, &resources));
    assert!(!permits(&p, 12, &context, &resources));
    assert!(!resources.permits_memory_read(p.address(), 4, &context));
}

#[test]
fn fixed_array_reference_bounds_allow_formation_without_read_authority() {
    let _session = crate::kernel::VerificationSession::enter();
    for bytes in [0, 4, 16] {
        let p = pointer(930_460 + u64::from(bytes));
        let state = ExecutionState::new().with_local("data", ProgramValue::Pointer(p.clone()));
        let function = program_function(
            ProgramType::Void,
            "array_metadata",
            vec![
                program_parameter("p", ProgramType::Int32.ptr()).with_fixed_reference_bounds(bytes),
            ],
            program_skip(),
        );
        let entry = crate::kernel::program_function_contract_entry(
            &state,
            &function,
            &[ProgramExpression::value(ProgramValue::Pointer(p.clone()))],
        )
        .unwrap();
        let context = entry
            .facts()
            .iter()
            .fold(PureFactContext::new(), |facts, fact| {
                facts.assume_proposition(fact.proposition().clone())
            });
        let resources = ResourceContext::new();
        assert!(permits(&p, bytes, &context, &resources));
        assert!(!permits(&p, bytes + 1, &context, &resources));
        assert!(!resources.permits_memory_read(p.address(), 4, &context));
    }
}

#[test]
fn well_formed_range_terms_do_not_establish_an_opaque_domain() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_500);
    let range = MemoryRange::from_pointer_value(&p, &int32_literal(0u32), &int32_literal(3u32), 4);
    let state = |facts: Vec<Proposition>| {
        facts
            .into_iter()
            .fold(PureFactContext::new(), |context, fact| {
                context.assume_proposition(fact)
            })
    };
    let numeric = state(crate::kernel::memory_range_span_guard_spellings(&range));
    assert!(!permits(&p, 4, &numeric, &ResourceContext::new()));
    let admitted = state(crate::kernel::admitted_memory_range_span_facts(&range));
    assert!(permits(&p, 12, &admitted, &ResourceContext::new()));
    assert!(!permits(&p, 16, &admitted, &ResourceContext::new()));
}

#[test]
fn native_coverage_keeps_high_bits_and_interior_bytes() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = pointer(930_600);
    let start = 1u64 << 32;
    let range = MemoryRange::from_pointer_value_wide(
        &p,
        &uint64_literal(start),
        &uint64_literal(start + 2),
        4,
    );
    let coverage = p.opaque_coverage_fact(&range).unwrap();
    let context = PureFactContext::new().assume_proposition(coverage.clone());
    let position = |index| {
        p.address().offset_by_typed_elements(
            MachineOperandView::Shared(&uint64_literal(index)),
            4,
            true,
            true,
        )
    };
    assert!(context.opaque_pointer_covers(&p, &position(start + 1), 4));
    assert!(context.opaque_pointer_covers(&p, &position(start + 2), 0));
    assert!(!context.opaque_pointer_covers(&p, &position(start + 2), 4));
    assert!(!context.opaque_pointer_covers(&p, &position(1), 0));
    let (allowed, used) = crate::kernel::assumptions::collect_consulted_premises(|| {
        context.opaque_pointer_covers(&p, &position(start + 1), 0)
    });
    assert!(allowed && used.contains(&coverage));
    assert!(!PureFactContext::new().opaque_pointer_covers(&p, &position(start + 1), 0));
    let record =
        MemoryRange::from_pointer_value_wide(&p, &uint64_literal(0), &uint64_literal(2), 16);
    let context =
        PureFactContext::new().assume_proposition(p.opaque_coverage_fact(&record).unwrap());
    assert!(context.opaque_pointer_covers(&p, &p.address().offset_by_bytes(4), 4));
    assert!(!context.opaque_pointer_covers(&p, &p.address().offset_by_bytes(31), 4));
}

#[test]
fn implicit_indexed_stores_require_zero_based_signed_bounds() {
    use super::super::expression::{IndexedAccess, indexed_access_bounds};
    use crate::kernel::test_terms as t;
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::new(
        AddressBase::ExternalArgument,
        t::int32_var_offset(Variable(933_104), 4),
    );
    let base = Pointer::new(address.clone(), ProgramType::Int32.ptr());
    let target = ProgramExpression::Load(Box::new(ProgramExpression::Add(
        Box::new(ProgramExpression::Variable("data".into())),
        Box::new(ProgramExpression::Variable("index".into())),
    )));
    let state = ExecutionState::new()
        .with_local("data", ProgramValue::Pointer(base))
        .with_local("index", t::int32_variable_value(933_105));
    let bounds = |range| {
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range));
        indexed_access_bounds(
            &state.clone().with_resource_context(resources),
            &target,
            IndexedAccess::ImplicitStore,
        )
    };
    assert!(bounds(t::int32_literal_range(address.clone(), 0, 4)).is_some());
    assert!(bounds(t::int32_literal_range(address.clone(), 1, 4)).is_none());
    assert!(
        bounds(t::uint64_range(
            address,
            t::uint64_literal(0),
            t::uint64_literal(1 << 33),
            4
        ))
        .is_none()
    );
}

fn split_formation_fixture() -> (
    Pointer,
    Address,
    PureFactContext,
    ResourceContext,
    ResourceFact,
) {
    let p = Pointer::new(
        Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(930_999), 4),
        ),
        ProgramType::Int32.ptr(),
    );
    use crate::kernel::test_terms::{int32_variable, root_condition as c};
    let from = int32_variable(930_601);
    let to = int32_variable(930_602);
    let i = int32_variable(930_603);
    let facts = PureFactContext::new()
        .assume_condition_field(c::signed_less_than(int32_literal(0), from.clone()), true)
        .assume_condition_field(c::signed_less_equal(from.clone(), i.clone()), true)
        .assume_condition_field(c::signed_less_than(i.clone(), to.clone()), true)
        .assume_condition_field(c::signed_less_equal(to.clone(), int32_literal(8)), true);
    let position = p
        .address()
        .offset_by_elements(MachineOperandView::Shared(&i), 4);
    let owner = ResourceFact::own_memory(MemoryRange::from_pointer_value(&p, &from, &to, 4));
    let resources = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_fact(ResourceFact::view_memory(MemoryRange::from_pointer_value(
            &p,
            &int32_literal(0u32),
            &from,
            4,
        )))
        .unchecked_with_fact(owner.clone())
        .unchecked_with_fact(ResourceFact::view_memory(MemoryRange::from_pointer_value(
            &p,
            &to,
            &int32_literal(8u32),
            4,
        )));
    resources.admit_memory_input(&facts);
    (p, position, facts, resources, owner)
}

#[test]
fn formation_selects_the_containing_symbolic_piece_beside_prefix_and_suffix_views() {
    let _session = crate::kernel::VerificationSession::enter();
    let (p, position, facts, resources, owner) = split_formation_fixture();
    assert!(
        permits_at(&p, &position, &facts, &resources),
        "the owned middle piece contains the queried position"
    );
    let zero = resources
        .fork_with_equalities(&facts)
        .without_exact_representation(&owner)
        .unwrap()
        .unchecked_with_fact(ResourceFact::own_quantity(owner.resource().clone(), 0u32));
    zero.admit_memory_input(&facts);
    assert!(!permits_at(&p, &position, &facts, &zero));
    assert!(permits_at(&p, &position, &facts, &resources));
}

#[test]
fn null_pointer_zero_offsets_use_scalar_evidence_and_preserve_refusals() {
    for (wide, unsigned) in [(false, false), (true, false), (true, true)] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = match (wide, unsigned) {
            (true, true) => MachineIntegerType::UInt64,
            (true, false) => MachineIntegerType::Int64,
            (false, _) => MachineIntegerType::Int32,
        };
        let offset = crate::kernel::test_terms::machine_variable(format, Variable(933_000));
        let alias = crate::kernel::test_terms::machine_variable(format, Variable(933_001));
        let constant = |bits| crate::kernel::test_terms::machine_literal(format, bits);
        let equal = |a, b| {
            Proposition::condition_is(
                if wide {
                    crate::kernel::test_terms::root_condition::int64_equal(a, b)
                } else {
                    crate::kernel::test_terms::root_condition::int32_equal(a, b)
                },
                true,
            )
        };
        let root = PureFactContext::new();
        let zero = equal(offset.clone(), constant(0));
        let alias_zero = equal(alias.clone(), constant(0));
        let linked = root
            .clone()
            .assume_proposition(equal(offset.clone(), alias));
        let known = linked.clone().assume_proposition(alias_zero);
        let cases = [
            (root.clone(), false),
            (root.clone().assume_proposition(zero), true),
            (known.clone(), true),
            (linked, false),
            (
                root.assume_proposition(equal(offset.clone(), constant(1))),
                false,
            ),
        ];
        for (facts, expected_zero) in cases {
            let result = pointer_offset_by_elements_paths(
                &ExecutionState::new(),
                Pointer::new(Address::null(), ProgramType::Int32.ptr()),
                &offset,
                4,
                unsigned,
                wide,
                ExecutionFacts::new(),
                Vec::new(),
                &facts,
            );
            assert_eq!(result.len(), 1);
            if expected_zero {
                // The facts permit the formation; the result keeps its
                // written offset rather than being respelled as null.
                assert!(matches!(&result[0].outcome,
                    ExpressionOutcome::Value(ProgramValue::Pointer(value))
                        if value.address().is_in_null_block()
                            && value.address() != &Address::null()));
            } else {
                assert!(matches!(
                    &result[0].outcome,
                    ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic)
                ));
            }
        }
    }
}

#[test]
fn a_registered_zero_index_permits_null_pointer_formation() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let address = Address::symbolic(Variable(933_100));
    let load = crate::kernel::eval::load_variable_for_exact_cell(
        &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        &address,
        LoadKind::Int32,
        4,
    );
    let facts = PureFactContext::new().assume_condition_field(
        crate::kernel::test_terms::root_condition::int32_equal(
            crate::kernel::test_terms::int32_var(load),
            crate::kernel::test_terms::int32_literal(0),
        ),
        true,
    );
    let result = pointer_offset_by_elements_paths(
        &ExecutionState::new(),
        Pointer::new(Address::null(), ProgramType::Int32.ptr()),
        &crate::kernel::test_terms::int32_read(ProgramPoint::at(&memory), address),
        4,
        false,
        false,
        ExecutionFacts::new(),
        Vec::new(),
        &facts,
    );
    assert!(matches!(result.as_slice(), [ExpressionPath {
        outcome: ExpressionOutcome::Value(ProgramValue::Pointer(value)), ..
    }] if value.address().is_in_null_block()));
}
