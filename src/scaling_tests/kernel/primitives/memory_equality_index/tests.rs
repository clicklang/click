// Scaling tests of `src/kernel/primitives/memory_equality_index.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{MachineCastSpelling, test_terms as roots};

#[test]
fn wide_read_keeps_full_buffer_index_beside_a_batch_cursor() {
    let mut samples = Vec::new();
    for count in [0_u64, 4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(989_200), 1),
        );
        let prefix = roots::uint64_var(Variable(989_201));
        let local = roots::uint64_var(Variable(989_202));
        let full = roots::uint64_var(Variable(989_203));
        let batch = Address::symbolic(Variable(989_204));
        let query = Address::symbolic(Variable(989_205));
        let global = base.offset_by_typed_elements(roots::view(&full), 1, true, true);
        let mut aliases = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(
                    &batch.clone(),
                    &base.offset_by_typed_elements(roots::view(&prefix), 1, true, true),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(
                    &query.clone(),
                    &batch.offset_by_elements(roots::view(&roots::int32_variable(989_206)), 1),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(
                    &query.clone(),
                    &batch.offset_by_typed_elements(roots::view(&local), 1, true, true),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&query.clone(), &global),
                true,
            );
        for i in 0..count {
            aliases = aliases.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &query.clone(),
                    &batch.offset_by_elements(roots::view(&roots::int32_variable(990_000 + i)), 1),
                ),
                true,
            );
        }
        let facts = aliases.clone().assume_condition_field(
            roots::conditions::uint64_less_than(full.clone(), roots::uint64_literal(22208)),
            true,
        );
        let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(
            ResourceFact::view_memory(crate::kernel::test_terms::wide_range(
                base.clone(),
                crate::kernel::test_terms::uint64_literal(0),
                crate::kernel::test_terms::uint64_literal(22208),
                1,
            )),
        );
        let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.permits_memory_read(&query, 1, &facts)
        });
        assert!(
            permitted,
            "alignment: {:?}",
            resources.read_access(&query, 1, &facts).map(|c| c
                .source
                .index
                .graph
                .pointer_at_base_with_wide_index(&query, &base))
        );
        samples.push(work);
        assert!(!resources.permits_memory_read(&query, 2, &facts));
        assert!(!resources.permits_memory_read(&query, 1, &aliases));
        let boundary = aliases.assume_condition_field(
            roots::conditions::uint64_equal(full, roots::uint64_literal(22208)),
            true,
        );
        assert!(!resources.permits_memory_read(&query, 1, &boundary));
        assert!(!ResourceContext::new().permits_memory_read(&query, 1, &facts));
    }
    assert!(
        samples[4] <= samples[1] * 3 + 128,
        "batch read alignment scanned aliases: {samples:?}"
    );
    {
        let costs = samples.clone();
        let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 64);
        assert!(indexed(&costs), "indexed work: {costs:?}");
        let scanned = costs
            .iter()
            .zip([0u64, 4, 16, 64, 256])
            .map(|(work, size)| work + usize::try_from(size).unwrap())
            .collect::<Vec<_>>();
        assert!(
            !indexed(&scanned),
            "the smaller fixture must detect a visit per unrelated item: {costs:?}"
        );
    }
}

#[test]
fn wide_read_keeps_native_index_beside_a_narrow_alias() {
    let mut samples = Vec::new();
    for count in [16_u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let bytes = Address::symbolic(Variable(986_000));
        let alternate = Address::symbolic(Variable(986_001));
        let native_index = roots::uint64_var(Variable(986_002));
        let narrow = alternate.offset_by_elements(roots::view(&roots::int32_variable(986_003)), 1);
        let wide = bytes.offset_by_typed_elements(roots::view(&native_index), 1, true, true);
        let query = Address::symbolic(Variable(986_004));
        let mut facts = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&query.clone(), &narrow),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&query.clone(), &wide),
                true,
            )
            .assume_condition_field(
                roots::conditions::uint64_less_than(
                    native_index.clone(),
                    roots::uint64_literal(15),
                ),
                true,
            );
        let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(
            ResourceFact::view_memory(crate::kernel::test_terms::wide_range(
                bytes,
                crate::kernel::test_terms::uint64_literal(0),
                crate::kernel::test_terms::uint64_literal(15),
                1,
            )),
        );
        for item in 0..count {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(987_000 + item)),
                    &query.clone(),
                ),
                true,
            );
        }
        resources.admit_memory_input(&facts);
        let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.permits_memory_read(&query, 1, &facts)
        });
        assert!(
            permitted,
            "native bounds remain available beside a narrow alias"
        );
        assert!(!resources.permits_memory_read(&query, 2, &facts));
        assert!(!ResourceContext::new().permits_memory_read(&query, 1, &facts));
        samples.push(work);
    }
    assert!(
        samples[3] <= samples[0] * 3 + 128,
        "native read alignment scanned its address class: {samples:?}"
    );
}

#[test]
fn wide_cursor_advance_keeps_its_native_producer_beside_narrow_aliases() {
    use crate::kernel::test_terms as t;
    let mut samples = Vec::new();
    for count in [4_u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let bytes = Address::new(
            AddressBase::ExternalArgument,
            t::int32_var_offset(Variable(988_400), 1),
        );
        let cursor = Address::symbolic(Variable(988_402));
        let remaining = t::uint64_var(Variable(988_403));
        let advance = t::uint64_var(Variable(988_404));
        let length = t::uint64_var(Variable(988_410));
        let prefix = t::uint64_var(Variable(988_411));
        let low = |root| {
            t::machine_cast_spelled(
                MachineCastSpelling::UInt32From64,
                crate::kernel::MachineIntegerType::UInt64,
                crate::kernel::MachineIntegerType::Int32,
                root,
            )
        };
        let narrow_offset = t::int32_difference(low(prefix.clone()), low(remaining.clone()));
        let narrow = bytes.offset_by_elements(t::view(&narrow_offset), 1);
        let wide_offset = t::uint64_binary(
            crate::kernel::MachineBinaryOp::Subtract,
            prefix.clone(),
            remaining.clone(),
        );
        let wide = bytes.offset_by_typed_elements(t::view(&wide_offset), 1, true, true);
        let bytes_value =
            crate::kernel::Pointer::new(bytes.clone(), crate::kernel::ProgramType::UInt8.ptr());
        let cursor_value =
            crate::kernel::Pointer::new(cursor.clone(), crate::kernel::ProgramType::UInt8.ptr());
        let aliases = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::reduced_pointer_equal(
                    &cursor_value.clone(),
                    &bytes_value.clone().with_address(wide),
                ),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::reduced_pointer_equal(
                    &cursor_value.clone(),
                    &bytes_value.clone().with_address(narrow),
                ),
                true,
            );
        let mut facts = aliases
            .clone()
            .assume_condition_field(
                t::root_condition::uint64_less_equal(prefix.clone(), length.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_less_equal(remaining.clone(), prefix.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_equal(advance.clone(), t::uint64_literal(22208)),
                true,
            )
            .assume_condition_field(
                t::root_condition::uint64_less_equal(advance.clone(), remaining.clone()),
                true,
            );
        for value in [&length, &prefix, &remaining] {
            facts = facts.assume_condition_field(
                t::root_condition::uint64_less_equal(
                    value.clone(),
                    t::uint64_literal(i32::MAX as u64),
                ),
                true,
            );
        }
        for item in 0..count {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(989_000 + item)),
                    &cursor.clone(),
                ),
                true,
            );
        }
        let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(
            ResourceFact::view_memory(
                t::uint64_range(bytes.clone(), t::uint64_literal(0), length, 1)
                    .with_pointer_carrier(&bytes_value),
            ),
        );
        let query = cursor.offset_by_typed_elements(t::view(&advance), 1, true, true);
        let permits = |resources: &ResourceContext,
                       query: &Address,
                       facts: &PureFactContext,
                       provenance: (&Address, Option<&Address>)| {
            resources.permits_designated_pointer_position(query, &cursor, provenance, facts)
        };
        let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
            permits(&resources, &query, &facts, cursor_value.access_provenance())
        });
        assert!(permitted, "the advancing cursor keeps its native bounds");
        assert!(!permits(
            &ResourceContext::new(),
            &query,
            &facts,
            cursor_value.access_provenance()
        ));
        assert!(!permits(
            &resources,
            &query,
            &aliases,
            cursor_value.access_provenance()
        ));
        assert!(!permits(
            &resources,
            &query,
            &facts,
            (
                &Address::symbolic(Variable(988_406)),
                cursor_value.bounds_owner()
            )
        ));
        assert!(!permits(
            &resources,
            &cursor.offset_by_typed_elements(
                t::view(&t::uint64_literal(1u64 << 32)),
                1,
                true,
                true
            ),
            &facts,
            cursor_value.access_provenance()
        ));
        assert!(!permits(
            &resources,
            &cursor.offset_by_typed_elements(t::view(&advance), 2, true, true),
            &facts,
            cursor_value.access_provenance()
        ));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "advancing a native cursor scanned aliases: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn constant_base_interior_lookup_scales_with_selected_range() {
    let mut samples = Vec::new();
    for count in [16_u32, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let parent = Address::symbolic(Variable(950_000));
        let model = Address::symbolic(Variable(950_001));
        let parameter = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(950_002), 4),
        );
        let old_read = parent.with_offset(crate::kernel::test_terms::int32_var_offset(
            Variable(950_003),
            4,
        ));
        let cursor = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(950_004), 4),
        );
        let prefix = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&parameter, &parent),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&old_read.clone(), &model.clone()),
                true,
            );
        let resources = ResourceContext::new_with_equalities(&prefix).unchecked_with_facts(
            (0..count).map(|index| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                    model.clone(),
                    index * 8 + 2,
                    index * 8 + 6,
                ))
            }),
        );
        // A late base alias must update the indexed payload, not force a
        // search through all the other spans relative to that same base.
        let facts = prefix
            .clone()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &old_read),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &model),
                true,
            );
        resources.admit_memory_input(&facts);
        let required = ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
            cursor.clone(),
            4,
            6,
        ));
        let (remaining, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources
                .clone()
                .without_fact_incrementally(&required, &facts)
        });
        assert!(remaining.is_some());
        assert!(resources.permits_memory_read(&cursor.offset_by_bytes(16), 8, &facts));
        assert!(
            resources
                .clone()
                .without_fact_incrementally(&required, &prefix)
                .is_none()
        );
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 2),
        "interior lookup grew faster than indexed paths: {samples:?}"
    );
    assert!(
        samples[3] <= samples[0] * 3,
        "interior lookup followed unrelated same-base spans: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.4s in the parallel gate"]
fn modeled_pointer_alias_field_lookup_scales_with_selected_addresses() {
    let mut previous = None;
    for count in [4_u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let parent = Address::symbolic(Variable(940_000));
        let model = Address::symbolic(Variable(940_001));
        let parameter = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(940_002), 4),
        );
        let old_read = parent.with_offset(crate::kernel::test_terms::int32_var_offset(
            Variable(940_003),
            4,
        ));
        let cursor = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(940_004), 4),
        );
        let prefix = PureFactContext::new()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&parameter, &parent),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&old_read.clone(), &model.clone()),
                true,
            );
        let resources = ResourceContext::new_with_equalities(&prefix).unchecked_with_facts(
            (0..count).map(|index| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    old_read.offset_by_bytes(index * 16),
                    0,
                    1,
                    8,
                ))
            }),
        );
        // Publish the cursor alias after the suppliers. Only address
        // applications affected by this equality may be reindexed.
        let facts = prefix
            .clone()
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &old_read.clone()),
                true,
            )
            .assume_condition_field(
                StoredConditionTerm::address_equal(&cursor.clone(), &model),
                true,
            );
        resources.admit_memory_input(&facts);
        let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.permits_memory_read(&cursor.offset_by_bytes(16), 8, &facts)
        });
        assert!(permitted);
        if let Some(previous) = previous {
            assert_eq!(
                work, previous,
                "selected-address work changed with {count} suppliers"
            );
        }
        previous = Some(work);
        assert!(!resources.permits_memory_read(&cursor.offset_by_bytes(16), 8, &prefix));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn mixed_span_read_hits_and_misses_do_not_scan_unrelated_ranges() {
    let mut samples = Vec::new();
    for size in [16_u32, 64, 256, 1024] {
        let base = Address::symbolic(Variable(851_030));
        let alias = Address::symbolic(Variable(851_031));
        let empty = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&empty)
            .unchecked_with_fact(view(&base, 0, 4))
            .unchecked_with_fact(view(&base, 1, 2));
        for index in 1..=size {
            resources =
                resources.unchecked_with_fact(view(&base, index * 8, index * 8 + 1 + index % 2));
        }
        let facts = empty.assume_condition_field(
            StoredConditionTerm::address_equal(&base, &alias.clone()),
            true,
        );
        resources.admit_memory_input(&facts);
        let at = |offset| alias.with_offset(AddressOffset::constant(offset));
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    resources
                        .concrete_read_entries(&at(2), 2, &facts)
                        .unwrap()
                        .count(),
                    1
                );
                assert!(resources.permits_memory_read(&at(2), 2, &facts));
                assert!(!resources.permits_memory_read(&at(4), 1, &facts));
                assert!(!resources.permits_memory_read(&at(2), 3, &facts));
            })
        });
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "read checker scanned unrelated ranges: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "interval lookup scanned unrelated ranges: {samples:?}"
    );
}

#[test]
fn a_read_does_not_materialize_all_covering_views() {
    let mut samples = Vec::new();
    for size in [16_u32, 64, 256, 1024] {
        let base = Address::symbolic(Variable(851_040));
        let facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for end in 1..=size {
            resources = resources.unchecked_with_fact(view(&base, 0, end));
        }
        let (allowed, work) = crate::persistent::measure_persistent_work(|| {
            resources.permits_memory_read(&base, 1, &facts)
        });
        assert!(allowed);
        samples.push((size, work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "a read enumerated every covering view: {samples:?}"
    );
}

#[test]
fn logical_field_coordinates_keep_symbolic_offsets_without_scanning_aliases() {
    let mut samples = Vec::new();
    for size in [4u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = Address::symbolic(Variable(955_930))
            .offset_by_elements(roots::view(&roots::int32_variable(955_931)), 4);
        let alias = Address::symbolic(Variable(955_932));
        let mut resources = ResourceContext::new_with_equalities(&PureFactContext::new())
            .unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(owner.clone(), 2, 4),
            ));
        for i in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(
                    Address::symbolic(Variable(956_000 + i)),
                    0,
                    4,
                ),
            ));
        }
        let mut context = PureFactContext::new()
            .assume_proposition(Proposition::ResourceComposition(resources))
            .assume_condition_field(
                StoredConditionTerm::address_equal(&owner.clone(), &alias.clone()),
                true,
            );
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &alias.clone(),
                    &Address::symbolic(Variable(957_000 + i)),
                ),
                true,
            );
        }
        context
            .composition_object_resources
            .advance_memory_equalities(&context);
        let ((selected, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                context
                    .composition_object_resources
                    .memory_address_spelling(&alias.offset_by_bytes(8), &context)
            })
        });
        assert_eq!(selected, Some(owner.offset_by_bytes(8)));
        samples.push((work, map_work));
    }
    assert!(
        samples[2].0 <= samples[0].0 * 2 + 64,
        "logical read lookup scanned unrelated entries: {samples:?}"
    );
    assert!(
        samples[2].1 <= samples[0].1 * 3 + 128,
        "logical read lookup copied unrelated indexes: {samples:?}"
    );
}

#[test]
fn prepared_access_provenance_misses_do_not_scan_overlapping_suppliers() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let base = Address::symbolic(Variable(960_000));
        let unrelated_origin = Address::symbolic(Variable(960_001));
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for end in 1..=size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(base.clone(), 0, end),
            ));
        }
        resources.admit_memory_input(&facts);
        assert!(resources.permits_designated_memory_read(
            &base.offset_by_bytes(1),
            Some((&base, None)),
            4,
            &facts
        ));
        assert!(!resources.permits_memory_read(&base.offset_by_bytes(size * 4 + 1), 4, &facts));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(!resources.permits_designated_memory_read(
                    &base.offset_by_bytes(1),
                    Some((&unrelated_origin, None)),
                    4,
                    &facts
                ));
            }
        });
        samples.push(work);
    }
    eprintln!("prepared provenance misses: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn prepared_object_provenance_lookup_does_not_enumerate_same_object_views() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let base = Address::symbolic(Variable(961_000));
        let missing = Address::symbolic(Variable(961_001));
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for end in 1..=size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(base.clone(), 0, end),
            ));
        }
        resources.admit_memory_input(&facts);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(resources.memory_object_evidence(&base, &facts).is_some());
                assert!(resources.memory_object_evidence(&missing, &facts).is_none());
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn prepared_write_and_storage_refusals_do_not_scan_owner_buckets() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let base = Address::symbolic(Variable(962_000));
        let missing = Address::symbolic(Variable(962_001));
        let query = base.offset_by_bytes(4);
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for end in 1..=size {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(base.clone(), 0, end),
            ));
        }
        resources.admit_memory_input(&facts);
        assert!(
            resources
                .designated_memory_write_range(&query, Some((&base, None)), 4, &facts)
                .is_some()
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(
                    resources
                        .designated_memory_write_range(&query, Some((&missing, None)), 4, &facts)
                        .is_none()
                );
                assert!(!resources.owns_designated_storage_access(
                    &query,
                    (&missing, None),
                    4,
                    &facts
                ));
                assert!(!resources.permits_designated_storage_read(
                    &query,
                    Some((&missing, None)),
                    4,
                    &facts
                ));
                assert!(!resources.permits_designated_pointer_position(
                    &query,
                    &base,
                    (&missing, None),
                    &facts
                ));
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

fn check_constant_owner_overlap_population(views: bool, late: bool) {
    let mut samples = Vec::new();
    for count in [4_u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let q = Address::symbolic(Variable(8_770_000));
        let p = Address::symbolic(Variable(8_770_001));
        let empty = PureFactContext::new();
        let facts = empty.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
            true,
        );
        let range = |base: Address, a: u32, b: u32| {
            crate::kernel::test_terms::int32_width_range(base, a, b, 1)
        };
        let mut frame = ResourceContext::new_with_equalities(if late { &empty } else { &facts });
        for index in 0..count {
            let footprint = range(q.clone(), index * 8, index * 8 + 4);
            frame = frame.unchecked_with_fact(if views && index > 0 {
                ResourceFact::view_memory(footprint)
            } else {
                ResourceFact::own_memory(footprint)
            });
        }
        frame.admit_memory_input(if late { &empty } else { &facts });
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let _operation = crate::kernel::search::FastOperationScope::enter(
                "constant indexed owner insertion",
            );
            let added = ResourceFact::own_memory(range(p.clone(), 4, 8));
            let grown = frame
                .clone()
                .try_compose_into_valid_context_delaying_normalization([added], &facts)
                .unwrap();
            assert_eq!(grown.facts().len(), count as usize + 1);
            assert!(
                frame
                    .clone()
                    .try_compose_into_valid_context_delaying_normalization(
                        [ResourceFact::own_memory(range(p.clone(), 1, 3))],
                        &facts
                    )
                    .is_err()
            );
        });
        assert_eq!(frame.facts().len(), count as usize);
        samples.push(work);
    }
    eprintln!("constant owner overlap, views={views}: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 48),
        "{samples:?}"
    );
}

#[test]
fn constant_owner_overlap_does_not_scan_related_owners() {
    check_constant_owner_overlap_population(false, false);
}

#[test]
fn constant_owner_overlap_does_not_scan_covering_views() {
    check_constant_owner_overlap_population(true, false);
}

#[test]
fn constant_owner_overlap_merges_class_payload_without_scanning_it() {
    check_constant_owner_overlap_population(false, true);
}

/// An array held in pieces, each written over a pointer into it, is found
/// through a pointer equal to the array's and one equal at an offset: a read
/// and an owned cell select one piece each, and a cell no
/// piece holds selects none, however many pieces and equal names there are.
#[test]
fn pieces_of_an_array_are_found_through_displaced_equal_names_without_scans() {
    let sample =
        |pieces: u32, names: u32| {
            let _session = crate::kernel::VerificationSession::enter();
            let external = |id| {
                Address::new(
                    AddressBase::ExternalArgument,
                    roots::int32_var_offset(Variable(id), 1),
                )
            };
            let array = external(8_780_000);
            let (equal, shifted) = (external(8_780_001), external(8_780_002));
            let mut facts = PureFactContext::new()
                .assume_condition_field(StoredConditionTerm::address_equal(&equal, &array), true)
                .assume_condition_field(
                    StoredConditionTerm::address_equal(&shifted, &array.offset_by_bytes(4)),
                    true,
                );
            for name in 0..u64::from(names) {
                facts = facts
                    .assume_condition_field(
                        StoredConditionTerm::address_equal(&external(8_790_000 + name), &array),
                        true,
                    )
                    .assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &external(8_800_000 + name),
                            &array.offset_by_bytes(4),
                        ),
                        true,
                    );
            }
            // Piece `k` is the cell at byte `16 * k`, written over a pointer to it;
            // the twelve bytes after it are not held.
            let mut held = ResourceContext::new_with_equalities(&facts);
            for piece in 0..pieces {
                held = held.unchecked_with_fact(ResourceFact::own_memory(
                    roots::int32_width_range(array.offset_by_bytes(16 * piece), 0, 1, 4),
                ));
            }
            held.admit_memory_input(&facts);
            let last = 16 * (pieces - 1);
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                let _operation =
                    crate::kernel::search::FastOperationScope::enter("piece through an equal name");
                for (name, at) in [(&equal, last), (&shifted, last - 4)] {
                    let cell = name.offset_by_bytes(at);
                    assert!(held.permits_memory_read(&cell, 4, &facts));
                    assert!(!held.permits_memory_read(&cell.offset_by_bytes(4), 4, &facts));
                    assert!(!held.permits_memory_read(&cell.offset_by_bytes(2), 4, &facts));
                    let own = |at| {
                        ResourceFact::own_memory(roots::int32_width_range(
                            name.offset_by_bytes(at),
                            0,
                            1,
                            4,
                        ))
                    };
                    assert!(
                        held.clone()
                            .without_fact_incrementally(&own(at), &facts)
                            .is_some()
                    );
                    assert!(
                        held.clone()
                            .without_fact_incrementally(&own(at + 4), &facts)
                            .is_none()
                    );
                }
            });
            work
        };
    for samples in [
        [4, 16, 64, 256].map(|size| sample(size, 0)),
        [4, 16, 64, 256].map(|size| sample(4, size)),
        [4, 16, 64, 256].map(|size| sample(size, size)),
    ] {
        eprintln!("pieces through displaced equal names: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] * 2 + 64),
            "{samples:?}"
        );
    }
}

/// Pieces with one constant edge, `a[4 * k + 1..m]` with `4 * k + 3 <= m`, or
/// `a[m..4 * k + 3]` with `m <= 4 * k + 1`: a constant cell selects the piece
/// whose constant edge is nearest, through the array's name, an equal one, and
/// one equal at an offset, however many pieces and equal names there are.
#[test]
fn pieces_with_one_constant_edge_are_found_without_scans() {
    let sample = |pieces: u32, names: u32, starts: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let external = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                roots::int32_var_offset(Variable(id), 1),
            )
        };
        let array = external(8_810_000);
        let (equal, shifted) = (external(8_810_001), external(8_810_002));
        let mut facts = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::address_equal(&equal, &array), true)
            .assume_condition_field(
                StoredConditionTerm::address_equal(&shifted, &array.offset_by_bytes(4)),
                true,
            );
        for name in 0..u64::from(names) {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(&external(8_820_000 + name), &array),
                true,
            );
        }
        let piece_range = |piece: u32, facts: PureFactContext| {
            let cut = roots::int32_variable(8_830_000 + u64::from(piece));
            let (first, past) = (4 * piece + 1, 4 * piece + 3);
            let literal = KernelTerm::int32_literal;
            let (low, high, start, end) = if starts {
                (literal(past), cut.clone(), literal(first), cut)
            } else {
                (cut.clone(), literal(first), cut, literal(past))
            };
            let bound = StoredConditionTerm::word32_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&low),
                    MachineOperandView::Shared(&high),
                ],
            );
            (
                roots::int32_range(array.clone(), start, end),
                facts.assume_condition_field(bound, true),
            )
        };
        let mut ranges = Vec::new();
        for piece in 0..pieces {
            let (range, more) = piece_range(piece, facts);
            facts = more;
            ranges.push(range);
        }
        let mut held = ResourceContext::new_with_equalities(&facts);
        for range in ranges {
            held = held.unchecked_with_fact(ResourceFact::own_memory(range));
        }
        held.admit_memory_input(&facts);
        let middle = 4 * (4 * (pieces / 2) + 1);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let _operation =
                crate::kernel::search::FastOperationScope::enter("piece with one constant edge");
            for (name, at) in [(&array, middle), (&equal, middle), (&shifted, middle - 4)] {
                let first = name.offset_by_bytes(at);
                assert!(held.permits_memory_read(&first, 4, &facts));
                assert!(held.permits_memory_read(&first.offset_by_bytes(4), 4, &facts));
                // Past the fact on one side, and past the piece on the other.
                assert!(!held.permits_memory_read(&name.offset_by_bytes(at - 4), 4, &facts));
                assert!(!held.permits_memory_read(&first.offset_by_bytes(8), 4, &facts));
            }
        });
        work
    };
    for starts in [true, false] {
        for samples in [
            [4, 16, 64, 256].map(|size| sample(size, 0, starts)),
            [4, 16, 64, 256].map(|size| sample(4, size, starts)),
            [4, 16, 64, 256].map(|size| sample(size, size, starts)),
        ] {
            eprintln!("pieces with one constant edge: {samples:?}");
            assert!(
                samples.iter().all(|work| *work <= samples[0] * 2 + 64),
                "{samples:?}"
            );
        }
    }
}

#[test]
fn cold_singleton_return_checks_do_not_enumerate_loaded_pointer_alias_stars() {
    use crate::kernel::test_terms as t;
    let mut samples = Vec::new();
    for count in [4u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_980_000));
        let memory = crate::kernel::intern_memory_ref(
            &SymbolicMemory::new().with_block(field.base.clone(), C_POINTER_BYTE_WIDTH),
        );
        let query = Address::loaded_value(&memory, &field);
        let held = Address::new(
            AddressBase::ExternalArgument,
            t::int32_var_offset(Variable(9_980_001), 4),
        );
        let mut facts = PureFactContext::new();
        for index in 0..count {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &query.clone(),
                    &Address::symbolic(Variable(9_981_000 + index)),
                ),
                true,
            );
        }
        let range = |pointer, end| t::int32_width_range(pointer, 0, end, 1);
        let frame = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range(
            held.clone(),
            t::int32_literal(4),
        )));
        let new_owner =
            ResourceFact::own_memory(range(query.clone(), t::int32_variable(9_980_002)));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast = crate::kernel::search::FastOperationScope::enter(
                "cold singleton returned frontier",
            );
            assert!(matches!(
                frame.constant_owned_overlap(&new_owner, &facts),
                ConstantOwnedOverlap::Clear
            ));
        });
        samples.push(work);
        let aliased = facts.assume_condition_field(
            StoredConditionTerm::address_equal(&query.clone(), &held),
            true,
        );
        assert!(matches!(
            frame.constant_owned_overlap(
                &ResourceFact::own_memory(range(query, t::int32_literal(4))),
                &aliased
            ),
            ConstantOwnedOverlap::Overlap(_)
        ));
    }
    assert!(
        samples[2] <= samples[0] * 3 + 128,
        "loaded pointer stars: {samples:?}"
    );
}

/// A symbolic end is shared by the range and footprint indexes. A zero
/// start uses the base, and only distinct objects need an object lookup.
#[test]
fn memory_index_registers_each_range_endpoint_once() {
    use crate::kernel::equality_graph::ADDRESS_CLASS_REGISTRATIONS as registrations;
    for count in [1_u64, 8, 64] {
        for shared in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let before = registrations.get();
            let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_facts(
                (0..count).map(|i| {
                    let base = Address::symbolic(Variable(982_000 + if shared { 0 } else { i }))
                        .with_offset(AddressOffset::constant(if shared { 0 } else { 4 }));
                    ResourceFact::view_memory(roots::int32_width_range(
                        base,
                        0u32,
                        roots::int32_variable(982_200 + i),
                        1,
                    ))
                }),
            );

            let index = MemoryFrames::get(&facts.equality_graph, &resources.storage).unwrap();
            let objects = if shared { 0 } else { count };
            assert_eq!(registrations.get() - before, (count * 2 + objects) as usize);
            assert_eq!(index.points.entries.len(), count as usize);
        }
    }
}

#[test]
fn wide_read_keeps_the_bounded_index_beside_other_wide_aliases() {
    let mut samples = Vec::new();
    for count in [1_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let bytes = Address::new(
            AddressBase::ExternalArgument,
            roots::int32_var_offset(Variable(970_200), 1),
        );
        let query = Address::new(
            AddressBase::ExternalArgument,
            roots::int32_var_offset(Variable(970_201), 1),
        );
        let i = roots::uint64_var(Variable(970_202));
        let bounded = bytes.offset_by_typed_elements(roots::view(&i), 1, true, true);
        let mut facts = PureFactContext::new().assume_condition_field(
            roots::conditions::uint64_less_than(i, roots::uint64_literal(1)),
            true,
        );
        let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(
            ResourceFact::view_memory(roots::wide_range(
                bytes.clone(),
                roots::uint64_literal(0),
                roots::uint64_literal(1),
                1,
            )),
        );
        for j in 0..count {
            let other = roots::uint64_var(Variable(971_000 + j));
            let alias = bytes.offset_by_typed_elements(roots::view(&other), 1, true, true);
            facts = facts
                .assume_condition_field(StoredConditionTerm::address_equal(&query, &alias), true);
            facts = facts.assume_condition_field(
                roots::conditions::uint64_less_than(
                    roots::uint64_var(Variable(972_000 + j)),
                    roots::uint64_literal(2 + j),
                ),
                true,
            );
        }
        resources.admit_memory_input(&facts);
        assert!(!resources.permits_memory_read(&query, 1, &facts));
        let with_alias = facts
            .clone()
            .assume_condition_field(StoredConditionTerm::address_equal(&query, &bounded), true);
        resources.admit_memory_input(&with_alias);
        let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.permits_memory_read(&query, 1, &with_alias)
        });
        assert!(permitted);
        assert!(!resources.permits_memory_read(&query, 2, &with_alias));
        samples.push(work);
    }
    assert!(samples[3] <= samples[0] * 3 + 128, "{samples:?}");
}

/// `x + k` with `x == p + j` is found in `p[0..4]` by the values of the two
/// indices, however many other owners, indices and names of `x` there are.
#[test]
fn a_cell_at_indices_of_known_value_is_found_by_its_place() {
    use crate::kernel::test_terms as roots;
    let index = |identity| roots::int32_variable(identity);
    for related in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u64, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let external = |identity| {
                Address::new(
                    AddressBase::ExternalArgument,
                    roots::scale_int32_root(index(identity), 4),
                )
            };
            let (p, x) = (external(989_300), external(989_301));
            let (j, k) = (index(989_302), index(989_303));
            let equal = |facts: PureFactContext, left: &Address, right: &Address| {
                facts.assume_condition_field(StoredConditionTerm::address_equal(left, right), true)
            };
            let valued = |facts: PureFactContext, index: &KernelTerm, value| {
                facts.assume_condition_field(
                    roots::conditions::int32_equal(index.clone(), roots::int32_literal(value)),
                    true,
                )
            };
            let mut facts = equal(
                PureFactContext::new(),
                &x,
                &p.offset_by_elements(roots::view(&j), 4),
            );
            facts = valued(valued(facts, &j, 1), &k, 0);
            let range = |base: &Address| roots::int32_literal_range(base.clone(), 0, 4);
            let mut held = vec![ResourceFact::own_memory(range(&p))];
            for other in 0..count {
                let (name, step) = (external(991_000 + other), index(992_000 + other));
                if related {
                    facts = equal(facts, &x, &name.offset_by_elements(roots::view(&step), 4));
                } else {
                    facts = valued(facts, &step, 1);
                    held.push(ResourceFact::own_memory(range(&name)));
                }
            }
            let resources = ResourceContext::new_with_equalities(&facts).unchecked_with_facts(held);
            let query = x.offset_by_elements(roots::view(&k), 4);
            let (permitted, work) = crate::instrumentation::measure_deterministic_work(|| {
                resources.permits_memory_read(&query, 4, &facts)
            });
            assert!(permitted);
            assert!(!resources.permits_memory_read(&query.offset_by_bytes(12), 4, &facts));
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] * 2 + 64),
            "related {related}: {samples:?}"
        );
    }
}

#[test]
fn a_view_inside_one_unit_excludes_it_without_walking_the_other_views() {
    use crate::kernel::{
        borrows::{BorrowBinding, BorrowLedger},
        test_terms as t,
    };
    let samples = [4_u32, 16, 64, 256].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let interval = |start, end| {
            t::int32_literal_range(
                Address::new(AddressBase::Heap(1), AddressOffset::constant(0)),
                start,
                end,
            )
        };
        let views = (0..count).fold(
            ResourceContext::new_with_equalities(&assumptions),
            |held, i| {
                held.unchecked_with_fact(ResourceFact::view_memory(interval(3 * i + 1, 3 * i + 2)))
            },
        );
        views.admit_memory_input(&assumptions);
        let index = 3 * (count / 2);
        let exposed = interval(index, index + 3);
        let beside = interval(index + 2, index + 4);
        assert!(
            views
                .intersecting_borrowed_view(&exposed, &assumptions)
                .is_none()
        );
        // The raw entry index contains only declared views. A live frame
        // above needs a borrow binding for the very same interval.
        let ((), entry_work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                views
                    .intersecting_memory_view(&exposed, &assumptions)
                    .map(|(_, range)| range),
                Some(&interval(index + 1, index + 2))
            );
            assert!(
                views
                    .intersecting_memory_view(&beside, &assumptions)
                    .is_none()
            );
        });
        let view = ResourceFact::view_memory(interval(index + 1, index + 2));
        let support = views.first_exact_occurrence(&view).unwrap();
        let ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        let opening = ledger
            .borrowed_contract_input(holder, support, view.clone(), None)
            .unwrap();
        let views = views.with_borrow_dependency(
            support,
            BorrowBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
                viewed: view,
                hold: None,
            },
        );
        views.admit_memory_input(&assumptions);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                views
                    .intersecting_borrowed_view(&exposed, &assumptions)
                    .is_some()
            );
            assert!(
                views
                    .intersecting_borrowed_view(&beside, &assumptions)
                    .is_none()
            );
        });
        entry_work + work
    });
    assert!(
        samples[0] > 0 && samples[3] <= 3 * samples[0] + 32,
        "{samples:?}"
    );
}
