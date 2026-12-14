// Scaling tests of `src/kernel/resource_tracker/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn truncating_integer_read_collection_is_linear_in_shared_nodes() {
    use crate::kernel::{IntegerTerm, SharedIntegerTerm, Variable};
    for depth in [2usize, 8, 32, 128] {
        let mut term: SharedIntegerTerm = IntegerTerm::var(Variable(91004)).into();
        for _ in 0..depth {
            term = IntegerTerm::TruncatingQuotient(term.clone(), term).into();
        }
        let mut reads = Vec::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::collect_integer_reads(&term, &mut reads);
        });
        assert!(reads.is_empty());
        assert!(work <= depth + 2, "depth={depth}, work={work}");
    }
}

#[test]
fn loop_kept_pointer_frame_ignores_unrelated_owners_and_ambiguous_buckets() {
    use crate::kernel::{CallKeptRanges, ResourceContext, ResourceFact};
    let mut samples = Vec::new();
    for size in [4u32, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(980115));
        let ambiguous = Address::symbolic(Variable(980116));
        let range = |base: Address, count: u32| {
            MemoryRange::new_with_element_width(
                base,
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&count.into()),
                1,
            )
        };
        let mut owners = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(range(field.clone(), 8)));
        for index in 0..size {
            owners = owners
                .unchecked_with_fact(ResourceFact::own_memory(range(
                    Address::symbolic(Variable(981000 + u64::from(index))),
                    8,
                )))
                .unchecked_with_fact(ResourceFact::own_memory(range(
                    ambiguous.clone(),
                    index + 16,
                )));
        }
        let base = SymbolicMemory::new();
        let before = intern_memory(base.clone());
        let after = intern_memory(base.with_loop_memory_havoc_preserving_frame(
            Variable(980117),
            &std::collections::BTreeSet::new(),
            Some(&[range(field.clone(), 128), range(ambiguous.clone(), 128)]),
            None,
            Some(CallKeptRanges::new(owners, vec![], None)),
        ));
        let context = PureFactContext::new();
        let query = |address: &Address| {
            crate::kernel::memory_history::complete_pointer_reads_equal_across_frame(
                &Address::loaded_value(&before, address),
                &Address::loaded_value(&after, address),
                &context,
            )
        };
        let (miss, miss_work) =
            crate::instrumentation::measure_deterministic_work(|| query(&ambiguous));
        assert!(!miss, "an ambiguous supplier bucket must not be searched");
        samples.push(miss_work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn shared_pointer_resource_read_collection_visits_each_node_once() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, MachineBinaryOp, MachineOperandView as V,
        SharedMachineIntegerTerm as S,
    };
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(crate::kernel::Variable(1081601));
        let memory = intern_memory(SymbolicMemory::new().store(address.clone(), one()));
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&memory),
            Box::new(address),
            crate::kernel::LoadKind::Int32,
        );
        let mut root =
            KernelTerm::retained_machine_operand(MachineIntegerType::Int32, V::Old(&read));
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let offset = AddressOffset::int32_scaled(
            S::from_shared(MachineIntegerType::Int32, root).unwrap(),
            4,
        );
        let mut reads = Vec::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            collect_offset_reads(&offset.clone(), &mut reads)
        });
        assert_eq!(reads.len(), 1);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(work);
    }
    assert!(costs[1] <= costs[0] * 5 + 10, "{costs:?}");
    assert!(costs[2] <= costs[1] * 5 + 10, "{costs:?}");
}

#[test]
fn shared_conditional_guard_reads_keep_state_identity_in_linear_work() {
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineOperandView, Variable, VerificationSession,
    };
    for size in [16usize, 64, 256] {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new().with_declared_scalar_block(
            block("global:g"),
            4,
            ProgramType::Int32,
        ));
        let pointer = at(block("global:g"), 0);
        // A typed four-byte guard read, as its producer builds it.
        let guard = crate::kernel::test_terms::conditions::int32_equal(
            crate::kernel::test_terms::canonical_load_at(
                &ProgramPoint::at(&memory),
                &pointer,
                LoadKind::Int32,
            ),
            crate::kernel::test_terms::int32_literal(0),
        );
        let guard = guard.kernel_operand();
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998201));
        for _ in 0..size {
            root = KernelTerm::machine_if_shared(
                MachineIntegerType::Int32,
                [guard.clone(), root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let mut reads = Vec::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::collect_operand_reads(MachineOperandView::Shared(&root), &mut reads);
        });
        assert_eq!(reads.len(), 1);
        assert_eq!(
            reads[0].resource,
            OwnedResource::Cell {
                pointer,
                bytes: crate::kernel::AccessExtent::from(4)
            }
        );
        assert_eq!(reads[0].point, ProgramPoint::at(&memory));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= size * 32 + 16, "size={size}, work={work}");
    }
}

/// Naming a cell on a path visits the points back to the store that wrote
/// it, not the path before that store.
#[test]
fn a_path_version_costs_the_points_after_the_cells_last_store() {
    let mut samples = Vec::new();
    for earlier in [10u32, 100, 1_000] {
        let mut stores = vec![("other", 0u32); earlier as usize];
        stores.push(("slot", 1));
        stores.extend([("other", 2), ("other", 3), ("other", 4)]);
        let states = path_of_stores(&start_with(&["slot", "other"]), &stores);
        let reader = states.last().unwrap();
        clear_version_memos();
        let (version, work) =
            crate::instrumentation::measure_deterministic_work(|| version_on_path(reader, "slot"));
        assert_eq!(version, states[earlier as usize].program_point().id());
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "naming grew with the path before the store: {samples:?}"
    );
}
