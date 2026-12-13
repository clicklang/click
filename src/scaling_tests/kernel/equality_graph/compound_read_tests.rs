use super::*;
use crate::kernel::KernelTermImport;

// The old-word forms of the parent module's helpers, which these scaling
// tests still use.
fn sum(format: M, left: OldMachineTerm, right: OldMachineTerm) -> OldMachineTerm {
    OldMachineTerm::machine_binary(format, Op::Add, left, right)
}
fn number(format: M, n: u128) -> OldMachineTerm {
    match format {
        M::Int32 => OldMachineTerm::constant(n as u32),
        M::UInt64 => OldMachineTerm::uint64_constant(n as u64),
        _ => unreachable!(),
    }
}

#[test]
fn compound_read_query_ignores_cached_expression_size() {
    for retained in [false, true] {
        let mut samples = Vec::new();
        for size in [16, 64, 256, 1024] {
            let _session = crate::kernel::VerificationSession::enter();
            let slot = Address::new("cached-expression".into(), AddressOffset::constant(0));
            let variable = OldMachineTerm::var(Variable(989201));
            let value = if retained {
                let one = crate::kernel::KernelTerm::int32_literal(1);
                let mut root = KernelTermImport::default().machine(M::Int32, &variable);
                for _ in 0..size {
                    root = crate::kernel::KernelTerm::machine_binary_shared(
                        M::Int32,
                        Op::Add,
                        [root, one.clone()],
                    );
                }
                crate::kernel::ExecutionValue::Shared(root)
            } else {
                let mut cached = variable;
                for _ in 0..size {
                    cached = sum(M::Int32, cached, number(M::Int32, 1));
                }
                crate::kernel::int32(cached).into()
            };
            let memory = intern_memory(SymbolicMemory::new().store_retained(slot.clone(), value));
            let read = OldMachineTerm::read_named(
                ProgramPoint::at(&memory),
                Box::new(slot),
                LoadKind::Int32,
            );
            let query = sum(M::Int32, read, number(M::Int32, 1));
            let zero = number(M::Int32, 0);
            let graph = EqualityGraph::default();
            crate::kernel::memory_history::reset_atomic_canonicalization_term_visits();
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.are_int32_equal(&query, &zero)
            });
            assert!(!answer);
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert!(
                crate::kernel::memory_history::atomic_canonicalization_term_visits() < 16,
                "read identity traversed the cached expression of size {size}"
            );
            samples.push(work);
        }
        // The first query can also initialize shared operator metadata. Growing
        // the cached expression must never increase the cold-query work.
        assert!(
            samples.iter().all(|work| *work <= samples[0]),
            "cold query must not substitute cached expressions: {samples:?}"
        );
    }
}
