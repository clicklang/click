use super::tests::{complete_source, element_source};
use super::*;
use crate::kernel::effective_type::{CAccessClass, CScalarClass};

#[test]
fn literal_character_views_reuse_the_exact_producer_at_constant_cost() {
    use crate::kernel::{StringLiteralId, SymbolicMemory, VerificationSession};
    let literal = |ordinal| {
        let address = SymbolicMemory::string_literal_pointer(
            &StringLiteralId::new("run", ordinal),
            b"hello\0",
        );
        Pointer::new(address, ProgramType::Int8.ptr())
    };
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let original = literal(0);
        let view = original.clone().with_type(ProgramType::UInt8.ptr());
        // An equal address cannot supply another producer's provenance.
        let different = original
            .clone()
            .with_provenance(literal(1).address().clone());
        let other_view = different.clone().with_type(ProgramType::UInt8.ptr());
        assert_eq!(view.address(), other_view.address());
        assert_ne!(view.provenance(), other_view.provenance());
        assert_eq!(other_view.provenance(), different.provenance());
        assert_eq!(
            other_view.with_type(ProgramType::Int8.ptr()).shared(),
            different.shared()
        );
        for ordinal in 1..size {
            let other = literal(ordinal).with_type(ProgramType::UInt8.ptr());
            assert_ne!(view.shared(), other.shared());
        }
        let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
            original.clone().with_type(ProgramType::UInt8.ptr())
        });
        assert_eq!(view.shared(), again.shared());
        assert_eq!(
            original.shared(),
            again.with_type(ProgramType::Int8.ptr()).shared()
        );
        costs.push(work);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn complete_pointer_import_retains_persistent_evidence_without_traversal() {
    for size in [16, 64, 256] {
        let mut source = complete_source();
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let mut evidence = ObjectTypeEvidence::parameter(class.clone(), 0, 1000010, true);
        for index in 1..size {
            evidence = evidence.merge(&ObjectTypeEvidence::parameter(
                class.clone(),
                index,
                1000010,
                true,
            ));
        }
        source.qualifiers_mut().object_type_evidence = Some(evidence);
        let ((shared, output), work) = crate::instrumentation::measure_deterministic_work(|| {
            let shared = source.shared().clone();
            let output = shared.export().unwrap();
            (shared, output)
        });
        assert!(work <= 100, "size={size}, work={work}");
        let before = source
            .qualifiers()
            .unwrap()
            .object_type_evidence
            .as_ref()
            .unwrap();
        let after = output
            .qualifiers()
            .unwrap()
            .object_type_evidence
            .as_ref()
            .unwrap();
        assert!(before.premises.ptr_eq(&after.premises));
        let named = source.shared().clone();
        let (matches, work) = crate::instrumentation::measure_deterministic_work(|| {
            named.same_source_payload(&shared)
        });
        assert!(matches);
        assert_eq!(work, 1, "source matching must not walk {size} premises");
        assert_eq!(
            shared
                .node()
                .qualifiers
                .as_ref()
                .unwrap()
                .object_type_evidence
                .as_ref()
                .unwrap()
                .premises
                .len(),
            size
        );
    }
}

#[test]
fn complete_pointer_construction_retains_shared_bounds_width_dags() {
    for size in [16, 64, 256] {
        let source = complete_source().into_shared();
        let mut value = source.node().clone();
        let mut width =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1000011));
        for _ in 0..size {
            width = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [width.clone(), width],
            );
        }
        let start = value.array.bounds().unwrap().start.clone();
        let bounds = KernelSubobjectBounds::new(start, width.clone());
        value.array = value.array.with_bounds(Some(bounds));
        let exports = KernelTermExport::machine_export_count();
        let (shared, work) =
            crate::instrumentation::measure_deterministic_work(|| SharedPointer::new(value));
        assert_eq!(work, 1);
        assert_eq!(shared.node().array.bounds().unwrap().width(), &width);
        let equivalent = SharedPointer::new(shared.node().clone());
        let mut different = shared.node().clone();
        different.array = different.array.with_owner(None);
        let different = SharedPointer::new(different);
        let (matches, work) = crate::instrumentation::measure_deterministic_work(|| {
            (
                shared.same_source_payload(&equivalent),
                shared.same_source_payload(&different),
            )
        });
        assert_eq!(matches, (true, false));
        assert_eq!(
            work, 2,
            "source matching must not walk the {size}-node width DAG"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn pointer_storage_keys_hash_the_shared_bounds_width_once() {
    use std::hash::Hash;

    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = complete_source().into_shared();
        let mut value = source.node().clone();
        let mut width =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(1000012));
        for _ in 0..depth {
            width = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [width.clone(), width],
            );
        }
        let start = value.array.bounds().unwrap().start.clone();
        let bounds = KernelSubobjectBounds::new(start, width);
        value.array = value.array.with_bounds(Some(bounds));
        let root = KernelTerm::shared_pointer_value(SharedPointer::new(value));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::execution_value::storage_keys::pointer_for_root(&root)
                .hash(&mut std::collections::hash_map::DefaultHasher::new());
        });
        assert!(work <= 4 * depth + 64, "depth={depth}, work={work}");
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

/// A wide pointer's components are read from the value itself: `len` and
/// `as_ptr` stay flat as unrelated wide pointers and as the count's own
/// term DAG grow (`design/rust-slice-values.md`, "Design check").
#[test]
fn wide_pointer_component_reads_stay_flat() {
    let _session = crate::kernel::VerificationSession::enter();
    let costs = [8u64, 32, 128].map(|size| {
        let unrelated = (0..size)
            .map(|index| {
                element_source().with_element_count(crate::kernel::test_terms::uint64_var(
                    Variable(1000200 + index),
                ))
            })
            .collect::<Vec<_>>();
        let mut count =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(1000199));
        for _ in 0..size {
            count = KernelTerm::machine_binary_shared(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                [count.clone(), count],
            );
        }
        let thin = element_source().into_shared();
        let exports = KernelTermExport::machine_export_count();
        let (wide, work) = crate::instrumentation::measure_deterministic_work(|| {
            let wide = thin.with_element_count(count.clone());
            assert_eq!(wide.len(), Some(&count));
            assert!(wide.as_ptr().same_source_payload(&thin));
            wide
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(unrelated.len() as u64, size);
        assert!(wide.len().is_some());
        work
    });
    assert_eq!(costs[0], costs[1], "{costs:?}");
    assert_eq!(costs[1], costs[2], "{costs:?}");
}

/// Attaching evidence reads only the source allocation's own table: the
/// work stays constant as unrelated evidence-qualified pointers grow, and a
/// repeated attachment is one table hit.
#[test]
fn evidence_attachment_work_is_independent_of_unrelated_pointers() {
    let class = CAccessClass::Scalar(CScalarClass::Int);
    let source_at = |base: u64| {
        let address = Address::symbolic(Variable(base));
        Pointer::from_parts(
            address.clone(),
            address.clone(),
            ArrayObject::opaque(Some(address)),
            ProgramType::Int32.ptr(),
        )
    };
    let mut costs = Vec::new();
    for size in [16u64, 64, 256] {
        let unrelated: Vec<_> = (0..size)
            .map(|index| {
                source_at(2_000_000 + index)
                    .with_object_type_evidence(Some(ObjectTypeEvidence::from(class.clone())))
            })
            .collect();
        let source = source_at(3_000_000 + size);
        let first = source
            .clone()
            .with_object_type_evidence(Some(ObjectTypeEvidence::from(class.clone())));
        let (second, work) = crate::instrumentation::measure_deterministic_work(|| {
            source
                .clone()
                .with_object_type_evidence(Some(ObjectTypeEvidence::from(class.clone())))
        });
        assert!(first.shared() == second.shared(), "size={size}");
        costs.push(work);
        drop(unrelated);
    }
    assert!(
        costs.windows(2).all(|pair| pair[0] == pair[1]),
        "costs={costs:?}"
    );
}
