use super::*;
use crate::kernel::test_terms::{folded_add, folded_subtract, int32_literal, int32_var};
use crate::kernel::{KernelTermExport, MachineOperandView as V};

#[test]
fn shared_index_addresses_follow_early_and_late_aliases() {
    let _session = crate::kernel::VerificationSession::enter();
    let a = int32_var(Variable(991401));
    let b = int32_var(Variable(991402));
    let inputs = [
        a.clone(),
        folded_add(a.clone(), b),
        folded_subtract(a, int32_literal(1)),
        int32_literal(0),
        int32_literal(u32::MAX),
    ];
    for root in inputs {
        for width in [1, 4, 8] {
            for successor in [false, true] {
                for alias_first in [false, true] {
                    let mut graph = EqualityGraph::default();
                    let p = Address::symbolic(Variable(991403));
                    let q = Address::symbolic(Variable(991404)).offset_by_bytes(12);
                    if alias_first {
                        graph.add_equality(&p, &q);
                    }
                    let exports = KernelTermExport::machine_export_count();
                    let before = graph
                        .indexed_address_class(&p, V::Shared(&root), successor, width)
                        .unwrap();
                    let repeated = graph
                        .indexed_address_class(&p, V::Shared(&root), successor, width)
                        .unwrap();
                    assert_eq!(
                        graph.address_class_root(before),
                        graph.address_class_root(repeated),
                        "{root:?} {width} {successor}"
                    );
                    if !alias_first {
                        graph.add_equality(&p, &q);
                    }
                    let aliased = graph
                        .indexed_address_class(&q, V::Shared(&root), successor, width)
                        .unwrap();
                    let shared = graph
                        .indexed_address_class(&p, V::Shared(&root), successor, width)
                        .unwrap();
                    assert_eq!(
                        graph.address_class_root(aliased),
                        graph.address_class_root(shared)
                    );
                    let distinct = graph
                        .indexed_address_class(
                            &p.offset_by_bytes(1),
                            V::Shared(&root),
                            successor,
                            width,
                        )
                        .unwrap();
                    assert_ne!(
                        graph.address_class_root(distinct),
                        graph.address_class_root(shared)
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[test]
fn scaled_offset_keys_and_congruence_retain_shared_operands() {
    use crate::kernel::SharedMachineIntegerTerm;
    for ty in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let offset = |written: KernelTerm, stride| {
            let container = if ty == MachineIntegerType::Int32 {
                ty
            } else {
                MachineIntegerType::Int64
            };
            let root = written.with_machine_observation_type(container);
            let value = SharedMachineIntegerTerm::from_shared(container, root).unwrap();
            if ty == MachineIntegerType::Int32 {
                AddressOffset::int32_scaled(value, stride)
            } else {
                AddressOffset::int64_scaled(value, stride, ty == MachineIntegerType::UInt64)
            }
        };
        let expression = |variable| {
            crate::kernel::test_terms::binary_root!(
                @ ty,
                Add,
                crate::kernel::test_terms::machine_variable(ty, Variable(variable)),
                crate::kernel::test_terms::machine_variable(ty, Variable(variable)),
            )
        };
        let left = offset(expression(991420), 4);
        let right = offset(expression(991421), 4);
        let different = offset(expression(991421), 8);
        let exports = KernelTermExport::machine_export_count();
        let mut graph = EqualityGraph::default();
        assert_ne!(AffineOffset::of(&left), AffineOffset::of(&right));
        assert!(!graph.are_offsets_equal(&left.clone(), &right.clone()));
        let sibling = graph.clone();
        graph.add_offset_equality(&left.clone(), &right.clone());
        assert!(graph.are_offsets_equal(&left.clone(), &right.clone()));
        assert!(!sibling.are_offsets_equal(&left.clone(), &right.clone()));
        assert!(!graph.are_offsets_equal(&left.clone(), &different.clone()));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/equality_graph/shared_index_tests.rs");
}
