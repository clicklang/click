use super::*;
use crate::kernel::{KernelTermExport, MachineOperandView, VerificationSession};
#[test]
fn shared_pointer_equality_visits_offset_pairs_and_load_pairs_once() {
    let _session = VerificationSession::enter();
    for unrelated in [0, 128, 512] {
        let _unrelated = (0..unrelated)
            .map(|i| Address::symbolic(Variable(1013000 + i)).shared().clone())
            .collect::<Vec<_>>();
        for size in [16, 64, 256] {
            let cell = SymbolicMemory::global_pointer("shared-check-scaling");
            let before = SymbolicMemory::new().with_block("shared-check-scaling", 16);
            let after = before.clone().store(
                cell.clone(),
                crate::kernel::test_terms::int32_literal_value(1),
            );
            let make = |memory| {
                let native = Address::new(
                    AddressBase::Concrete("shared-check-array".into()),
                    AddressOffset::int32_scaled(
                        SharedMachineIntegerTerm::from_shared(
                            MachineIntegerType::Int32,
                            crate::kernel::WrittenMachineRead::named(
                                ProgramPoint::at(&(crate::kernel::intern_memory(memory))),
                                Box::new(cell.clone()),
                                LoadKind::Int32,
                            )
                            .producer(MachineIntegerType::Int32),
                        )
                        .unwrap(),
                        4,
                    ),
                );
                let initial = native.shared().clone();
                let mut offset = initial.offset().clone();
                for _ in 0..size {
                    offset = O::Add([offset.clone(), offset]).into_shared().unwrap();
                }
                SharedAddress::new(initial.block(), offset)
            };
            let a = make(before);
            let b = make(after);
            let calls = std::cell::Cell::new(0);
            let loads = |_: MachineOperandView<'_>, _: MachineOperandView<'_>| {
                calls.set(calls.get() + 1);
                true
            };
            let exports = KernelTermExport::machine_export_count();
            let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
                shared_addresses_equal_with_load_atoms(&a, &b, &loads)
            });
            assert!(equal);
            assert_eq!(calls.get(), 1);
            assert!(
                work <= 8 * size + 100,
                "size={size}, unrelated={unrelated}, work={work}"
            );
            assert!(!shared_addresses_equal_with_load_atoms(&a, &b, &|_, _| {
                false
            }));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}
