use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, read_word, root_condition};

#[test]
fn shared_pointer_transport_walks_offset_dags_once_beside_unrelated_state() {
    for unrelated in [0, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let (before, field, other) = tests::fixture();
        let mut context = PureFactContext::new();
        for i in 0..unrelated {
            context = context.assume_condition_field(
                root_condition::int32_equal(int32_var(Variable(1008000 + i)), int32_literal(1)),
                true,
            );
        }
        let after = before
            .memory()
            .clone()
            .store(other, crate::kernel::test_terms::int32_literal_value(3));
        for size in [16, 64, 256] {
            let index = read_word(
                ProgramPoint::at(&before),
                Box::new(field.clone()),
                LoadKind::Int32,
            )
            .with_machine_observation_type(MachineIntegerType::Int32);
            let mut offset = KernelAddressOffset::Int32Scaled {
                value: index,
                byte_width: 4,
            }
            .into_shared()
            .unwrap();
            for _ in 0..size {
                offset = KernelAddressOffset::Add([offset.clone(), offset])
                    .into_shared()
                    .unwrap();
            }
            let source = SharedAddress::new(
                SharedAddressBase::new(AddressBase::Symbolic(Variable(1009000))),
                offset,
            );
            let exports = KernelTermExport::machine_export_count();
            let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
                transport_address(
                    &source,
                    &crate::kernel::ProgramPoint::of_memory(&after),
                    Some((&context, true)),
                )
                .unwrap()
            });
            assert!(matches!(
                output.offset().node(),
                KernelAddressOffset::Add(_)
            ));
            assert!(
                work <= 50 * size + 2000,
                "size={size}, unrelated={unrelated}, work={work}"
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}
