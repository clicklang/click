use super::*;
use crate::surface::ProgramVerificationSession;

#[test]
fn a_fixed_array_reference_keeps_its_bound_through_the_sidecar_and_import() {
    let export = super::super::charon::decode(
        include_bytes!("../../../../examples/rust-arrays/.click/captures/arrays/arrays.rs.ullbc"),
        "arrays.rs",
        include_bytes!("../../../../examples/rust-arrays/arrays.rs"),
    )
    .unwrap();
    let (functions, _) = lower(&export).unwrap();
    for (name, element, length) in [
        ("read", InterfaceType::UInt8, 4),
        ("length", InterfaceType::UInt32, 3),
        ("empty", InterfaceType::UInt8, 0),
    ] {
        let function = functions.iter().find(|f| f.name() == name).unwrap();
        let ty = function.parameters()[0].interface_type();
        assert_eq!(ty, element.array(length).ptr());
        assert_eq!(
            ty.to_kernel_type(),
            element.to_kernel_type().array(length).ptr()
        );
        assert!(ty.is_thin_pointer());
    }
    let prepared = super::super::import::prepared_for_test(export).unwrap();
    // The body has no array reads whose bounds could mask a signature mismatch.
    let contract = |bound: &str| {
        format!(
            r#"verifying "arrays.rs"; fn length(words: &[u32; {bound}]) -> usize {{ ensures result == 3u64; }}"#
        )
    };
    ProgramVerificationSession::new_program_prepared(&contract("1 + 2 * 1"), &prepared).unwrap();
    for bound in ["4", "0 - 1", "3 / 0"] {
        assert!(
            ProgramVerificationSession::new_program_prepared(&contract(bound), &prepared).is_err(),
            "{bound}"
        );
    }
}

#[test]
fn charon_array_reference_assignments_preserve_bounded_storage_and_proof_work() {
    fn shape(s: &ProgramStatement) -> (usize, usize) {
        match s {
            ProgramStatement::Seq(statements) => {
                let mut total = (statements.len() - 1, 0);
                for statement in statements.iter() {
                    let part = shape(statement);
                    total = (total.0 + part.0, total.1 + part.1);
                }
                total
            }
            ProgramStatement::DeclareAggregate { layout, .. } => {
                assert!(
                    layout.fields().is_empty(),
                    "array storage must stay compact"
                );
                (1, 0)
            }
            ProgramStatement::InitializeScalarArray { fresh: false, .. } => (1, 1),
            _ => (1, 0),
        }
    }
    let export = super::super::charon::decode(
        include_bytes!(
            "../../../../design/charon-trial/array-values/.click/captures/bounds/bounds.rs.ullbc"
        ),
        "bounds.rs",
        include_bytes!("../../../../design/charon-trial/array-values/bounds.rs"),
    )
    .unwrap();
    let (functions, _) = lower(&export).unwrap();
    let prepared = super::super::import::prepared_for_test(export).unwrap();
    for family in ["fill", "copy"] {
        let mut samples = Vec::new();
        for tag in ["small", "medium", "million"] {
            let _session = crate::kernel::VerificationSession::enter();
            let name = format!("{family}_{tag}");
            let function = functions
                .iter()
                .find(|f| f.name() == name)
                .unwrap()
                .to_kernel_function();
            let shape = shape(function.body());
            assert!(
                shape.1 >= 1,
                "must execute a checked reference region write"
            );
            let sidecar = format!(
                "verifying \"bounds.rs\"; fn {name}() -> u32 {{ ensures result == 7u32; }}"
            );
            let (verified, work) = crate::instrumentation::measure_deterministic_work(|| {
                ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            });
            verified.unwrap();
            samples.push((shape, work));
        }
        assert!(
            samples
                .iter()
                .all(|(shape, work)| *shape == samples[0].0 && *work <= samples[0].1 + 64),
            "{family}: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.1s in the parallel gate"]
fn charon_external_array_operations_keep_lowering_and_proof_work_bounded() {
    let export = super::super::charon::decode(
        include_bytes!(
            "../../../../design/charon-trial/array-values/.click/captures/external/external.rs.ullbc"
        ),
        "external.rs",
        include_bytes!("../../../../design/charon-trial/array-values/external.rs"),
    )
    .unwrap();
    let (functions, _) = lower(&export).unwrap();
    let prepared = super::super::import::prepared_for_test(export).unwrap();
    fn statements(statement: &ProgramStatement) -> usize {
        match statement {
            ProgramStatement::Seq(sequence) => {
                sequence.len() - 1
                    + sequence
                        .iter()
                        .map(|statement| statements(statement))
                        .sum::<usize>()
            }
            _ => 1,
        }
    }
    for family in ["copy", "fill"] {
        let mut samples = Vec::new();
        for (tag, count) in [("small", 8), ("medium", 1024), ("million", 1_000_000)] {
            let _session = crate::kernel::VerificationSession::enter();
            let name = format!("{family}_{tag}");
            let function = functions
                .iter()
                .find(|f| f.name() == name)
                .unwrap()
                .to_kernel_function();
            let (parameters, contract) = if family == "copy" {
                (
                    format!("target: &mut [u32; {count}], source: &[u32; {count}]"),
                    format!(
                        "views source[0..{count}]; ensures target[0] == old(source[0]); ensures target[{}] == old(source[{}]);",
                        count - 1,
                        count - 1
                    ),
                )
            } else {
                (
                    format!("target: &mut [u32; {count}], value: u32"),
                    format!(
                        "ensures target[0] == value; ensures target[{}] == value;",
                        count - 1
                    ),
                )
            };
            let sidecar = format!(
                "verifying \"external.rs\"; fn {name}({parameters}) {{ owns target[0..{count}]; {contract} }}"
            );
            let (verified, work) = crate::instrumentation::measure_deterministic_work(|| {
                ProgramVerificationSession::new_program_prepared(&sidecar, &prepared)
            });
            verified.unwrap();
            samples.push((statements(function.body()), work));
        }
        assert!(
            samples
                .iter()
                .all(|(shape, work)| *shape == samples[0].0 && *work <= samples[0].1 + 128),
            "{family}: {samples:?}"
        );
    }
}
