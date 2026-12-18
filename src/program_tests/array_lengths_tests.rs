use super::*;
use crate::surface::ProgramVerificationSession;

const ARTIFACT: &[u8] = include_bytes!(
    "../../design/charon-trial/array-lengths/.click/captures/bounds/bounds.rs.ullbc"
);
const SOURCE: &[u8] = include_bytes!("../../design/charon-trial/array-lengths/bounds.rs");

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn charon_scalar_array_length_metadata_has_bounded_shape_and_proof_work() {
    use crate::kernel::ProgramStatement;
    fn nodes(statement: &ProgramStatement) -> usize {
        match statement {
            ProgramStatement::Seq(sequence) => {
                sequence.len() - 1
                    + sequence
                        .iter()
                        .map(|statement| nodes(statement))
                        .sum::<usize>()
            }
            ProgramStatement::DeclareAggregate { .. } => {
                panic!("length must not materialize elements")
            }
            _ => 1,
        }
    }
    let export = decode(ARTIFACT, "bounds.rs", SOURCE).unwrap();
    let (functions, _) = lower(&export).unwrap();
    let prepared = prepared_for_test(export).unwrap();
    let mut samples = Vec::new();
    for (name, ty, length) in [
        ("empty_len", "u32", 0),
        ("signed_len", "i32", 1024),
        ("million_len", "u32", 1_000_000),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let function = functions
            .iter()
            .find(|f| f.name() == name)
            .unwrap()
            .to_kernel_function();
        let claim = format!(
            "verifying \"bounds.rs\"; fn {name}(values: &[{ty}; {length}]) -> usize {{ ensures result == {length}u64; }}"
        );
        let (verified, work) = crate::instrumentation::measure_deterministic_work(|| {
            ProgramVerificationSession::new_program_prepared(&claim, &prepared)
        });
        verified.unwrap();
        samples.push((nodes(function.body()), work));
    }
    assert!(
        samples
            .iter()
            .all(|(shape, work)| *shape == samples[0].0 && *work <= samples[0].1 + 64),
        "{samples:?}"
    );
}
