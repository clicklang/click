// Scaling tests of `src/surface/expansion/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn batch_source_positions_walk_a_long_line_once() {
    let mut measurements = Vec::new();
    for size in [16, 64, 256] {
        let source = "α ".repeat(size);
        let (positions, work) = crate::instrumentation::measure_deterministic_work(|| {
            positions_at_offsets(&source, (0..size).map(|index| index * 3))
        });
        assert_eq!(
            positions.last(),
            Some(&SourcePosition::new(1, size * 2 - 1))
        );
        assert!(work <= size * 3);
        measurements.push(work);
    }
    for pair in measurements.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{measurements:?}");
    }
}

#[test]
fn trace_source_index_scales_with_sites_and_unrelated_source() {
    let mut total = Vec::new();
    let mut query_work = Vec::new();
    for size in [16, 64, 256] {
        let source = format!(
            "{}\ntheorem t() {{ ensures true by {{ {} }} }}",
            "// αβ unrelated\n".repeat(size * 4),
            "have true by { close(); } ".repeat(size)
        );
        let positions: Vec<_> = source
            .match_indices("have")
            .map(|(offset, _)| position_at_offset(&source, offset))
            .collect();
        let ((index, locations), build_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let index = ProofSourceIndex::new(&source).unwrap();
                let locations: Vec<_> = positions
                    .iter()
                    .map(|p| index.nested_position(p, &[0]).unwrap())
                    .collect();
                (index, locations)
            });
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (have, nested) in positions.iter().zip(&locations) {
                assert!(index.have_body_contains(have, nested).unwrap());
                assert!(index.line_has_multiple_starts(nested).unwrap());
                assert_eq!(index.nested_position(have, &[0]).unwrap(), *nested);
                assert!(index.nested_position(have, &[usize::MAX]).is_err());
                assert_eq!(index.arm_containing(have, nested).unwrap(), None);
            }
        });
        total.push(build_work + work);
        query_work.push(work);
        assert!(
            work <= size * 8,
            "queries must inspect only their paths: {work}"
        );
    }
    for pair in total.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{total:?}");
    }
    for pair in query_work.windows(2) {
        assert!(pair[1] <= pair[0] * 4, "{query_work:?}");
    }
    // A larger immutable container must not increase work per selected site.
    let query = |unrelated| {
        let source = format!(
            "{}theorem t() {{ ensures true by {{ have true by {{ close(); }} }} }}",
            "// unrelated αβ\n".repeat(unrelated)
        );
        let index = ProofSourceIndex::new(&source).unwrap();
        let have = position_at_offset(&source, source.find("have").unwrap());
        crate::instrumentation::measure_deterministic_work(|| {
            let nested = index.nested_position(&have, &[0]).unwrap();
            assert!(index.have_body_contains(&have, &nested).unwrap());
            index.line_has_multiple_starts(&nested).unwrap()
        })
        .1
    };
    assert_eq!(query(16), query(4096));
}

#[test]
fn trace_source_index_skips_nested_subtrees_during_construction() {
    let mut work = Vec::new();
    // Click supports proofs nested 32 deep, the outer `by` included.
    for depth in [7, 14, 28] {
        let source = format!(
            "theorem t() {{ ensures true by {{ {}close();{} }} }}",
            "have true by { ".repeat(depth),
            " }".repeat(depth)
        );
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            ProofSourceIndex::new(&source).unwrap()
        });
        work.push(measured);
    }
    for pair in work.windows(2) {
        assert!(
            pair[1] <= pair[0] * 3,
            "nested blocks must be indexed once each: {work:?}"
        );
    }
}

#[test]
fn trace_source_index_indexes_many_case_arms() {
    for size in [16, 64, 256] {
        let source = format!(
            "theorem t() {{ ensures true by {{ cases {{ {} }} }} }}",
            "true => { close(); } ".repeat(size)
        );
        let index = ProofSourceIndex::new(&source).unwrap();
        let cases = position_at_offset(&source, source.find("cases").unwrap());
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for arm in 0..size {
                let child = index.nested_position(&cases, &[arm, 0]).unwrap();
                assert_eq!(index.arm_containing(&cases, &child).unwrap(), Some(arm));
            }
        });
        assert!(
            work <= size * 12,
            "case targets must use indexed arm intervals: {work}"
        );
    }
}

#[test]
fn locating_every_declaration_scales_with_source() {
    let mut measurements = Vec::new();
    for size in [8, 32, 128, 512] {
        let mut source = String::new();
        for index in 0..size {
            source.push_str(&format!("verifying \"unit{index}.c\" as unit{index};\nint32 unit{index}::helper() {{ ensures result == 1; }}\n"));
        }
        let file = parser::parse_file_items(&source).unwrap();
        let tokens = proof_source_tokens(&source, &file.source_spans().implicit_proofs).unwrap();
        let (located, work) = crate::instrumentation::measure_deterministic_work(|| {
            let declarations = DeclarationSources::new(&tokens);
            file.function_blocks()
                .iter()
                .map(|block| declarations.function(block).unwrap())
                .collect::<Vec<_>>()
        });
        assert_eq!(located.len(), size);
        assert!(
            located
                .windows(2)
                .all(|pair| pair[0].body_close < pair[1].body_open)
        );
        assert!(located.iter().all(|body| body.clauses.len() == 1));
        measurements.push(work);
    }
    for pair in measurements.windows(2) {
        assert!(
            pair[1] <= 5 * pair[0],
            "locating declarations must walk source once: {measurements:?}"
        );
    }
}

#[test]
fn library_name_spelling_queries_do_not_walk_unrelated_source() {
    let mut work = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut source = String::from("/* ; # */ import click::list::{append_cons};\n");
        for i in 0..size {
            source.push_str(&format!("theorem unrelated{i}() {{}}\n"));
        }
        let symbols = names::SymbolTable::for_source(&source).unwrap();
        let (spelling, units) = crate::instrumentation::measure_deterministic_work(|| {
            symbols.spelling("click::list::append_cons")
        });
        assert_eq!(spelling, "append_cons");
        work.push(units);
    }
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn typed_equality_certificate_steps_ignore_unrelated_parameters() {
    let fixture = crate::inputs::parse_mdtest(
        std::path::Path::new("mdtests/unsigned_integer_equality_chain_keeps_its_reading.md"),
        include_str!("../../../../mdtests/unsigned_integer_equality_chain_keeps_its_reading.md"),
    )
    .unwrap();
    let proof = fixture.click_source.unwrap();
    // Keep the available theorems fixed. Earlier copies of this exact
    // claim would otherwise become additional candidates for deduce.
    let work = [4, 16, 64, 256].map(|count| {
        let unused = (0..count)
            .map(|index| format!("unused{index}: uint64"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = proof.replace(
            "specification: Integer)",
            &format!("specification: Integer, {unused})"),
        );
        assert_ne!(source, proof);
        let (result, samples) =
            crate::instrumentation::collect_tactic_work(|| verify_c_sources(&source, &[]));
        result.unwrap();
        let label = crate::surface::claim_labels::claim(
            &source,
            &[],
            &format!(
                "unused{}: uint64) {{\n    requires to_integer(adler) == to_integer(seed);\n    \
                 requires to_integer(adler) == to_integer(value);\n    \
                 requires specification == to_integer(seed);\n    ‸ensures",
                count - 1
            ),
        );
        samples
            .iter()
            .find(|sample| sample.tactic.claim == label && sample.tactic.tactic_name == "deduce")
            .expect("the typed equality certificate ran")
            .work
    });
    eprintln!("typed equality certificate work: {work:?}");
    assert!(work.iter().all(|units| *units <= work[0] + 32), "{work:?}");
}

#[test]
fn sequential_return_certificates_render_at_constant_depth() {
    use crate::surface::proof_certificate::ExecutionArm;
    for size in [4usize, 16, 64, 256] {
        let arm = || ProofCertificate::from_validated_steps(vec![ProofStep::Step]);
        let mut proof = arm();
        for _ in 0..size {
            proof = ProofCertificate::from_validated_steps(vec![ProofStep::If {
                condition: SyntaxProposition::Comparison {
                    left: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::api::int32(1),
                    )),
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::api::int32(1),
                    )),
                },
                ensuring: None,
                then_proof: Box::new(arm().into_execution_arm(ExecutionArm::Bounded)),
                else_proof: Box::new(proof.into_execution_arm(ExecutionArm::Continuation)),
            }]);
        }
        let tactics = proof.to_proof_tactics();
        assert_eq!(tactics.len(), size + 1);
        assert!(tactics[..size].iter().all(|step| matches!(step, ProofTactic::Branch(branch)
            if branch.else_tactics.is_empty() && matches!(branch.then_tactics.as_slice(), [ProofTactic::Step]))));
        assert!(matches!(tactics.last(), Some(ProofTactic::Step)));
    }
}
