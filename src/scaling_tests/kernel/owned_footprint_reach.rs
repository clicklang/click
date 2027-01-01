// Scaling tests of `src/kernel/owned_footprint_reach.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use crate::kernel::primitives::{
    AlgebraicType, AlgebraicValueType, InstanceId, MemorySegment, ProgramExpression,
    ResourceChildSpec, ResourceMatchArm, ResourceMatchBody, ResourceSpec, SpecExpression, Variable,
};
use crate::kernel::{CompositeResourceDefinition, program_expression as c};

fn name(index: usize) -> String {
    format!("family_{index:05}")
}

/// `width` arms of a list of family `index`: each owns the cell at `p` and
/// names the rest of the list, read from that cell, and a member of the family
/// before it. The first family's cell is owned only when `owned`.
fn family(index: usize, width: usize, owned: bool) -> CompositeResourceDefinition {
    let pointer = || c::variable("p");
    let child = |resource: usize, argument: ProgramExpression| ResourceChildSpec {
        name: format!("child_{resource}"),
        resource: name(resource),
        binding: InstanceId::from_variable(Variable(700_000)),
        arguments: vec![SpecExpression::ProgramExpression(argument)],
        field_bindings: vec![],
    };
    let arm = |arm: usize| ResourceMatchArm {
        variant: format!("Arm{arm}"),
        bindings: vec![],
        binding_types: vec![],
        binding_variables: vec![],
        contains: if owned || index > 0 {
            vec![ResourceSpec::owned_memory(MemorySegment::new(
                pointer(),
                c::int32_literal(0),
                c::int32_literal(1),
            ))]
        } else {
            vec![]
        },
        facts: vec![],
        children: vec![
            child(index, c::load(pointer())),
            child(index.saturating_sub(1), pointer()),
        ],
    };
    let mut definition =
        CompositeResourceDefinition::new(name(index), vec![], None, false, vec![], vec![]);
    definition.matched = Some(ResourceMatchBody {
        field_index: 0,
        algebraic_type: AlgebraicType::test_definition(
            AlgebraicValueType::application("Shape".into(), vec![]),
            Vec::new().into(),
        ),
        arms: (0..width).map(arm).collect(),
    });
    definition
}

fn marked(families: usize, width: usize, owned: bool) -> usize {
    let mut definitions = (0..families)
        .map(|index| family(index, width, owned))
        .collect::<Vec<_>>();
    let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::kernel::thread_confinement::propagate_body_reach(&mut definitions)
    });
    for index in 0..families {
        assert_eq!(
            CompositeResourceDefinition::footprint_moment(&definitions, &name(index)),
            Some(owned),
            "{index}"
        );
    }
    work
}

#[test]
fn population_reach_propagates_through_recursive_bodies() {
    use crate::kernel::primitives::PopulationReach;
    let samples = [8, 32, 128, 512].map(|size| {
        let mut definitions = vec![
            CompositeResourceDefinition::new(name(0), vec![], None, false, vec![], vec![])
                .with_authorized(true),
        ];
        definitions.extend((1..size).map(|i| family(i, 1, true)));
        // The middle family also introduces a private body. The stronger
        // requirement reaches every ancestor, including the self edges.
        definitions[size / 2].authorized = true;
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::propagate_body_reach(&mut definitions);
        });
        for (i, definition) in definitions.iter().enumerate() {
            let expected = if i < size / 2 {
                PopulationReach::Members
            } else {
                PopulationReach::Managed
            };
            assert_eq!(definition.population_reach, expected);
        }
        work
    });
    assert!(samples[0] > 0, "{samples:?}");
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 4 * pair[0] + 64),
        "{samples:?}"
    );
}

/// A list of its own family is judged from its body once and never unrolled,
/// and a family that reads a cell it does not own unmarks what contains it
/// once per reference.
#[test]
fn judging_recursive_families_is_linear_in_their_clauses() {
    for owned in [true, false] {
        for samples in [
            [8usize, 32, 128, 512].map(|families| marked(families, 2, owned)),
            [8usize, 32, 128, 512].map(|width| marked(2, width, owned)),
        ] {
            assert!(samples[0] > 0, "{samples:?}");
            // Each clause costs the same; the ends of the chain cost less.
            assert!(
                samples.windows(2).all(|pair| pair[1] <= 4 * pair[0] + 32),
                "{samples:?}"
            );
        }
    }
}
