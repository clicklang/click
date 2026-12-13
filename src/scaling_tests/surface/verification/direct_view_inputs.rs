// Scaling tests for the contract-local direct view source index.

use super::*;
use crate::kernel::test_terms::int32_literal_value;
use crate::kernel::test_terms::int32_value;

#[test]
fn direct_view_source_index_builds_once_and_queries_without_scanning() {
    let segment = |position| {
        crate::kernel::MemorySegment::new(
            ProgramExpression::Variable("p".into()),
            ProgramExpression::value(int32_literal_value(position)),
            ProgramExpression::value(int32_literal_value(position + 1)),
        )
    };
    for size in [4, 16, 64, 256] {
        let mut requirements = (0..size)
            .map(|position| ResourceSpec::viewed_memory(segment(position)))
            .collect::<Vec<_>>();
        requirements.extend(std::iter::repeat_n(
            ResourceSpec::viewed_memory(segment(size)),
            size as usize,
        ));
        let (index, build_work) = crate::instrumentation::measure_deterministic_work(|| {
            DirectViewInputs::new(&requirements)
        });
        assert_eq!(build_work, requirements.len());
        let queries = [size - 1, size, size + 1].map(segment);
        let (selected, lookup_work) = crate::instrumentation::measure_deterministic_work(|| {
            queries.each_ref().map(|query| index.lookup(query))
        });
        assert_eq!(selected, [Some(Some(size as usize - 1)), Some(None), None]);
        assert_eq!(lookup_work, 3);
    }
}
