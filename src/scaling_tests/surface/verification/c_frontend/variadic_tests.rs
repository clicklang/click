use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::{ProgramExpression, VerificationSession, test_terms::int32_literal_value};

/// Measure the actual C promotions and list construction separately. Each
/// pack goes into one cons cell, in call order, even for repeated types.
#[test]
fn lowering_a_variadic_list_costs_its_arguments() {
    fn arguments(stmt: &syntax::CStatement) -> Option<&syntax::CExpression> {
        match stmt {
            syntax::CStatement::Seq(left, right) => arguments(left).or_else(|| arguments(right)),
            syntax::CStatement::Call { arguments, .. } => arguments.last(),
            _ => None,
        }
    }

    let _session = VerificationSession::enter();
    variadic_types().unwrap();
    let samples = [16usize, 64, 256].map(|n| {
        let args = (0..n).map(|i| i.to_string()).collect::<Vec<_>>().join(", ");
        let source = format!("void log_args(int n, ...); void f(void) {{ log_args({n}, {args}); }}");
        let (unit, promotions) = measure_deterministic_work(|| parse(&source).unwrap());
        let args = arguments(unit.functions[0].body()).unwrap();
        let (list, build) = measure_deterministic_work(|| args.to_kernel_expression());
        let mut cursor = &list;
        for i in 0..n {
            let ProgramExpression::EnumConstruct { variant, fields, .. } = cursor else {
                panic!("missing cons at {i}")
            };
            assert_eq!(variant, "Cons");
            let ProgramExpression::EnumConstruct { variant, fields: pair, .. } = &fields[0] else {
                panic!("missing argument {i}")
            };
            assert_eq!(variant, "Arg");
            assert!(matches!(&pair[0], ProgramExpression::EnumConstruct { variant, .. } if variant == "Int"));
            let ProgramExpression::Pack { value, .. } = &pair[1] else {
                panic!("missing package {i}")
            };
            assert_eq!(**value, ProgramExpression::value(int32_literal_value(i as u32)));
            cursor = &fields[1];
        }
        assert!(matches!(cursor, ProgramExpression::EnumConstruct { variant, .. } if variant == "Nil"));
        assert!(promotions >= n && build >= n, "{n} {promotions} {build}");
        (promotions, build)
    });
    for pair in samples.windows(2) {
        assert!(
            pair[1].0 <= 5 * pair[0].0 && pair[1].1 <= 5 * pair[0].1,
            "{samples:?}"
        );
    }
}
