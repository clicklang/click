use super::*;

#[test]
fn loan_contracts_are_indexed_once_and_instantiated_for_the_matching_heads() {
    use crate::languages::rust::{
        LoanBacking, LoanExpiry, LoanInput, LoanResult, ReturnedLoan, names,
    };
    use std::fmt::Write;
    let mut operation = names::path_name(&["Vec", "index"]);
    names::push_type_argument(&mut operation, "T");
    for n in [8, 64, 512] {
        let mut loans = BTreeMap::new();
        let mut input = String::new();
        for i in 0..n {
            let function = format!("f{i}");
            loans.insert(
                function.clone(),
                LoanResult::Whole(ReturnedLoan {
                    operation: operation.clone(),
                    receiver: 0,
                    arguments: vec![if i % 2 == 0 {
                        LoanInput::Usize(i as u64)
                    } else {
                        LoanInput::Observed {
                            receiver: 0,
                            observer: LoanObserver::VEC_LEN,
                        }
                    }],
                    backing: LoanBacking::Shared,
                    expiry: LoanExpiry::WithResult("release".into()),
                    transparent: true,
                }),
            );
            // The parameter shares the library's private view label.
            writeln!(input, "fn {function}<T>(backing: &Vec<T>) -> &T {{}}").unwrap();
            writeln!(
                input,
                "fn other{i}<T>(v: T) -> T {{ ensures result == v; }}"
            )
            .unwrap();
        }
        input.push_str("fn Vec::index<T>(v: &Vec<T>, i: usize) -> &T { views *v; views Vec<T>(*v) as backing; projects loan<T>(result, i) from backing; }");
        input.push_str("fn Vec::len<T>(data: &Vec<T>) -> usize { views *data; ensures result == model::size(old(*data)); }");
        let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
        let len = tokens.len();
        let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
            write_returned_loans(tokens, positions, &loans).unwrap().0
        });
        assert_eq!(
            written
                .iter()
                .filter(|t| matches!(t, Token::RustLoanSource(name) if name == "backing"))
                .count(),
            2 * n
        );
        let indices = written.iter().filter_map(|token| match token {
            Token::UInt64Number(i) => Some(*i),
            _ => None,
        });
        assert!(indices.eq((0..n as u64).step_by(2)));
        let (mut projection, _) = tokenizer::tokenize("model::size(old(*backing))", None).unwrap();
        *projection.iter_mut().find(|t| **t == Token::Star).unwrap() = Token::RustLoanRead;
        assert_eq!(
            written
                .windows(projection.len())
                .filter(|w| *w == projection)
                .count(),
            n / 2
        );
        assert!(
            work >= len && work <= 4 * (len + written.len()),
            "n={n}, work={work}"
        );
    }
}

#[test]
fn writing_an_instance_does_not_revisit_the_generic_proof() {
    let mut baseline = None;
    for count in [16, 64, 256] {
        let proof = "step();".repeat(count);
        let input =
            format!("fn m::identity<T>(x: T) -> T {{ ensures result == x by {{ {proof} }} }}");
        let (tokens, positions) = tokenizer::tokenize(&input, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let (parsed, preparation) =
            crate::instrumentation::measure_deterministic_work(|| block_at(&source, 0));
        let (_, block) = parsed.unwrap().unwrap();
        assert!(
            preparation >= count && preparation <= 2 * source.len(),
            "{preparation}"
        );
        let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
            instance(&source, 0, &block, &["u32".into()], &["x".into()])
        });
        assert!(work > 0);
        let sample = (written.unwrap().len(), work);
        assert_eq!(sample, *baseline.get_or_insert(sample));
    }
}
