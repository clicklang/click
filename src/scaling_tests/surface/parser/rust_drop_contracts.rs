use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn project_only_the_nontrivial_guards_of_a_shared_destructor() {
    for n in [16, 64, 256] {
        let source = format!(
            "impl Destruct for State {{ fn drop_glue(self) {{
                {} requires self != State::Pending;
                requires self == State::Ready(); ensures true;
            }} }}",
            "requires true; ".repeat(n),
        );
        let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
        let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
        let (owner, method) = destructor(&source, 0, false).unwrap();
        let at = &source[0].1;
        let project = |index: usize| {
            let value = [(Token::Ident(format!("value{index}")), at.clone())];
            let mut out = Vec::new();
            method.project(&owner, &value, at, &mut out).unwrap();
            assert_eq!(out.iter().filter(|token| token.0 == value[0].0).count(), 2);
            assert_eq!(out.iter().filter(|t| is_ident(Some(t), "and")).count(), 1);
            out.len()
        };
        let (size, cold) = measure_deterministic_work(|| project(0));
        assert!((3 * n..=3 * n + 64).contains(&cold), "n={n}, cold={cold}");
        let (_, warm) = measure_deterministic_work(|| {
            for i in 1..=n {
                assert_eq!(project(i), size);
            }
        });
        assert_eq!(warm, n * size);
    }
}
