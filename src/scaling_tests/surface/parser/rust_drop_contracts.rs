use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn generic_drops_share_one_instance_and_only_project_the_selected_inputs() {
    let text = "impl Destruct for State {
        fn drop_glue(self) { requires self != State::Pending; }
    } extern fn release() {}";
    let (tokens, positions) = tokenizer::tokenize(text, None).unwrap();
    let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
    let (owner, _) = destructor(&source, 0, false).unwrap();
    let at = source.len() - 1;
    for n in [16, 64, 256] {
        let parameters = (0..n).map(|i| format!("arg{i}")).collect::<Vec<_>>();
        for count in [1, n] {
            let mut caller = "release".to_owned();
            for _ in 0..count {
                crate::languages::rust::names::push_type_argument(&mut caller, &owner);
            }
            let inputs = (n - count..n).map(|i| (i, owner.clone())).collect();
            let mut callbacks = InterfaceCallbacks::new();
            let mut drops = DropContracts::default();
            drops.implementations.push(0);
            let source = source.clone();
            let (output, work) = measure_deterministic_work(|| {
                drops
                    .register_inputs(caller, &inputs, &parameters, at, &source[at].1)
                    .unwrap();
                assert_eq!(drops.callers.len(), 1);
                drops
                    .specialize(
                        source,
                        BTreeSet::new(),
                        &EnumInstances::new(),
                        &mut callbacks,
                    )
                    .unwrap()
                    .0
            });
            let names = output.iter().filter_map(|(token, _)| match token {
                Token::Ident(name) if name.starts_with("arg") => Some(name),
                _ => None,
            });
            assert!(names.eq(parameters[n - count..].iter()));
            assert_eq!(callbacks.len(), 1);
            assert_eq!(callbacks.first_key_value().unwrap().1.len(), 1);
            assert!(
                (count..=40 * count + 32).contains(&work),
                "n={n}, count={count}, work={work}"
            );
        }
    }
}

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
