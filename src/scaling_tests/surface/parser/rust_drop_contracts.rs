use super::*;
use crate::instrumentation::measure_deterministic_work;

#[test]
fn readiness_uses_the_arguments_written_in_the_contract() {
    use std::fmt::Write;
    for n in [16, 64, 256] {
        for count in [1, n] {
            let mut text = "impl Destruct for State {
                fn drop_glue(self) { requires (self != State::Pending); }
            }"
            .to_string();
            let head = tokenizer::tokenize(&text, None).unwrap().0.len();
            text.push_str("extern fn release(");
            for i in 0..n {
                write!(text, "arg{i}: State,").unwrap();
            }
            text.push_str(") {");
            for i in n - count..n {
                write!(text, "requires Destruct::ready<State>(arg{i});").unwrap();
            }
            text.push('}');
            let (tokens, positions) = tokenizer::tokenize(&text, None).unwrap();
            let (tokens, positions) = rust_drop_contracts::qualify_calls(tokens, positions);
            let len = tokens.len();
            let source = tokens.into_iter().zip(positions).collect::<Vec<_>>();
            let mut callbacks = InterfaceCallbacks::new();
            let mut drops = DropContracts::default();
            drops.implementations.push(0);
            // Resolve the shared library signature before measuring
            // the selected contract, just as the parser does.
            let types = DropTypes::default();
            let (output, work) = measure_deterministic_work(|| {
                drops
                    .instance("release".into(), "release", &[], &[], head..len)
                    .unwrap();
                drops
                    .specialize(
                        source,
                        BTreeSet::new(),
                        &EnumInstances::new(),
                        types,
                        &mut callbacks,
                    )
                    .unwrap()
                    .0
            });
            let names = output.iter().filter_map(|(token, _)| match token {
                Token::Ident(name) if name.starts_with("arg") => Some(name.clone()),
                _ => None,
            });
            assert!(names.eq((0..n).chain(n - count..n).map(|i| format!("arg{i}"))));
            assert_eq!(callbacks.len(), 1);
            assert_eq!(callbacks["release"].len(), 1);
            assert!(
                (count..=4 * (len + output.len())).contains(&work),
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
        let records = BTreeMap::new();
        let enums = EnumInstances::new();
        let operations = Operations {
            member: consuming_predicate().unwrap(),
            methods: BTreeMap::from([(owner.clone(), method)]),
            ownership: Ownership::new(&source, &records, &enums, BTreeSet::new()),
            destructors: DropTypes::default().destructors,
        };
        let at = &source[0].1;
        let project = |index: usize| {
            let value = [(Token::Ident(format!("value{index}")), at.clone())];
            let mut out = Vec::new();
            operations
                .write(
                    &owner,
                    &value,
                    &mut Projection::new(at, &value),
                    &mut BTreeSet::new(),
                    &mut out,
                )
                .unwrap();
            assert_eq!(out.iter().filter(|token| token.0 == value[0].0).count(), 2);
            assert_eq!(out.iter().filter(|t| is_ident(Some(t), "and")).count(), 1);
            out.len()
        };
        let (size, cold) = measure_deterministic_work(|| project(0));
        assert!((3 * n..=3 * n + 80).contains(&cold), "n={n}, cold={cold}");
        let (_, warm) = measure_deterministic_work(|| {
            for i in 1..=n {
                assert_eq!(project(i), size);
            }
        });
        assert!((n..=n * size).contains(&warm), "n={n}, warm={warm}");
    }
}
