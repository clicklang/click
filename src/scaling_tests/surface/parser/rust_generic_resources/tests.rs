use super::*;

#[test]
fn nested_type_uses_select_only_their_resource_block() {
    for count in [16, 64, 256] {
        let mut source = String::new();
        for index in 0..count {
            source.push_str(&format!(
                "resource slot{index}<A>(p: *const A) {{ views *p; }} \
                 owns slot{index}<Option<Box<T>>>(p); "
            ));
        }
        let (tokens, positions) = tokenizer::tokenize(&source, None).unwrap();
        let length = tokens.len();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            expand_generic_resources(
                tokens,
                positions,
                BTreeSet::new(),
                rust_concrete,
                &BTreeMap::new(),
            )
        });
        let (tokens, _, _) = result.unwrap();
        let instances = tokens.windows(4).filter(|w|
            matches!(w, [Token::Ident(name), Token::LessThan, Token::Ident(t), Token::GreaterThan]
                if name.ends_with("<Option<Box<T>>>") && t == "T")
        ).count();
        assert_eq!(instances, count);
        assert!(
            (length..=4 * length).contains(&work),
            "{work} for {length} tokens"
        );
    }
}
