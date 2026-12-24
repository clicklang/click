use super::*;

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
