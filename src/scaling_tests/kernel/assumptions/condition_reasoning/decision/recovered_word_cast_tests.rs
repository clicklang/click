/// Deciding a recovered cast against a same-provenance pointer compares the
/// two words' equality classes: the decision's work stays flat both as
/// unrelated word equalities grow and as the chain relating the two words
/// grows, since the chain is merged when its facts are assumed.
#[test]
fn recovered_cast_word_decision_ignores_unrelated_word_equalities() {
    let mut samples = Vec::new();
    for size in [1u64, 8, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let object = Address::symbolic(Variable(994_810));
        let (a, b) = (word(10), word(11));
        let (cast, other) = recovered_cast_and(&a, &object, &b, &object);
        let mut facts = PureFactContext::new().assume_proposition(words_equal(a, b));
        for index in 0..size {
            facts =
                facts.assume_proposition(words_equal(word(100 + 2 * index), word(101 + 2 * index)));
        }
        let condition = StoredConditionTerm::written_pointer_equal(&cast, &other);
        let (decision, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_boolean_operand(condition.producer_view())
        });
        assert_eq!(decision, Some(true));
        samples.push((size, work));
    }
    eprintln!("recovered cast decision with unrelated words: {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 4),
        "the decision walked unrelated word equalities: {samples:?}"
    );
}

#[test]
fn recovered_cast_word_decision_does_not_walk_the_word_chain() {
    let mut samples = Vec::new();
    for size in [1u64, 8, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let object = Address::symbolic(Variable(994_811));
        let (a, b) = (word(20), word(21));
        let (cast, other) = recovered_cast_and(&a, &object, &b, &object);
        let mut facts = PureFactContext::new();
        let mut previous = a;
        for index in 0..size {
            let next = word(300 + index);
            facts = facts.assume_proposition(words_equal(previous, next.clone()));
            previous = next;
        }
        facts = facts.assume_proposition(words_equal(previous, b));
        let condition = StoredConditionTerm::written_pointer_equal(&cast, &other);
        let (decision, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.decide_boolean_operand(condition.producer_view())
        });
        assert_eq!(decision, Some(true));
        samples.push((size, work));
    }
    eprintln!("recovered cast decision across a word chain: {samples:?}");
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 4),
        "the decision walked the word equality chain: {samples:?}"
    );
}
