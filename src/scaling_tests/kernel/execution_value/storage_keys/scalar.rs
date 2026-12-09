use super::*;

/// A call key whose only argument is `child`, as a nested scalar argument.
fn call_of(child: ScalarStorageKey) -> ScalarStorageKey {
    ScalarStorageKey::new(ScalarShape::Call(
        "scaling_key_call".into(),
        vec![ArgumentKey::Program(ProgramStorageKey::Scalar(
            ProgramType::UInt64,
            child,
        ))],
    ))
}

fn chain(leaf: u64, depth: usize) -> ScalarStorageKey {
    let mut key = ScalarStorageKey::from_atom(ScalarAtom::Variable(Variable(leaf)));
    for _ in 0..depth {
        key = call_of(key);
    }
    key
}

/// Two independently built keys of one nested call are the same canonical
/// key, so equality and ordering are a pointer comparison at every argument
/// depth, and a key that differs only in its leaf is told apart at once.
/// Building a key probes the interner once per node.
#[test]
fn scalar_key_equality_is_constant_across_argument_depth() {
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let (keys, built) = crate::instrumentation::measure_deterministic_work(|| {
            [
                chain(998_870, depth),
                chain(998_870, depth),
                chain(998_871, depth),
            ]
        });
        assert!(
            built <= 3 * (depth + 1),
            "building is one probe per node at depth {depth}: {built}"
        );
        let ((equal, order), work) = crate::instrumentation::measure_deterministic_work(|| {
            (keys[0] == keys[1], keys[0].cmp(&keys[1]))
        });
        assert!(equal);
        assert!(order.is_eq());
        assert_eq!(work, 0, "equal keys compare by identity at depth {depth}");
        let (equal, miss) =
            crate::instrumentation::measure_deterministic_work(|| keys[0] == keys[2]);
        assert!(!equal);
        assert_eq!(
            miss, 0,
            "distinct canonical keys differ by identity at depth {depth}"
        );
    }
}

/// The interner is a fingerprint map: building a new key, or one already
/// interned, costs the same however many distinct keys the session holds.
#[test]
fn scalar_key_interning_is_constant_in_the_number_of_distinct_keys() {
    let mut costs = Vec::new();
    for count in [256u64, 1024, 4096] {
        let _session = crate::kernel::VerificationSession::enter();
        for index in 0..count {
            call_of(ScalarStorageKey::from_atom(ScalarAtom::Variable(Variable(
                998_000_000 + index,
            ))));
        }
        let leaf = ScalarStorageKey::from_atom(ScalarAtom::Variable(Variable(998_000_000)));
        let (existing, repeated) =
            crate::instrumentation::measure_deterministic_work(|| call_of(leaf.clone()));
        let (_, fresh) = crate::instrumentation::measure_deterministic_work(|| {
            call_of(ScalarStorageKey::from_atom(ScalarAtom::Variable(Variable(
                997_999_999,
            ))))
        });
        assert_eq!(existing, call_of(leaf));
        costs.push((repeated, fresh));
    }
    assert!(
        costs.windows(2).all(|pair| pair[0] == pair[1]),
        "interning work grows with distinct keys: {costs:?}"
    );
}

/// The interner belongs to the verification session. A key kept from an
/// earlier session is not canonical in the next one and still compares equal
/// to the same key built there, by content.
#[test]
fn scalar_keys_from_an_earlier_session_compare_by_content() {
    let kept = {
        let _session = crate::kernel::VerificationSession::enter();
        chain(998_872, 8)
    };
    let _session = crate::kernel::VerificationSession::enter();
    let rebuilt = chain(998_872, 8);
    assert!(!Arc::ptr_eq(&kept.0, &rebuilt.0));
    assert_eq!(kept, rebuilt);
    assert_eq!(kept.cmp(&rebuilt), Ordering::Equal);
    assert_ne!(kept, chain(998_873, 8));
}
