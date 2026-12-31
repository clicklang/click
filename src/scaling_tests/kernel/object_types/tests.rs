use super::*;

/// Each new choice can put the existing result last. Reusing the same
/// result in many arms must not visit all its premises once per arm.
#[test]
fn joining_pointer_origins_shares_nested_and_repeated_premises() {
    let mut costs = Vec::new();
    for count in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = |index| {
            Pointer::new(
                Address::symbolic(Variable(941_000 + index as u64)),
                ProgramType::Int32.ptr(),
            )
        };
        let sources: Vec<_> = (0..count)
            .map(|index| {
                pointer(index)
                    .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(
                        class(),
                        index,
                        71,
                        true,
                    )))
                    .into_shared()
            })
            .collect();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut current = sources[0].clone();
            for source in &sources[1..] {
                let (_, evidence) =
                    ObjectTypeEvidence::common_origin(None, [Some(source), Some(&current)]);
                current = pointer(count)
                    .with_object_type_evidence(evidence)
                    .into_shared();
            }
            ObjectTypeEvidence::common_origin(None, std::iter::repeat_n(Some(&current), count))
        });
        assert_eq!(result.1.unwrap().premises.len(), count);
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(pair[1] > pair[0] && pair[1] <= 5 * pair[0], "{costs:?}");
    }
}

#[test]
fn hashing_a_pointer_word_does_not_walk_its_type_origins() {
    #[derive(Default)]
    struct ByteCounter(usize);
    impl std::hash::Hasher for ByteCounter {
        fn finish(&self) -> u64 {
            self.0 as u64
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0 += bytes.len();
        }
    }
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut evidence = ObjectTypeEvidence::from(class());
        let mut reversed = ObjectTypeEvidence::from(class());
        for index in 0..count {
            evidence = evidence.merge(&ObjectTypeEvidence::parameter(class(), index, 77, true));
            reversed = reversed.merge(&ObjectTypeEvidence::parameter(
                class(),
                count - index - 1,
                77,
                true,
            ));
        }
        assert_eq!(evidence, reversed);
        let word = crate::kernel::eval::cast_program_value_to_type(
            ProgramValue::typed_pointer(
                Address::symbolic(Variable(930_444)),
                ProgramType::Int32.ptr(),
            )
            .with_pointer_object_type_evidence(Some(evidence)),
            ProgramType::UInt64,
            crate::kernel::eval::IntegerConversion::Modular,
            &mut Vec::new(),
            &PureFactContext::new(),
        )
        .unwrap();
        let mut counter = ByteCounter::default();
        std::hash::Hash::hash(&word, &mut counter);
        samples.push(counter.0);
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|sample| *sample == samples[0]),
        "{samples:?}"
    );
}
