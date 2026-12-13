// Scaling tests of `src/kernel/memory_history.rs` (module `pointer_store_endpoint_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_var, scale_int32_root};

/// The version's own store answers only for a full typed pointer at an
/// address the cited conditions prove the read's; it cannot answer from an
/// older store, a missing alias, or partial bytes, and its work does not
/// grow with unrelated stores or facts.
#[test]
fn version_pointer_store_preserves_width_history_and_scales() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = |id| {
        Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(id)), 4),
        )
    };
    let written = base(160_001).offset_by_bytes(8);
    let address = base(160_002).offset_by_bytes(8);
    let alias = Proposition::condition_is(
        StoredConditionTerm::address_equal(&base(160_001), &base(160_002)),
        true,
    );
    let step = |state: &ExecutionState, pointer: Address, value: ProgramValue| {
        state
            .clone()
            .with_memory(state.memory().clone().store(pointer, value))
    };
    let pointer = |target: Address| ProgramValue::typed_pointer(target, ProgramType::Int32Pointer);
    fn read(
        state: &ExecutionState,
        address: &Address,
        kind: LoadKind,
        bytes: u32,
        context: &PureFactContext,
    ) -> Option<ProgramValue> {
        version_read_value(&state.program_point(), address, kind, bytes, context)
    }
    let mut samples = Vec::new();
    let sizes = [4u64, 16, 64, 256];
    for count in sizes {
        let mut context = PureFactContext::new().assume_proposition(alias.clone());
        let mut state = ExecutionState::new();
        for index in 0..count {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(170_000 + index * 2)),
                    &Address::symbolic(Variable(170_001 + index * 2)),
                ),
                true,
            );
            state = step(
                &state,
                written.offset_by_bytes(32 + index as u32 * 8),
                ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(index)),
            );
        }
        let stored = Address::symbolic(Variable(180_000 + count));
        let state = step(&state, written.clone(), pointer(stored.clone()));
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            read(&state, &address, LoadKind::Int32, 8, &context)
        });
        assert_eq!(value, Some(pointer(stored.clone())));
        samples.push(work);
        for (kind, bytes) in [
            (LoadKind::Int32, 4),
            (LoadKind::Int32, 16),
            (LoadKind::Bits64, 8),
        ] {
            assert!(read(&state, &address, kind, bytes, &context).is_none());
        }
        assert!(
            read(
                &state,
                &address,
                LoadKind::Int32,
                8,
                &PureFactContext::new()
            )
            .is_none()
        );
        assert!(
            read(
                &state,
                &address.offset_by_bytes(4),
                LoadKind::Int32,
                8,
                &context
            )
            .is_none()
        );
        // Same offset in another object is not the stored address.
        assert!(
            read(
                &state,
                &Address::symbolic(Variable(190_000 + count)).offset_by_bytes(8),
                LoadKind::Int32,
                8,
                &context
            )
            .is_none()
        );
        let overwritten = step(&state, written.clone(), pointer(Address::null()));
        assert_eq!(
            read(&overwritten, &address, LoadKind::Int32, 8, &context),
            Some(pointer(Address::null()))
        );
        // A later narrower store over the cell leaves no complete pointer.
        for offset in [0, 4] {
            let changed = step(
                &state,
                written.offset_by_bytes(offset),
                crate::kernel::test_terms::int32_literal_value(1),
            );
            assert!(read(&changed, &address, LoadKind::Int32, 8, &context).is_none());
        }
    }
    assert!(samples[3] <= samples[0] * 4 + 64, "{samples:?}");
    let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 64);
    assert!(indexed(&samples), "{samples:?}");
    let rescanned = samples
        .iter()
        .zip(sizes)
        .map(|(work, size)| work + usize::try_from(size).unwrap())
        .collect::<Vec<_>>();
    assert!(
        !indexed(&rescanned),
        "the smaller endpoint fixture must detect an ambient scan: {samples:?}"
    );
}
