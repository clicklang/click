// Scaling tests of src/kernel/proof/fact_reasoning/uintn.rs.
use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::{AlgebraicType, Variable, VerificationSession};

#[test]
fn word_identities_stop_at_opaque_calls_and_the_local_node_limit() {
    let _session = VerificationSession::enter();
    let ty = AlgebraicType::parameter("U".to_owned());
    let word = |id| KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(id));
    let binary = |op: Op, x: &KernelTerm, y: &KernelTerm| {
        KernelTerm::algebraic_call(
            ty.clone(),
            op.signature("U").unwrap().name().to_owned(),
            vec![(x.clone(), None), (y.clone(), None)],
        )
    };
    let x = word(1081070);
    let y = word(1081071);
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut opaque = y.clone();
        let mut repeated = y.clone();
        for _ in 0..size {
            opaque =
                KernelTerm::algebraic_call(ty.clone(), "opaque".to_owned(), vec![(opaque, None)]);
            repeated = binary(Op::Add, &repeated, &repeated);
        }
        let sum = binary(Op::Add, &x, &opaque);
        let result = binary(Op::Subtract, &sum, &opaque);
        let (true_identity, work) = measure_deterministic_work(|| modular_equality(&result, &x));
        assert!(true_identity && work > 0);
        assert!(!modular_equality(&result, &y));
        let mut reading = Reading::new("U");
        let (actual, cost) = measure_deterministic_work(|| reading.word(&repeated, true));
        assert_eq!(actual.is_some(), size == 4);
        assert!(cost <= 2 * 64);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn bitwise_proofs_do_constant_work_beyond_the_selected_mask() {
    let _session = VerificationSession::enter();
    let ty = AlgebraicType::parameter("U".to_owned());
    let x = KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(1081075));
    let y = KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(1081076));
    let binary = |op: Op, a: &KernelTerm, b: &KernelTerm| {
        KernelTerm::algebraic_call(
            ty.clone(),
            op.signature("U").unwrap().name().to_owned(),
            vec![(a.clone(), None), (b.clone(), None)],
        )
    };
    let mut costs = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut mask = y.clone();
        let mut deep = x.clone();
        for _ in 0..size {
            mask = KernelTerm::algebraic_call(ty.clone(), "opaque".to_owned(), vec![(mask, None)]);
            deep = binary(Op::And, &deep, &deep);
        }
        let masked = binary(Op::And, &mask, &x);
        let left = binary(Op::Or, &x, &masked);
        let (proved, cost) =
            measure_deterministic_work(|| bits::equal_at_every_position(&left, &x, &[], "U"));
        assert_eq!(proved, Some(true));
        assert_eq!(
            bits::equal_at_every_position(&left, &mask, &[], "U"),
            Some(false)
        );
        let (self_equal, visits) =
            measure_deterministic_work(|| bits::equal_at_every_position(&deep, &deep, &[], "U"));
        assert_eq!(self_equal, (size == 4).then_some(true));
        assert!(visits <= 64 && cost > 0);
        costs.push(cost);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}
