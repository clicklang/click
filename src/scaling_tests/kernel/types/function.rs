use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::{KernelTerm, MachineIntegerType, VerificationSession};

#[test]
fn signatures_and_calls_follow_arity_and_share_nested_arguments() {
    let _session = VerificationSession::enter();
    let number = KernelType::machine_integer(MachineIntegerType::Int32);
    let pair =
        PureFunctionSignature::new("pair".into(), vec![number.clone(); 2], number.clone()).unwrap();
    let mut samples = vec![];
    for n in [16, 64, 256] {
        let unrelated: Vec<_> = (0..n)
            .map(|i| {
                PureFunctionSignature::new(
                    format!("other{i}"),
                    vec![number.clone(); 2],
                    number.clone(),
                )
                .unwrap()
            })
            .collect();
        let (root, chain) = measure_deterministic_work(|| {
            let mut current = KernelTerm::int32_literal(1);
            for _ in 0..n {
                current = KernelTerm::call(&pair, vec![current.clone(), current]).unwrap();
            }
            current
        });
        let (_, fixed) = measure_deterministic_work(|| {
            KernelTerm::call(&pair, vec![root.clone(), root.clone()]).unwrap()
        });
        let (_, wide) = measure_deterministic_work(|| {
            let f =
                PureFunctionSignature::new("wide".into(), vec![number.clone(); n], number.clone())
                    .unwrap();
            KernelTerm::call(&f, vec![root; n]).unwrap()
        });
        assert!(chain >= n && wide >= n && fixed > 0);
        samples.push((chain, fixed, wide));
        assert_eq!(unrelated.len(), n);
    }
    for pair in samples.windows(2) {
        let [a, b] = pair else { unreachable!() };
        assert!(
            b.0 <= 5 * a.0 && b.1 == a.1 && b.2 <= 5 * a.2,
            "{samples:?}"
        );
    }
}
