// Scaling tests of `src/kernel/proof/integer_cast_identity.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::OldMachineTerm;

/// A narrow value's 32-bit widening is identified with the value in work
/// independent of the ambient premises, when the certificate cites bounds on
/// the value inside its own format; bounds past that format, a premise that
/// is not a bound, and a 32-bit word that is not the value's widening are
/// refused.
#[test]
fn integer_cast_identity_identifies_only_the_widening_of_a_narrow_value() {
    let word = OldMachineTerm::var(Variable(168_010));
    let observation = |ty, value: crate::kernel::MachineOperandView<'_>| {
        IntegerTerm::from_machine(ty, value).unwrap()
    };
    let equal = |left, right| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(left, right),
            true,
        )
    };
    for source in [Ty::UInt8, Ty::UInt16, Ty::Int8, Ty::Int16] {
        let narrow = OldMachineTerm::machine_integer_cast(Ty::Int32, source, word.clone());
        let original = observation(
            source,
            crate::kernel::MachineOperandView::Old(&narrow.clone()),
        );
        let bounds = |lo: num_bigint::BigInt, hi: num_bigint::BigInt| {
            vec![
                le(IntegerTerm::constant(lo), original.clone()),
                le(original.clone(), IntegerTerm::constant(hi)),
            ]
        };
        let (lo, hi) = source.format().bounds();
        let mask = (1u32 << source.format().bits()) - 1;
        for destination in [Ty::Int32, Ty::UInt32] {
            if !destination.format().contains(source.format()) {
                continue;
            }
            let widened = OldMachineTerm::machine_integer_cast(source, destination, narrow.clone());
            let goal = equal(
                observation(
                    destination,
                    crate::kernel::MachineOperandView::Old(&widened),
                ),
                original.clone(),
            );
            let mut premises = bounds(lo.clone(), hi.clone());
            // Measure ambient premises separately from the selected operands'
            // one-time cache preparation.
            check_rule(vec![0, 1], &goal, &premises).unwrap();
            let mut costs = Vec::new();
            for ambient in [0, 16, 64, 256, 1024] {
                premises.resize_with(ambient + 2, || {
                    Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::variable(Variable(168_011)),
                        true,
                    )
                });

                let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                    check_rule(vec![0, 1], &goal, &premises)
                });
                result.unwrap();
                costs.push(work);
                assert!(check_rule(vec![0, 2], &goal, &premises).is_err());
            }
            assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
            for (lower, upper) in [(lo.clone() - 1, hi.clone()), (lo.clone(), hi.clone() + 1)] {
                assert!(
                    check_rule(vec![0, 1], &goal, &bounds(lower, upper)).is_err(),
                    "{source:?} -> {destination:?}"
                );
            }
            // A bare word, a mask of it by anything but the format's mask,
            // or a word built by 32-bit arithmetic is no widening of the
            // value, whatever bounds are cited.
            for carrier in [
                word.clone(),
                OldMachineTerm::bitwise_and(word.clone(), OldMachineTerm::constant(mask)),
                OldMachineTerm::bitwise_and(word.clone(), OldMachineTerm::constant(mask + 1)),
                OldMachineTerm::add(word.clone(), OldMachineTerm::constant(1)),
                OldMachineTerm::add(
                    OldMachineTerm::bitwise_and(word.clone(), OldMachineTerm::constant(mask)),
                    OldMachineTerm::constant(1),
                ),
            ] {
                let goal = equal(
                    observation(
                        destination,
                        crate::kernel::MachineOperandView::Old(&carrier),
                    ),
                    original.clone(),
                );
                assert!(
                    check_rule(vec![0, 1], &goal, &bounds(lo.clone(), hi.clone())).is_err(),
                    "{source:?} -> {destination:?}"
                );
            }
        }
    }
}

/// `to_integer(to_T(z)) == z` is checked in work independent of unrelated
/// premises and of the size of the converted operand `z`: one match on the
/// observation's root, one identity comparison of `z`, two endpoint
/// comparisons.
#[test]
fn integer_conversion_identity_ignores_unrelated_premises_and_operand_size() {
    let equal = |left, right| {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(left, right),
            true,
        )
    };
    for destination in [Ty::Int8, Ty::UInt64, Ty::UInt128] {
        let (lo, hi) = destination.format().bounds();
        let mut costs = Vec::new();
        for (ambient, depth) in [(0usize, 1usize), (16, 4), (256, 16), (1024, 64)] {
            let mut z = IntegerTerm::Variable(Variable(168_201));
            for step in 0..depth {
                z = IntegerTerm::add(z, IntegerTerm::Variable(Variable(168_300 + step as u64)));
            }
            let converted = IntegerTerm::from_machine(
                destination,
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::IntegerToMachine {
                    value: z.clone().into(),
                    destination,
                }),
            )
            .unwrap();
            let goal = equal(converted, z.clone());
            let mut premises = vec![
                le(IntegerTerm::constant(lo.clone()), z.clone()),
                le(z.clone(), IntegerTerm::constant(hi.clone())),
            ];
            premises.resize_with(ambient + 2, || {
                Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::variable(Variable(168_202)),
                    true,
                )
            });

            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                check_rule(vec![0, 1], &goal, &premises)
            });
            result.unwrap_or_else(|error| panic!("{destination:?}: {error:?}"));
            costs.push(work);
        }
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "{destination:?}: {costs:?}"
        );
    }
}
