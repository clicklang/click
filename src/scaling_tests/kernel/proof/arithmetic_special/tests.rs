// Scaling tests of `src/kernel/proof/arithmetic_special.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::CompareRelation;
use crate::kernel::MachineBinaryOp;
use crate::kernel::MachineIntegerType;
use crate::kernel::{MachineCastSpelling, OldMachineTerm};

#[test]
fn cast_identity_reads_interned_integer_operands_without_walking_their_dags() {
    use crate::kernel::{IntegerTerm, KernelTerm, MachineIntegerType, SharedIntegerTerm, Variable};
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut value = IntegerTerm::Variable(Variable(892_000));
        for index in 0..size {
            value = IntegerTerm::add(value, IntegerTerm::Variable(Variable(893_000 + index)));
        }
        let value = SharedIntegerTerm::from(value).root().clone();
        let cast = KernelTerm::integer_to_machine(MachineIntegerType::Int64, value).unwrap();
        let duplicate = cast.clone();
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            operand_identity::equal(View::Shared(&cast), View::Shared(&duplicate))
        });
        assert!(equal);
        assert!(work <= 16, "{size}: {work}");
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn unsigned_widening_identity_work_scales_with_operand_payload() {
    use crate::kernel::{KernelTerm, KernelType};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let mut samples = Vec::new();
    for size in [4, 16, 64, 96] {
        let mut value = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            crate::kernel::Variable(994_111),
        );
        for _ in 0..size {
            value = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [value, KernelTerm::int32_literal(0)],
            );
        }
        let widened = KernelTerm::machine_cast_shared(
            MachineCastSpelling::UInt64From32,
            format,
            MachineIntegerType::UInt64,
            value,
        );
        let (same, work) = crate::instrumentation::measure_deterministic_work(|| {
            operand_identity::equal(View::Shared(&widened), View::Shared(&widened))
        });
        assert!(same);
        assert!(work <= size * 8 + 8, "{size}: {work}");
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * pair[1].0.div_ceil(pair[0].0),
            "{samples:?}"
        );
    }
}

#[test]
fn arithmetic_read_atoms_keep_state_identity_without_scanning_storage() {
    use crate::kernel::{
        KernelMemoryRead, LoadKind, ProgramValue, SymbolicMemory, Variable, intern_memory,
    };
    let format = MachineIntegerType::UInt64;
    let mut samples = Vec::new();
    for size in [8, 64, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(894_000));
        let mut memory = SymbolicMemory::new();
        for index in 0..size {
            memory = memory.store(
                Address::symbolic(Variable(895_000 + index)),
                crate::kernel::test_terms::int32_literal_value(7),
            );
        }
        let memory = intern_memory(memory);
        let read_at = |memory: &crate::kernel::SharedMemory, kind| {
            KernelMemoryRead::at(crate::kernel::ProgramPoint::at(memory), &address)
                .scalar_operand(format, kind)
        };
        let read = read_at(&memory, LoadKind::Bits64);
        let duplicate = read.clone();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(word_view::charge(Word(View::Shared(&read))));
            assert!(operand_identity::equal(
                View::Shared(&read),
                View::Shared(&duplicate)
            ));
            let hash = word_view::hash_index(Word(View::Shared(&read)));
            assert_eq!(hash, word_view::hash_index(Word(View::Shared(&duplicate))));
            assert!(hash.is_some());
        });
        let changed = intern_memory(
            memory
                .memory()
                .clone()
                .store(address.clone(), ProgramValue::uint64_literal(9)),
        );
        let different = read_at(&changed, LoadKind::Bits64);
        assert!(!operand_identity::equal(
            View::Shared(&read),
            View::Shared(&different)
        ));
        let int32 = read_at(&memory, LoadKind::Int32);
        assert!(!operand_identity::equal(
            View::Shared(&read),
            View::Shared(&int32)
        ));
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{samples:?}"
    );
}

#[test]
fn shared_tagged_word_certificates_preserve_bounds_without_exports() {
    use crate::kernel::{KernelTerm, KernelTermExport, MachineOperandView as View};
    let mut previous = None;
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let address = OldMachineTerm::IntegerAddress(
            Box::new(pointer(AddressOffset::constant(0))),
            crate::kernel::AddressObjectClass::NONE,
        );
        let mut root = KernelTerm::retained_machine_operand(format, View::Old(&address));
        let one = KernelTerm::retained_machine_operand(
            format,
            View::Old(&OldMachineTerm::uint64_constant(1)),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root, one.clone()],
            );
        }
        let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [View::Shared(&root), View::Shared(&root)],
        );
        let goal = Proposition::condition_is(condition.clone(), true);
        let exports = KernelTermExport::machine_export_count();
        let (valid, work) = crate::instrumentation::measure_deterministic_work(|| {
            pointer_word_from_alignment(&[], &goal)
        });
        assert!(valid, "size={size}");
        assert!(!pointer_word_from_alignment(
            &[],
            &Proposition::condition_is(condition, false)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if let Some(previous) = previous {
            assert!(
                work <= previous * 5,
                "size={size}, work={work}, previous={previous}"
            );
        }
        previous = Some(work);
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.3s in the parallel gate"]
fn intrinsic_alignment_known_work_ignores_other_blocks_and_related_facts() {
    let mut samples = Vec::new();
    for size in [8, 32, 128, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let block: AddressBase = "intrinsic-alignment-target".into();
        crate::kernel::primitives::register_block_alignment(&block, 8);
        let mut context = crate::kernel::PureFactContext::new();
        for i in 0..size {
            let other: AddressBase = format!("intrinsic-alignment-other-{i}").as_str().into();
            crate::kernel::primitives::register_block_alignment(&other, 16);
            for related in [block.clone(), other] {
                context = context.assume_proposition(Proposition::condition_is(
                    StoredConditionTerm::pointer_aligned(
                        Address::new(related, AddressOffset::constant(i * 8)),
                        8,
                    ),
                    true,
                ));
            }
        }
        let goals =
            [(0, 8, true), (4, 8, false), (0, 16, true)].map(|(offset, alignment, truth)| {
                Proposition::condition_is(
                    StoredConditionTerm::pointer_aligned(
                        Address::new(block.clone(), AddressOffset::constant(offset)),
                        alignment,
                    ),
                    truth,
                )
            });
        let (results, work) = crate::instrumentation::measure_deterministic_work(|| {
            goals
                .each_ref()
                .map(crate::kernel::proof::fact_reasoning::computes_leaf)
        });
        assert_eq!(results, [true, true, false]);
        samples.push(work);
        drop(context);
    }
    // Quadrupling the indexed registry adds lookup levels, not a scan.
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 256),
        "{samples:?}"
    );
    assert!(samples.iter().all(|work| *work < 2048), "{samples:?}");
}

#[test]
fn symbolic_alignment_known_work_ignores_other_recorded_alignments() {
    let _session = crate::kernel::VerificationSession::enter();
    let base: AddressBase = "symbolic-alignment-target".into();
    let at = |base, offset, alignment| {
        Proposition::condition_is(
            StoredConditionTerm::pointer_aligned(Address::new(base, offset), alignment),
            true,
        )
    };
    let premise = at(base.clone(), AddressOffset::constant(0), 8);
    let i = crate::kernel::test_terms::int32_variable(899_012);
    let goals = [8, 4].map(|width| {
        at(
            base.clone(),
            crate::kernel::test_terms::scaled_int32_root(i.clone(), width),
            8,
        )
    });
    let samples = [8, 32, 64].map(|size| {
        let mut facts = crate::kernel::PureFactContext::new().assume_proposition(premise.clone());
        for j in 1..=size {
            for block in [
                base.clone(),
                format!("symbolic-alignment-other-{j}").as_str().into(),
            ] {
                facts = facts.assume_proposition(at(block, AddressOffset::constant(j * 8), 8));
            }
        }
        let (results, work) = crate::instrumentation::measure_deterministic_work(|| {
            goals
                .each_ref()
                .map(|goal| known_pointer_alignment(goal, &facts))
        });
        assert_eq!(results, [true, false]);
        work
    });
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn signed_literal_sum_reads_only_the_base_extrema() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::{StoredConditionTerm, Variable, VerificationSession};
    let _session = VerificationSession::enter();
    let x = OldMachineTerm::var(Variable(895030));
    let number = |n: i32| OldMachineTerm::constant(n as u32);
    let le = |a, b| StoredConditionTerm::signed_less_equal(a, b);
    let sum = OldMachineTerm::written_binary(
        MachineIntegerType::Int32,
        MachineBinaryOp::Add,
        x.clone(),
        number(4),
    );
    let goal = Proposition::condition_is(le(sum.clone(), number(14)), true);
    let too_tight = Proposition::condition_is(le(sum, number(13)), true);
    let mut baseline = None;
    for size in [0, 32, 128] {
        let mut facts = PureFactContext::new().assume_condition(le(x.clone(), number(10)), true);
        for i in 0..size {
            let unrelated = OldMachineTerm::var(Variable(896000 + i));
            for term in [x.clone(), unrelated] {
                facts = facts.assume_condition(le(term, number(20 + i as i32)), true);
            }
        }
        let ((), work) = measure_deterministic_work(|| {
            assert!(known_signed_addition_bound(&goal, &facts));
            assert!(!known_signed_addition_bound(&too_tight, &facts));
        });
        assert_eq!(work, *baseline.get_or_insert(work), "fact count {size}");
    }
}
