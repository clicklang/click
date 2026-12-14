use super::*;

#[test]
fn pointer_relevance_visits_shared_prefixes_once() {
    use crate::kernel::{
        Address, AddressBase, AddressOffset, KernelTerm, KernelTermExport, KernelType,
        MachineOperandView as View, Variable,
    };
    let target = Address::new(
        AddressBase::Concrete("unrelated".into()),
        AddressOffset::constant(0),
    );
    let mut previous = None;
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(986320));
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            CompareRelation::Equal,
            [View::Shared(&root), View::Shared(&root)],
        );
        let proposition = Proposition::condition_is(condition, true);
        let exports = KernelTermExport::machine_export_count();
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            proposition_mentions_pointer(&proposition, &target)
        });
        assert!(!found);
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
fn pointer_relevance_keeps_the_exact_scaled_index_without_exporting() {
    use crate::kernel::test_terms::{
        int32_add, int32_variable, integer_address, scale_int32, uint64_literal,
    };
    use crate::kernel::{Address, AddressBase, KernelTermExport, StoredConditionTerm, Variable};
    let _session = crate::kernel::VerificationSession::enter();
    let address = |index| {
        Address::new(
            AddressBase::Symbolic(Variable(986321)),
            scale_int32(index, 4),
        )
    };
    let mut samples = Vec::new();
    for depth in [4, 8, 16, 32] {
        let mut index = int32_variable(986322);
        let mut other = int32_variable(986323);
        for _ in 0..depth {
            index = int32_add(index, int32_variable(986324));
            other = int32_add(other, int32_variable(986324));
        }
        let target = address(index);
        let different = address(other);
        let root = integer_address(&target);
        let condition = StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::UInt64,
            CompareRelation::Equal,
            [&root, &uint64_literal(0)].map(Word::Shared),
        );
        let proposition = Proposition::condition_is(condition, true);
        let exports = KernelTermExport::machine_export_count();
        let (matches, work) = crate::instrumentation::measure_deterministic_work(|| {
            [&target, &different].map(|pointer| proposition_mentions_pointer(&proposition, pointer))
        });
        assert_eq!(matches, [true, false]);
        samples.push(work);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!root.has_cached_machine_leaf());
    }
    assert!(
        samples.windows(2).all(|w| w[0] < w[1] && w[1] <= 3 * w[0]),
        "scaled index work: {samples:?}"
    );
}
