use super::*;
use crate::kernel::test_terms as roots;

fn hash_of(value: &impl std::hash::Hash) -> u64 {
    use std::hash::Hasher;
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut hasher);
    hasher.finish()
}

/// SymbolicMemory state hashes name symbolic loads, so tagging every existing (32-bit)
/// size must not change them: an `Int32` size hashes and prints as its
/// byte term. The kind still separates the two sizes of one term.
#[test]
fn a_32_bit_size_hashes_and_prints_as_its_bytes() {
    let _session = crate::kernel::VerificationSession::enter();
    let bytes = roots::stored(roots::int32_variable(7));
    let narrow = AllocationSize::int32(bytes.clone());
    let wide = AllocationSize::uint64(roots::stored(roots::uint64_var(Variable(7))));
    assert_eq!(hash_of(&narrow), hash_of(&bytes));
    assert_eq!(format!("{narrow:?}"), format!("{bytes:?}"));
    assert_ne!(narrow, wide);
    assert_ne!(hash_of(&narrow), hash_of(&wide));
}

/// The `allocation` token, its owned range, and its coverage carry the
/// size's kind, and reading the token back recovers it.
#[test]
fn allocation_tokens_and_ranges_carry_the_allocation_size_kind() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(AddressBase::Heap(3), AddressOffset::constant(0));
    for (size, value_is_wide, range_kind) in [
        (AllocationSize::int32(16), false, RangeIndexKind::Int32),
        (
            AllocationSize::uint64(crate::kernel::test_terms::stored(
                crate::kernel::test_terms::uint64_literal(16),
            )),
            true,
            RangeIndexKind::UInt64,
        ),
    ] {
        let token = ResourceFact::own_heap_allocation(base.clone(), &size);
        let (read_base, read_size) = token.allocation_size().expect("an allocation token");
        assert_eq!(read_base.address(), &base);
        assert_eq!(read_size, size);

        assert_eq!(
            matches!(size.token_value(), Some(ProgramValue::UInt64(_))),
            value_is_wide
        );
        assert_eq!(size.byte_range(base.clone()).kind(), range_kind);
    }
}

#[test]
fn indexed_allocation_tokens_keep_the_selected_byte_count_cold() {
    use crate::kernel::{KernelTerm, KernelTermExport};

    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(AddressBase::Heap(4), AddressOffset::constant(0));
    for carrier in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let root = KernelTerm::integer_to_machine(carrier, KernelTerm::integer_literal(16.into()))
            .unwrap();
        let size = AllocationSize::from_value(root.clone().into()).unwrap();
        let token = ResourceFact::own_heap_allocation(base.clone(), &size);
        let exports = KernelTermExport::machine_export_count();
        let context = ResourceContext::new().unchecked_with_fact(token);
        let indexed = context.owned_allocation_tokens().next().unwrap();
        let (pointer, indexed_size) = indexed.allocation_size().unwrap();
        assert_eq!(pointer.address(), &base);
        assert_eq!(indexed_size, size);
        assert_eq!(indexed_size.bytes.root(), Some(&root));
        let range = indexed_size.byte_range(base.clone());
        assert_eq!(range.end_bound.root(), Some(&root));
        assert_eq!(range.end_bound.format(), carrier);
        let Resource::Token { arguments, .. } = indexed.resource() else {
            panic!("allocation token");
        };
        let slot = arguments.retained_program_slot(1).unwrap();
        assert!(!slot.has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn wide_byte_counts_extend_the_unsigned_word_without_export() {
    use crate::kernel::{KernelTermExport, KernelTermNode, MachineCastSpelling as E};
    use MachineIntegerType as T;
    let _session = crate::kernel::VerificationSession::enter();
    let count = roots::int32_variable(1_006_801);
    let size = AllocationSize::int32(count.clone());
    let exports = KernelTermExport::machine_export_count();
    for (format, expected) in [(T::Int64, E::Int64FromUInt32), (T::UInt64, E::UInt64From32)] {
        let result = size.wide_byte_operand(format);
        let KernelTermNode::MachineCast {
            encoding,
            source,
            destination,
            operand,
        } = result.node()
        else {
            panic!("symbolic allocation size keeps the extension");
        };
        assert_eq!(
            (*encoding, *source, *destination),
            (expected, T::UInt32, format)
        );
        assert_eq!(operand, &count.with_machine_observation_type(T::UInt32));
    }
    assert!(!count.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn allocation_element_ranges_keep_the_written_count_cold() {
    use crate::kernel::{KernelTerm, KernelTermExport, MachineBinaryOp};

    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(AddressBase::Heap(5), AddressOffset::constant(0));
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let count = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(7));
        let width = KernelTerm::machine_word(format, 4);
        for factors in [
            [count.clone(), width.clone()],
            [width.clone(), count.clone()],
        ] {
            let product =
                KernelTerm::machine_binary_shared(format, MachineBinaryOp::Multiply, factors);
            let size = AllocationSize::from_value(product.into()).unwrap();
            let exports = KernelTermExport::machine_export_count();
            let bound = size.stored_element_count(4).unwrap();
            let range = size.range_with_stored_count(base.clone(), bound, 4);
            assert_eq!(range.end_bound.root(), Some(&count));
            assert_eq!(range.end_bound.format(), format);
            assert!(size.stored_element_count(8).is_none());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

/// A 64-bit size spells its element count at `uint64`: `n` of `n * w`
/// and a divisible constant; a 32-bit size keeps the 32-bit reading, and
/// neither reads the other's format.
#[test]
fn a_64_bit_size_counts_its_elements_at_uint64() {
    let _session = crate::kernel::VerificationSession::enter();
    let n = roots::uint64_var(Variable(7));
    let wide = |bytes| AllocationSize::uint64(roots::stored(bytes));
    let bytes = roots::uint64_binary(
        MachineBinaryOp::Multiply,
        n.clone(),
        roots::uint64_literal(4),
    );
    let product = wide(bytes.clone());
    assert_eq!(product.stored_element_count(4), Some(roots::stored(n)));
    assert_eq!(product.stored_element_count(8), None);
    assert_eq!(
        product.stored_element_count(1),
        Some(roots::stored(bytes.clone()))
    );
    let constant = wide(roots::uint64_literal(1 << 35));
    assert_eq!(
        constant.stored_element_count(8),
        Some(roots::stored(roots::uint64_literal(1 << 32)))
    );
    assert_eq!(
        wide(roots::uint64_literal((1 << 35) + 2)).stored_element_count(4),
        None
    );
    let n = roots::int32_variable(7);
    let narrow =
        roots::int32_allocation_size(roots::folded_multiply(n.clone(), roots::int32_literal(4)));
    assert_eq!(narrow.stored_element_count(4), Some(roots::stored(n)));
    let mismatch = AllocationSize::int32(roots::stored_at(MachineIntegerType::Int32, bytes));
    assert_eq!(mismatch.stored_element_count(4), None);
}

#[test]
fn allocation_size_rewrite_keeps_the_mappers_payload_over_either_word_argument_form() {
    let _session = crate::kernel::VerificationSession::enter();
    let argument = roots::uint32_var(Variable(10993631));
    // Import each written payload separately. Interning the call root first
    // would select one spelling for both equal arguments.
    let inner = |argument| {
        SharedMachineIntegerTerm::intern(
            MachineIntegerType::UInt32,
            OldMachineTerm::ClickFunctionApplication {
                name: "size_payload".into(),
                arguments: vec![argument],
                declared: crate::kernel::DeclaredResultType::int32(),
            },
        )
    };
    let before = inner(PureFunctionArgument::Value(roots::uint32_value(
        argument.clone(),
    )));
    let after = inner(PureFunctionArgument::SharedMachine(roots::shared_machine(
        MachineIntegerType::UInt32,
        argument,
    )));
    assert_eq!(
        before, after,
        "the observations have the same numeric identity"
    );
    // The two argument forms are one value; their written payloads still differ.
    assert_eq!(before.structural_value(), after.structural_value());
    assert_ne!(
        format!("{:?}", before.structural_value()),
        format!("{:?}", after.structural_value()),
        "producer payloads differ"
    );
    let outer = |argument| {
        roots::click_call(
            "size_wrapper",
            vec![PureFunctionArgument::SharedMachine(argument)],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let original = outer(before);
    let replacement = outer(after);
    assert_eq!(original, replacement);
    let mapped = roots::int32_allocation_size(original)
        .map_stored_bytes(|_| roots::stored(replacement.clone()));
    let MachineOperandView::Shared(root) = mapped.byte_operand() else {
        panic!("call")
    };
    assert_eq!(root, &replacement);
}
