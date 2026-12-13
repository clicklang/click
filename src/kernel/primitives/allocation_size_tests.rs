use super::*;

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
    let bytes = OldMachineTerm::var(Variable(7));
    let narrow = AllocationSize::int32(bytes.clone());
    let wide = AllocationSize::uint64(crate::kernel::StoredMachineTerm::from_written_word(
        crate::kernel::MachineIntegerType::UInt64,
        bytes.clone(),
    ));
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
            AllocationSize::uint64(crate::kernel::StoredMachineTerm::from_written_word(
                crate::kernel::MachineIntegerType::UInt64,
                OldMachineTerm::uint64_constant(16),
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
    let n = OldMachineTerm::var(Variable(7));
    let wide = |bytes| {
        AllocationSize::uint64(crate::kernel::StoredMachineTerm::from_written_word(
            crate::kernel::MachineIntegerType::UInt64,
            bytes,
        ))
    };
    let product = wide(OldMachineTerm::uint64_multiply(
        n.clone(),
        OldMachineTerm::uint64_constant(4),
    ));
    assert_eq!(written_count_of(&product, 4), Some(n.clone()));
    assert_eq!(written_count_of(&product, 8), None);
    assert_eq!(
        written_count_of(&product, 1),
        Some(product.stored_bytes().old_form().clone())
    );
    let constant = wide(OldMachineTerm::uint64_constant(1 << 35));
    assert_eq!(
        written_count_of(&constant, 8),
        Some(OldMachineTerm::uint64_constant(1 << 32))
    );
    assert_eq!(
        written_count_of(&wide(OldMachineTerm::uint64_constant((1 << 35) + 2)), 4),
        None
    );
    let narrow = AllocationSize::int32(OldMachineTerm::multiply(
        n.clone(),
        OldMachineTerm::constant(4),
    ));
    assert_eq!(written_count_of(&narrow, 4), Some(n.clone()));
    assert_eq!(
        written_count_of(
            &AllocationSize::int32(product.stored_bytes().old_form().clone()),
            4
        ),
        None
    );
}

#[test]
fn allocation_size_rewrite_keeps_the_mappers_payload_over_either_word_argument_form() {
    let _session = crate::kernel::VerificationSession::enter();
    let argument = OldMachineTerm::var(Variable(10993631));
    let inner = |argument| OldMachineTerm::ClickFunctionApplication {
        name: "size_payload".into(),
        arguments: vec![argument],
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let before = SharedMachineIntegerTerm::intern(
        MachineIntegerType::UInt32,
        inner(PureFunctionArgument::Value(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(argument.clone()),
        ))),
    );
    let after = SharedMachineIntegerTerm::intern(
        MachineIntegerType::UInt32,
        inner(PureFunctionArgument::SharedMachine(
            SharedMachineIntegerTerm::intern(MachineIntegerType::UInt32, argument),
        )),
    );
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
    let outer = |argument| OldMachineTerm::ClickFunctionApplication {
        name: "size_wrapper".into(),
        arguments: vec![PureFunctionArgument::SharedMachine(argument)],
        declared: crate::kernel::DeclaredResultType::int32(),
    };
    let original = outer(before);
    let replacement = outer(after.clone());
    assert_eq!(
        original, replacement,
        "native equality observes the argument ID"
    );
    let mapped = AllocationSize::int32(original).map_stored_bytes(|word| {
        crate::kernel::StoredMachineTerm::from_written_word(word.format(), replacement)
    });
    // Both argument forms import to one root, so the rewrite keeps the
    // replacement's value; its written payload is not retained.
    let OldMachineTerm::ClickFunctionApplication { name, .. } = mapped.stored_bytes().old_form()
    else {
        panic!("call");
    };
    assert_eq!(name, "size_wrapper");
}

/// TODO(M5-delete): C — the expected counts are written words.
fn written_count_of(size: &AllocationSize, element_width: u32) -> Option<OldMachineTerm> {
    size.stored_element_count(element_width)
        .map(|count| count.old_form().clone())
}
