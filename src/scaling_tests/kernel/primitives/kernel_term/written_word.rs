use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;
use crate::kernel::test_terms as roots;

#[test]
fn untyped_nested_call_lends_one_slot_with_whole_call_and_sibling_outputs_cold() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = Variable(997550);
    for arity in [2, 64, 1024] {
        let variable = |id| WrittenWordSlot::rewritten_argument(roots::int32_var(id)).unwrap();
        let slots = || {
            let large = WrittenWordSlot::untyped_call(
                "large".into(),
                (0..arity).map(|i| variable(Variable(998000 + i as u64))),
            );
            [WrittenWordSlot::untyped_call(
                "g".into(),
                [variable(x), large],
            )]
        };
        let root = KernelTerm::written_word_call(MachineIntegerType::UInt8, "f".into(), slots());
        let KernelTermNode::WrittenMachine(KernelWrittenMachine { source: value, .. }) =
            root.node()
        else {
            panic!("written f")
        };
        let WrittenWordInput::Call(f) = value.as_ref() else {
            panic!("outer call")
        };
        let [WrittenWordSlot::Call(g)] = &*f.slots else {
            panic!("untyped g")
        };
        let [
            WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(_), x_word),
            WrittenWordSlot::Call(large),
        ] = &*g.slots
        else {
            panic!("ordered arguments of g")
        };
        let assert_cold_calls = || {
            assert!(f.native.get().is_none());
            assert!(g.native.get().is_none());
            assert!(large.native.get().is_none());
            assert!(large.slots.iter().all(
                |slot| matches!(slot, WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(_), word) if word.get().is_none())
            ));
        };
        assert_cold_calls();
        assert!(x_word.get().is_none());
        let exports = KernelTermExport::machine_export_count();
        let (name, outer) = MachineOperandView::Shared(&root).word_call().unwrap();
        assert_eq!(name, "f");
        let (children, work) = crate::instrumentation::measure_deterministic_work(|| {
            let (None, name, children) = outer.nested_call(0).unwrap() else {
                panic!("g has no result carrier")
            };
            assert_eq!((name, children.len()), ("g", 2));
            assert!(x_word.get().is_none());
            let (None, selected) = children.argument(0).unwrap() else {
                panic!("bare x")
            };
            assert_eq!(selected.variable(), Some(&x));
            children
        });
        assert_eq!(work, 2);
        assert_cold_calls();
        let (None, name, leaves) = children.nested_call(1).unwrap() else {
            panic!("untyped sibling")
        };
        assert_eq!((name, leaves.len()), ("large", arity));
        assert!(children.nested_call(2).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_cold_calls();

        assert_eq!(
            root.scalar_storage_key(),
            ScalarStorageKey::for_written_call("f", &slots())
        );
        assert_cold_calls();
        let written = root.retained_machine_input().unwrap();
        assert_eq!(ScalarStorageKey::native(written), root.scalar_storage_key());
        assert!(f.native.get().is_some());
    }
}

/// A written leaf around a selected read is that read: every construction
/// of the same read, point and kind is one term, at constant work, however
/// many reads of the same cell or of other cells are alive. A different
/// kind or cell is another term.
#[test]
fn written_read_leaves_of_one_read_are_one_term_at_constant_work() {
    use crate::kernel::{Address, LoadKind, ProgramPoint, SymbolicMemory, WrittenMachineRead};
    let _session = crate::kernel::VerificationSession::enter();
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let point = ProgramPoint::at(&memory);
    let cell = Address::symbolic(Variable(997_700));
    let leaf = |address: &Address, kind, format| {
        KernelTerm::from_owned_machine_read(
            format,
            WrittenMachineRead::named(point.clone(), Box::new(address.clone()), kind),
        )
    };
    let mut works = Vec::new();
    for count in [1u64, 64, 1024] {
        let unrelated = (0..count)
            .map(|i| {
                leaf(
                    &Address::symbolic(Variable(998_000 + i)),
                    LoadKind::UInt32,
                    MachineIntegerType::UInt32,
                )
            })
            .collect::<Vec<_>>();
        let same = (0..count)
            .map(|_| leaf(&cell, LoadKind::UInt32, MachineIntegerType::UInt32))
            .collect::<Vec<_>>();
        assert!(same.iter().all(|term| term.id() == same[0].id()));
        assert!(unrelated.iter().all(|term| term.id() != same[0].id()));
        let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
            leaf(&cell, LoadKind::UInt32, MachineIntegerType::UInt32)
        });
        assert_eq!(again.id(), same[0].id());
        assert_ne!(
            leaf(&cell, LoadKind::UInt8, MachineIntegerType::UInt8).id(),
            same[0].id()
        );
        assert_ne!(
            leaf(
                &Address::symbolic(Variable(997_701)),
                LoadKind::UInt32,
                MachineIntegerType::UInt32
            )
            .id(),
            same[0].id()
        );
        works.push(work);
    }
    assert!(works.windows(2).all(|pair| pair[0] == pair[1]), "{works:?}");
}

/// An address leaf is keyed by its address and by the object class an
/// integer-to-pointer cast reads, which address equality ignores: the same
/// address with another class is another term, at constant work however
/// many address leaves are alive.
#[test]
fn written_address_leaves_keep_their_object_class() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    use crate::kernel::{Address, AddressObjectClass};
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let leaf = |address: &Address, class: Option<CScalarClass>| {
        KernelTerm::from_written_word_input(
            format,
            WrittenWordInput::Word(WrittenWordSlot::Address(
                Box::new(address.clone()),
                AddressObjectClass::new(class.map(CAccessClass::Scalar)),
                OnceLock::new(),
            )),
        )
    };
    let cell = Address::symbolic(Variable(997_800));
    let mut works = Vec::new();
    for count in [1u64, 64, 1024] {
        let unrelated = (0..count)
            .map(|i| {
                leaf(
                    &Address::symbolic(Variable(999_000 + i)),
                    Some(CScalarClass::Int),
                )
            })
            .collect::<Vec<_>>();
        let int = leaf(&cell, Some(CScalarClass::Int));
        let (again, work) = crate::instrumentation::measure_deterministic_work(|| {
            leaf(&cell, Some(CScalarClass::Int))
        });
        assert_eq!(again.id(), int.id());
        assert_ne!(leaf(&cell, Some(CScalarClass::Long)).id(), int.id());
        assert_ne!(leaf(&cell, None).id(), int.id());
        assert!(unrelated.iter().all(|term| term.id() != int.id()));
        works.push(work);
    }
    assert!(works.windows(2).all(|pair| pair[0] == pair[1]), "{works:?}");
}

#[test]
fn written_match_leaves_import_their_scrutinee_once_and_hash_by_its_root() {
    use crate::kernel::{
        AlgebraicBitvectorMatchArm, AlgebraicTermNode, AlgebraicValue, AlgebraicValueType,
        KernelMatch, ProgramType,
    };
    use std::hash::{Hash, Hasher};
    /// Counts the bytes a key writes: its hashing work.
    struct Bytes(usize);
    impl Hasher for Bytes {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, bytes: &[u8]) {
            self.0 += bytes.len();
        }
    }
    // TODO(M5-delete): the measured import builds a written match key.
    // A typed KernelMatch imports the scrutinee before the measurement,
    // and WrittenMatchDeclaration can only be built inside compound.rs.
    let match_word = |size: u64, variant: &str| {
        let field = |index: u64| {
            AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(
                988_000 + index,
            ))
        };
        let mut scrutinee =
            KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32);
                size as usize
            ]);
        scrutinee.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: (0..size).map(field).collect(),
        };
        OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(scrutinee),
            arms: vec![AlgebraicBitvectorMatchArm {
                variant: variant.into(),
                bindings: vec![],
                body: OldMachineTerm::var(Variable(987_999)),
                binding_names: Default::default(),
            }],
        }
    };
    let (mut builds, mut hashes) = (Vec::new(), Vec::new());
    for size in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let word = match_word(size, "Arm");
        let (first, build) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word)
        });
        // Another native copy of the same match is the same leaf; another
        // arm variant is another leaf.
        let again = KernelTerm::owned_written_machine_operand(
            MachineIntegerType::UInt64,
            match_word(size, "Arm"),
        );
        assert_eq!(first, again);
        let other = KernelTerm::owned_written_machine_operand(
            MachineIntegerType::UInt64,
            match_word(size, "Other"),
        );
        assert_ne!(first, other);
        let KernelTermNode::WrittenMachine(leaf) = first.node() else {
            panic!("written match leaf")
        };
        let mut bytes = Bytes(0);
        leaf.hash(&mut bytes);
        assert!(!first.written_compound_has_native_output());
        assert!(!other.written_compound_has_native_output());
        builds.push(build);
        hashes.push(bytes.0);
    }
    // Hashing reads the scrutinee's root, never its fields.
    assert!(
        hashes.windows(2).all(|pair| pair[0] == pair[1]),
        "{hashes:?}"
    );
    // Building imports the scrutinee once: linear in its own fields.
    assert!(builds[0] > 0, "{builds:?}");
    assert!(
        builds
            .windows(2)
            .all(|pair| pair[1] <= pair[0] * 4 * 2 + 100),
        "{builds:?}"
    );
}

#[test]
fn opening_nested_compound_casts_visits_each_part_once() {
    use MachineIntegerType::{Int32, UInt64};
    use WrittenCompoundPart as Part;
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut parts = Vec::new();
        for _ in 0..depth {
            parts.push(Part::Cast(MachineCastSpelling::Generic, UInt64, Int32));
            parts.push(Part::Cast(MachineCastSpelling::Generic, Int32, UInt64));
        }
        let input = crate::kernel::test_terms::int32_variable(997668);
        parts.push(Part::Atom(input.written_operand_leaf().unwrap()));
        let compound = WrittenCompound::from_parts(parts);
        let exports = KernelTermExport::machine_export_count();
        let (root, work) =
            crate::instrumentation::measure_deterministic_work(|| compound.opened(Int32));
        let mut word = &root;
        for _ in 0..2 * depth {
            let KernelTermNode::MachineCast { operand, .. } = word.node() else {
                panic!("retained cast");
            };
            word = operand;
        }
        assert_eq!(word, &input);
        assert!(!compound.has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 5 * pair[0], "{samples:?}");
    }
}
