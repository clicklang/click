//! Syntax atoms for equality-premise selection. Registry-derived address atoms
//! are collected by the caller, after this syntax-only cache has been released.
use super::*;

thread_local! {
    static ATOMS: std::cell::RefCell<HashMap<u64, PersistentSet<BitvectorEqualityAtomKey>>> = Default::default();
}

pub(in crate::kernel) fn clear_selected_atom_cache() {
    ATOMS.with(|cache| cache.borrow_mut().clear());
}

fn union_atoms(
    left: &PersistentSet<BitvectorEqualityAtomKey>,
    right: &PersistentSet<BitvectorEqualityAtomKey>,
) -> Option<PersistentSet<BitvectorEqualityAtomKey>> {
    let (large, small) = if left.len() >= right.len() {
        (left, right)
    } else {
        (right, left)
    };
    let mut atoms = large.clone();
    if !large.shares_root_with(small) {
        for atom in small.iter() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            atoms = atoms.with_value(atom.clone());
        }
    }
    Some(atoms)
}

fn syntax_atoms(root: &KernelTerm) -> Option<PersistentSet<BitvectorEqualityAtomKey>> {
    ATOMS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let atoms = match term.node() {
                KernelTermNode::Variable(variable) => PersistentSet::default()
                    .with_value(BitvectorEqualityAtomKey::Variable(*variable)),
                KernelTermNode::MachineLiteral(_) => {
                    let mut atoms = PersistentSet::default();
                    if let Some(atom) = root_atom(MachineOperandView::Shared(term)) {
                        atoms = atoms.with_value(atom);
                    }
                    atoms
                }
                KernelTermNode::ApplicationCount(count) => PersistentSet::default().with_value(
                    BitvectorEqualityAtomKey::PureApplicationCount(count.application.clone()),
                ),
                KernelTermNode::MemoryLoad { .. } => PersistentSet::default()
                    .with_value(root_atom(MachineOperandView::Shared(term)).expect("read atom")),
                // Native conversions are opaque. Fold children are collected
                // below with one query-local seen set.
                KernelTermNode::ThreadHandle(_)
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::BoolCast { .. }
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => PersistentSet::default(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((operand, false));
                        continue;
                    }
                    cache[&operand.id()].clone()
                }
                KernelTermNode::MachineBinary {
                    arguments: [left, right],
                    ..
                }
                | KernelTermNode::If {
                    arguments: [_, left, right],
                } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((right, false));
                        pending.push((left, false));
                        continue;
                    }
                    union_atoms(&cache[&left.id()], &cache[&right.id()])?
                }
                KernelTermNode::MachineWordCall { arguments, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.extend(arguments.iter().rev().map(|child| (child, false)));
                        continue;
                    }
                    arguments
                        .iter()
                        .try_fold(PersistentSet::default(), |atoms, child| {
                            union_atoms(&atoms, &cache[&child.id()])
                        })?
                }
                _ => unreachable!("shared machine observation fragment"),
            };
            cache.insert(term.id(), atoms);
        }
        Some(cache[&root.id()].clone())
    })
}

pub(super) fn collect(
    machine: &SharedMachineIntegerTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
) {
    collect_in(machine, atoms, &mut BTreeSet::new(), false);
}

pub(super) fn collect_predicate_word(
    root: &KernelTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
) {
    let mut pending = Vec::new();
    collect_predicate_root(root, atoms, seen, &mut pending);
    collect_pending(pending, atoms, seen);
}

fn collect_pending(
    mut pending: Vec<KernelTerm>,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
) {
    while let Some(child) = pending.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        collect_predicate_root(&child, atoms, seen, &mut pending);
    }
}

fn collect_predicate_root(
    root: &KernelTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
    pending: &mut Vec<KernelTerm>,
) {
    if !seen.insert(root.id()) {
        return;
    }
    if FloatOperandView::from_shared(root).is_some() {
        collect_float_root(root, atoms, seen, pending);
        return;
    }
    if matches!(
        root.node(),
        KernelTermNode::WrittenMachine(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::ImportedScalar(_)
    ) {
        collect_word_input(root, atoms, seen, pending);
        return;
    }
    let Some(written) = syntax_atoms(root) else {
        return;
    };
    for atom in written.iter() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        atoms.insert(atom.clone());
        if let BitvectorEqualityAtomKey::Variable(variable) = atom {
            collect_load_address_atoms(*variable, atoms, 0);
        }
    }
    if let Some(leaves) = crate::kernel::shared_machine_conversion_leaves(root, || {
        !crate::instrumentation::deadline_exceeded_with_work(1)
    }) {
        for (_, leaf) in leaves.iter() {
            match leaf.node() {
                KernelTermNode::If {
                    arguments: [guard, ..],
                } => {
                    collect_condition_atoms(BooleanOperandView::Shared(guard), atoms, seen);
                }
                KernelTermNode::BoolCast { operand, .. } => {
                    collect_condition_atoms(BooleanOperandView::Shared(operand), atoms, seen);
                }
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::ApplicationCount(_) => {}
                KernelTermNode::FloatConvert { operand, .. } => pending.push(operand.clone()),
                // A machine match contributes its arm bodies. Its scrutinee
                // and the arm declarations are outside the selected syntax.
                KernelTermNode::Match(matched) => {
                    for body in matched.arguments[1..].iter().rev() {
                        if crate::instrumentation::deadline_exceeded_with_work(1) {
                            return;
                        }
                        pending.push(body.clone());
                    }
                }
                KernelTermNode::Fold(fold) => {
                    pending.extend(fold.arguments.iter().rev().cloned());
                }
                KernelTermNode::IntegerAddress { address, .. } => {
                    collect_pointer_bitvector_atoms(
                        address.written().expect("address observation"),
                        atoms,
                    );
                }
                KernelTermNode::Call { name, .. } => {
                    atoms.insert(machine_call_atom(name, leaf));
                }
                KernelTermNode::WrittenMachine(_)
                | KernelTermNode::MachineObservationInput { .. } => {
                    collect_word_input(leaf, atoms, seen, pending);
                }
                _ => unreachable!("machine conversion leaf"),
            }
        }
    }
    let Some(reads) = crate::kernel::shared_machine_read_leaves(root, || {
        !crate::instrumentation::deadline_exceeded_with_work(1)
    }) else {
        return;
    };
    for (_, read) in reads.iter() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        let (_, address, _) = MachineOperandView::Shared(read)
            .read()
            .expect("selected read");
        collect_pointer_bitvector_atoms(address, atoms);
    }
}

fn collect_word_input(
    root: &KernelTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
    pending: &mut Vec<KernelTerm>,
) {
    let slot = if let KernelTermNode::MachineObservationInput { observation, .. } = root.node() {
        let Some(slot) = observation.written_slot() else {
            pending.push(observation.producer().clone());
            return;
        };
        slot
    } else if let Some((_, slots)) = root.node().written_word_slots() {
        return collect_slots(slots, atoms, seen, pending);
    } else if let Some(slot) = root.node().written_word_slot() {
        slot
    } else {
        unreachable!("retained word input")
    };
    collect_slots(std::slice::from_ref(slot), atoms, seen, pending);
}

/// A written word call exposes its unsized arguments. A mixed call is an
/// atom, so retain its argument identities without visiting their interiors.
fn collect_slots(
    slots: &[WrittenWordSlot],
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
    pending: &mut Vec<KernelTerm>,
) {
    use crate::kernel::{
        WrittenCompoundPart as Part, WrittenMachineLeaf as Leaf, WrittenWordSlot as Slot,
    };
    let atom = |leaf, atoms: &mut BTreeSet<_>| match leaf {
        Leaf::Variable(variable) => {
            atoms.insert(bitvector_variable_atom_key(&variable));
            collect_load_address_atoms(variable, atoms, 0);
        }
        Leaf::Literal(MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits) => {
            atoms.insert(BitvectorEqualityAtomKey::Constant(bits as u32));
        }
        Leaf::Literal(..) | Leaf::ThreadHandle(_) => {}
    };
    let mut inputs: Vec<_> = slots.iter().rev().collect();
    while let Some(slot) = inputs.pop() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        match slot {
            Slot::Leaf(leaf, _) => atom(leaf.leaf(), atoms),
            Slot::Produced(producer) => pending.push(producer.operand_root().clone()),
            Slot::Float(root) => pending.push(root.clone()),
            Slot::Read(read, _) => {
                let (point, address, kind) = read.written_read_parts();
                atoms.insert(bitvector_read_atom_key(point, address, kind));
                collect_pointer_bitvector_atoms(address, atoms);
            }
            Slot::Address(address, ..) => collect_pointer_bitvector_atoms(address, atoms),
            Slot::BoolCast(_, guard, _) => {
                collect_condition_atoms(guard.producer_view(), atoms, seen)
            }
            Slot::IntegerConversion(..) => {}
            Slot::Call(call) => inputs.extend(call.parts().1.iter().rev()),
            Slot::MixedCall(call) => {
                let (name, arguments) = call.parts();
                atoms.insert(BitvectorEqualityAtomKey::ClickFunctionApplication {
                    name: name.into(),
                    identity: SharedPureApplication::identity_for_written_slots(name, arguments),
                });
            }
            Slot::Compound(compound) => {
                // Parts are stored in prefix order. The list already includes
                // every fold input and match body, but no match declarations.
                for part in compound.parts() {
                    if crate::instrumentation::deadline_exceeded_with_work(1) {
                        return;
                    }
                    match part {
                        Part::Choice(guard) => {
                            collect_condition_atoms(guard.producer_view(), atoms, seen)
                        }
                        Part::Atom(leaf) => atom(leaf.leaf(), atoms),
                        Part::Leaf(slot) => inputs.push(slot),
                        Part::Cast(..) | Part::Fold(..) | Part::Match(..) => {}
                    }
                }
            }
        }
    }
}

/// Float predicates expose arithmetic, conversion sources, the guard and both
/// arms. A Click call contributes only the key of the call itself.
fn collect_float_root(
    root: &KernelTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<u64>,
    pending: &mut Vec<KernelTerm>,
) {
    use KernelTermNode as Node;
    match root.node() {
        Node::Variable(variable) => {
            atoms.insert(bitvector_variable_atom_key(variable));
            collect_load_address_atoms(*variable, atoms, 0);
        }
        Node::FloatLiteral { carrier, bits } => {
            if matches!(
                carrier,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            ) {
                atoms.insert(BitvectorEqualityAtomKey::Constant(*bits as u32));
            }
        }
        Node::FloatRead(_) => {
            let (point, address, kind) = root.float_read_parts().expect("float read");
            atoms.insert(bitvector_read_atom_key(point, address, kind));
            collect_pointer_bitvector_atoms(address, atoms);
        }
        Node::FloatNegate { operand } | Node::FloatConvert { operand, .. } => {
            pending.push(operand.clone());
        }
        Node::FloatBinary { arguments, .. } => pending.extend(arguments.iter().rev().cloned()),
        Node::If {
            arguments: [guard, yes, no],
        } => {
            collect_condition_atoms(BooleanOperandView::Shared(guard), atoms, seen);
            pending.extend([no.clone(), yes.clone()]);
        }
        Node::Match(matched) => {
            for body in matched.arguments[1..].iter().rev() {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return;
                }
                pending.push(body.clone());
            }
        }
        Node::FloatCall(call) => {
            let arguments = call
                .arguments
                .iter()
                .zip(call.shared_machine_arguments.iter().map(Option::as_ref));
            atoms.insert(BitvectorEqualityAtomKey::ClickFunctionApplication {
                name: call.name.clone(),
                identity: SharedPureApplication::identity_for_argument_roots(&call.name, arguments)
                    .expect("typed float call arguments"),
            });
        }
        Node::ImportedScalar(_) => collect_word_input(root, atoms, seen, pending),
        Node::ObservedArgument(_) | Node::CallArgument(_) | Node::NativeDescriptor(_) => {
            pending.push(
                FloatOperandView::argument_root(root)
                    .expect("retained float argument")
                    .clone(),
            );
        }
        _ => unreachable!("float predicate operand"),
    }
}

fn collect_in(
    machine: &SharedMachineIntegerTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<(u64, bool)>,
    inside_fold: bool,
) {
    let Some(root) = machine.shared_operand() else {
        let mut visited = BTreeSet::new();
        if let Some(slot) = machine.written_slot() {
            let mut pending = Vec::new();
            collect_slots(
                std::slice::from_ref(slot),
                atoms,
                &mut visited,
                &mut pending,
            );
            collect_pending(pending, atoms, &mut visited);
        } else {
            collect_predicate_word(machine.producer(), atoms, &mut visited);
        }
        return;
    };
    if !seen.insert((root.id(), inside_fold)) {
        return;
    }
    let Some(written) = syntax_atoms(root) else {
        return;
    };
    for atom in written.iter() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        atoms.insert(atom.clone());
        if let BitvectorEqualityAtomKey::Variable(variable) = atom {
            collect_load_address_atoms(*variable, atoms, 0);
        }
    }
    if let Some(leaves) = crate::kernel::shared_machine_conversion_leaves(root, || {
        !crate::instrumentation::deadline_exceeded_with_work(1)
    }) {
        for (_, leaf) in leaves.iter() {
            // The conversion-leaf walk represents a conditional guard as a
            // Boolean cast and visits both machine arms independently.
            if let KernelTermNode::BoolCast { operand, .. } = leaf.node() {
                collect_condition_bitvector_atoms(BooleanOperandView::Shared(operand), atoms);
                continue;
            }
            if matches!(leaf.node(), KernelTermNode::IntegerToMachine { .. }) {
                // Equality selection treats a mathematical conversion as opaque.
                continue;
            }
            if let KernelTermNode::Fold(fold) = leaf.node() {
                for child in &fold.arguments {
                    let child = MachineOperandView::Shared(child).retain(MachineIntegerType::Int32);
                    collect_in(&child, atoms, seen, true);
                }
            }
            if let KernelTermNode::Match(matched) = leaf.node() {
                for child in &matched.arguments[1..] {
                    let child = MachineOperandView::Shared(child).retain(machine.ty());
                    collect_in(&child, atoms, seen, true);
                }
            }
            if inside_fold && let KernelTermNode::FloatConvert { operand, .. } = leaf.node() {
                collect_predicate_word(operand, atoms, &mut BTreeSet::new());
            }
            if inside_fold {
                // Native folds visited these children before migration.
                // Preserve their opaque atoms and dependency rules here.
                collect_fold_conversion_leaf_atoms(leaf, atoms);
            }
        }
    }
    let Some(reads) = crate::kernel::shared_machine_read_leaves(root, || {
        !crate::instrumentation::deadline_exceeded_with_work(1)
    }) else {
        return;
    };
    for (_, read) in reads.iter() {
        if crate::instrumentation::deadline_exceeded_with_work(1) {
            return;
        }
        let (_, address, _) = MachineOperandView::Shared(read)
            .read()
            .expect("selected read");
        collect_pointer_bitvector_atoms(address, atoms);
    }
}

/// Root-only atom selection for bounded registered-address inspection.
/// A conversion leaf inside a fold body, read from its own node: a slice
/// count or typed call is its own atom, an address observation contributes
/// its address atoms, and a retained input keeps its payload's atoms.
fn collect_fold_conversion_leaf_atoms(
    leaf: &KernelTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
) {
    match leaf.node() {
        KernelTermNode::ApplicationCount(count) => {
            atoms.insert(BitvectorEqualityAtomKey::PureApplicationCount(
                count.application.clone(),
            ));
        }
        KernelTermNode::IntegerAddress { address, .. } => {
            collect_pointer_bitvector_atoms(address.written().expect("address observation"), atoms)
        }
        KernelTermNode::Call { name, .. } if matches!(leaf.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some()) =>
        {
            atoms.insert(machine_call_atom(name, leaf));
        }
        KernelTermNode::WrittenMachine(_) | KernelTermNode::MachineObservationInput { .. } => {
            collect_predicate_word(leaf, atoms, &mut BTreeSet::new());
        }
        _ => {}
    }
}

pub(super) fn root_atom(operand: MachineOperandView<'_>) -> Option<BitvectorEqualityAtomKey> {
    match operand {
        MachineOperandView::Old(term) => bitvector_equality_atom_key(term),
        MachineOperandView::Shared(root) => match root.node() {
            KernelTermNode::ApplicationCount(count) => Some(
                BitvectorEqualityAtomKey::PureApplicationCount(count.application.clone()),
            ),
            KernelTermNode::Variable(variable) => {
                Some(BitvectorEqualityAtomKey::Variable(*variable))
            }
            KernelTermNode::MachineLiteral(_) => operand
                .written_word32()
                .map(BitvectorEqualityAtomKey::Constant),
            KernelTermNode::MemoryLoad { .. } => {
                let (point, address, kind) =
                    root.written_read_descriptor().expect("read descriptor");
                Some(bitvector_read_atom_key(point, &address, kind))
            }
            _ => None,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{
        binary, click_call, int32_fold_node, int32_literal, int32_var, integer_observation,
        integer_to_machine, machine_arithmetic, machine_if, read_root, root_condition, scale_int32,
        shared_machine, uint32_literal, uint64_literal, uint64_var,
    };

    /// The atoms of a golden set that have no fixed spelling: the literal
    /// and variable atoms, then the number of pointer-read sources and of
    /// load-band variables, then the called names.
    fn summary(
        atoms: &BTreeSet<BitvectorEqualityAtomKey>,
    ) -> (
        BTreeSet<BitvectorEqualityAtomKey>,
        usize,
        usize,
        Vec<String>,
    ) {
        let (mut plain, mut reads, mut loads, mut calls) = (BTreeSet::new(), 0, 0, Vec::new());
        for atom in atoms {
            match atom {
                BitvectorEqualityAtomKey::PointerReadSource(_) => reads += 1,
                BitvectorEqualityAtomKey::Variable(variable) if variable.0 >= 1 << 40 => loads += 1,
                BitvectorEqualityAtomKey::ClickFunctionApplication { name, .. } => {
                    calls.push(name.clone())
                }
                other => {
                    plain.insert(other.clone());
                }
            }
        }
        (plain, reads, loads, calls)
    }

    #[test]
    fn selected_read_atoms_match_native_keys_without_opening_the_leaf() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let point = ProgramPoint::at(&memory);
        let address = Address::symbolic(Variable(1_005_436));
        for (format, kind) in [
            (MachineIntegerType::Int64, LoadKind::Bits64),
            (MachineIntegerType::Int32, LoadKind::Int32),
        ] {
            let term = read_root(format, point.clone(), address.clone(), kind);
            assert!(!term.has_cached_machine_leaf());
            let expected = root_atom(MachineOperandView::Shared(&term)).unwrap();
            assert!(matches!(
                expected,
                BitvectorEqualityAtomKey::MemoryLoad { memory: source, .. }
                    if source == memory.arena_id()
            ));
            let atoms = syntax_atoms(&term).expect("read atoms");
            assert_eq!(atoms.iter().collect::<Vec<_>>(), vec![&expected]);
            assert!(!term.has_cached_machine_leaf());
        }
    }

    #[test]
    fn machine_predicate_atoms_follow_the_guard_and_both_written_arms() {
        use crate::kernel::{KernelTermExport, MachineCastSpelling, ProgramPoint};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let guard_name = Variable(1_005_433);
        let arm_name = Variable(1_005_434);
        let read_address = Address::symbolic(Variable(1_005_435));
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let read = KernelTerm::scalar_read_descriptor(
            format,
            &ProgramPoint::at(&memory),
            &read_address,
            LoadKind::Int32,
        )
        .unwrap();
        let guard =
            root_condition::int32_equal(int32_var(guard_name), int32_literal(0)).kernel_operand();
        let yes =
            KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, format, format, read);
        let no_guard =
            root_condition::int32_equal(int32_var(arm_name), int32_literal(7)).kernel_operand();
        let no = KernelTerm::bool_cast(format, no_guard).unwrap();
        let choice = KernelTerm::machine_if_shared(format, [guard, yes, no]);
        let comparison = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&choice),
                MachineOperandView::Shared(&int32_literal(9)),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut indexed = BTreeSet::new();
        collect_equality_atoms(&comparison, &mut indexed);
        let mut queried = BTreeSet::new();
        collect_condition_bitvector_atoms(comparison.producer_view(), &mut queried);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(indexed, queried);
        for required in [guard_name, arm_name, Variable(1_005_435)] {
            assert!(queried.contains(&BitvectorEqualityAtomKey::Variable(required)));
        }
        assert!(queried.iter().any(|atom| matches!(atom,
            BitvectorEqualityAtomKey::MemoryLoad { memory: source, .. } if *source == memory.arena_id()
        )));
        assert!(queried.contains(&BitvectorEqualityAtomKey::Constant(9)));
    }

    #[test]
    fn condition_selection_keeps_only_visible_machine_atoms() {
        let _session = VerificationSession::enter();
        let visible = Variable(1005401);
        let hidden = Variable(1005402);
        let call = KernelTerm::fixture_call(
            KernelType::Bool,
            "hidden_atom".into(),
            vec![KernelTerm::variable(
                KernelType::Program(ProgramType::Int32),
                hidden,
            )],
        );
        let comparison =
            root_condition::int32_equal(int32_var(visible), int32_literal(0)).kernel_operand();
        let root = KernelTerm::boolean_equal_raw([call.clone(), comparison]);
        let fact =
            Proposition::ConditionIs(StoredConditionTerm::from_root(root.clone()).unwrap(), true);
        let mut atoms = BTreeSet::new();
        collect_proposition_bitvector_atoms(&fact, &mut atoms);
        assert!(atoms.contains(&BitvectorEqualityAtomKey::Variable(visible)));
        assert!(!atoms.contains(&BitvectorEqualityAtomKey::Variable(hidden)));
    }

    #[test]
    fn integer_comparisons_select_word_atoms_without_exporting_the_predicate() {
        let _session = VerificationSession::enter();
        let variable = Variable(1005410);
        let observed = integer_observation(MachineIntegerType::Int32, int32_var(variable)).unwrap();
        for operator in [
            IntegerComparisonOperator::Equal,
            IntegerComparisonOperator::NotEqual,
            IntegerComparisonOperator::LessThan,
        ] {
            let comparison =
                operator.written(observed.clone().into(), IntegerTerm::constant_i64(7).into());
            let mut index_atoms = BTreeSet::new();
            collect_equality_atoms(&comparison, &mut index_atoms);
            let key = BitvectorEqualityAtomKey::Variable(variable);
            assert_eq!(
                index_atoms.contains(&key),
                operator == IntegerComparisonOperator::Equal
            );
            let mut query_atoms = BTreeSet::new();
            collect_condition_bitvector_atoms(comparison.producer_view(), &mut query_atoms);
            assert!(query_atoms.contains(&key));
        }
    }

    #[test]
    fn written_predicates_expose_word_slots_but_keep_mixed_calls_opaque() {
        let _session = VerificationSession::enter();
        let (x, y) = (Variable(1005411), Variable(1005412));
        let format = MachineIntegerType::Int32;
        let words =
            test_terms::nested_word_call(format, "f", "g", [int32_var(x), int32_literal(7)]);
        let observation = test_terms::selected_word_call(format, &words);
        let args = vec![PureFunctionArgument::Value(test_terms::int32_value(
            int32_var(y),
        ))];
        let call = test_terms::written_mixed_call(
            format,
            "hidden",
            args.clone(),
            DeclaredResultType::int32(),
        );
        let predicate =
            root_condition::written_comparison(format, CompareRelation::Equal, [&words, &call]);
        let visible = BTreeSet::from([
            BitvectorEqualityAtomKey::Variable(x),
            BitvectorEqualityAtomKey::Constant(7),
        ]);
        let exports = KernelTermExport::machine_export_count();
        let mut selected = BTreeSet::new();
        collect(&observation, &mut selected);
        assert_eq!(selected, visible);
        let mut atoms = BTreeSet::new();
        collect_condition_bitvector_atoms(predicate.producer_view(), &mut atoms);
        let mut expected = visible;
        expected.insert(click_function_atom_key("hidden", &args));
        assert_eq!(atoms, expected);
        let mut indexed = BTreeSet::new();
        collect_equality_atoms(&predicate, &mut indexed);
        assert_eq!(indexed, expected);
        assert!(!words.node().written_call_has_native_output());
        assert!(
            !call
                .node()
                .written_word_mixed_call()
                .unwrap()
                .has_native_output()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn float_predicate_atoms_visit_visible_inputs_and_keep_call_arguments_opaque() {
        let _session = VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let [flag, source, hidden, base] = [1005401, 1005402, 1005403, 1005404].map(Variable);
            let ty = format.program_type();
            let cast = KernelTerm::numeric_float_convert(ty, ProgramType::Int32, int32_var(source))
                .unwrap();
            let address = Address::symbolic(base);
            let point = ProgramPoint::of_memory(&SymbolicMemory::new());
            let read = KernelTerm::float_read(format, point, address.shared().clone());
            let sum = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [read.clone(), cast.clone()],
            )
            .unwrap();
            let call =
                KernelTerm::float_call(format, "opaque".into(), vec![(int32_var(hidden), None)]);
            let guard = root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                [&int32_var(flag), &int32_literal(8)],
            );
            let value = KernelTerm::conditional_raw(
                KernelType::Program(ty),
                [guard.kernel_operand(), sum.clone(), call.clone()],
            );
            let predicate =
                KernelTerm::float_classify(format, FloatClassification::Finite, value.clone())
                    .unwrap();
            let exports = (
                KernelTermExport::float_export_count(),
                KernelTermExport::machine_export_count(),
            );
            let mut atoms = BTreeSet::new();
            collect_condition_bitvector_atoms(BooleanOperandView::Shared(&predicate), &mut atoms);
            for variable in [flag, source, base] {
                assert!(atoms.contains(&BitvectorEqualityAtomKey::Variable(variable)));
            }
            let (point, address, kind) = read.float_read_parts().unwrap();
            assert!(atoms.contains(&bitvector_read_atom_key(point, address, kind)));
            assert!(atoms.contains(&BitvectorEqualityAtomKey::Constant(8)));
            assert_eq!(summary(&atoms).3, ["opaque"]);
            assert!(!atoms.contains(&BitvectorEqualityAtomKey::Variable(hidden)));
            assert_eq!(
                (
                    KernelTermExport::float_export_count(),
                    KernelTermExport::machine_export_count()
                ),
                exports
            );
            for root in [&read, &sum, &cast, &call, &value] {
                assert!(!root.has_cached_machine_leaf());
            }
        }
    }

    #[test]
    fn float_call_atoms_use_the_selected_carrier_and_keep_array_arguments_cold() {
        use crate::kernel::{KernelTermExport, Pointer};
        let _session = crate::kernel::VerificationSession::enter();
        let variable = Variable(1005415);
        let pointer = Pointer::new(
            Address::symbolic(Variable(1005416)),
            ProgramType::Int32Pointer,
        );
        let root = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let array = KernelTerm::shared_array_reference(None, root.clone(), ProgramType::Int32);
        let expected = click_function_atom_key(
            "from_array",
            &[
                PureFunctionArgument::Value(test_terms::int32_value(int32_var(variable))),
                PureFunctionArgument::ArrayRef {
                    point: None,
                    pointer: ProgramValue::Pointer(pointer),
                    element_type: ProgramType::Int32,
                },
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let value = KernelTerm::variable(KernelType::Program(ty.program_type()), variable);
            let carrier = SharedMachineIntegerTerm::from_shared(ty, value.clone()).unwrap();
            let call = KernelTerm::float_call(
                KernelFloatType::Float32,
                "from_array".into(),
                vec![(value, Some(carrier)), (array.clone(), None)],
            );
            let mut atoms = BTreeSet::new();
            collect_float_root(&call, &mut atoms, &mut BTreeSet::new(), &mut Vec::new());
            assert_eq!(atoms.len(), 1);
            assert_eq!(atoms.contains(&expected), ty == MachineIntegerType::Int32);
        }
        assert!(!root.has_cached_native_argument() && !array.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_float_conversion_preserves_opaque_atom_policy() {
        let _session = VerificationSession::enter();
        let source =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(1005399));
        let root =
            KernelTerm::numeric_float_convert(ProgramType::Int32, ProgramType::Float32, source)
                .unwrap();
        let common =
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap();
        let mut actual = BTreeSet::new();
        collect(&common, &mut actual);
        assert!(actual.is_empty());
    }

    #[test]
    fn shared_match_atom_selection_keeps_native_conditional_guards() {
        let _session = VerificationSession::enter();
        let mut import = KernelTermImport::default();
        let scrutinee = import.algebraic(&crate::kernel::KernelMatch::test_scrutinee(vec![]));
        let body = machine_if(
            &root_condition::int32_equal(
                int32_var(Variable(1005397)),
                int32_var(Variable(1005398)),
            ),
            int32_literal(1),
            int32_literal(0),
        );
        let arm = crate::kernel::KernelMatchArm::import(
            &mut import,
            "Arm",
            &[],
            body,
            &Default::default(),
        );
        let root = crate::kernel::KernelMatch::new(
            KernelType::Program(ProgramType::Int32),
            scrutinee,
            vec![arm],
        )
        .unwrap()
        .into_term();
        let expected = BTreeSet::from([
            BitvectorEqualityAtomKey::Constant(0),
            BitvectorEqualityAtomKey::Constant(1),
            BitvectorEqualityAtomKey::Variable(Variable(1005397)),
            BitvectorEqualityAtomKey::Variable(Variable(1005398)),
        ]);
        let exports = KernelTermExport::machine_export_count();
        let matches = crate::kernel::KernelMatch::scalar_output_count();
        let mut selected = BTreeSet::new();
        collect_predicate_word(&root, &mut selected, &mut BTreeSet::new());
        assert_eq!(selected, expected);
        assert_eq!(crate::kernel::KernelMatch::scalar_output_count(), matches);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let common =
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap();
        let mut actual = BTreeSet::new();
        collect(&common, &mut actual);
        assert_eq!(actual, expected);
        assert!(actual.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005397))));
    }

    #[test]
    fn shared_fold_atom_selection_keeps_call_bodies_opaque() {
        use crate::kernel::KernelTermExport;
        let _session = VerificationSession::enter();
        let root = int32_fold_node(
            int32_literal(0),
            int32_var(Variable(1005390)),
            int32_literal(0),
            Variable(1005391),
            Variable(1005392),
            click_call(
                "opaque_body",
                vec![PureFunctionArgument::Value(
                    crate::kernel::test_terms::int32_variable_value(1005393),
                )],
                crate::kernel::DeclaredResultType::int32(),
            ),
        );
        let expected = BTreeSet::from([
            BitvectorEqualityAtomKey::Constant(0),
            BitvectorEqualityAtomKey::Variable(Variable(1005390)),
        ]);
        let mut selected = BTreeSet::new();
        collect_predicate_word(&root, &mut selected, &mut BTreeSet::new());
        assert_eq!(
            summary(&selected),
            (expected.clone(), 0, 0, vec!["opaque_body".to_owned()])
        );
        let value = SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        let before = KernelTermExport::machine_export_count();
        let mut actual = BTreeSet::new();
        collect(&value, &mut actual);
        assert_eq!(
            summary(&actual),
            (expected, 0, 0, vec!["opaque_body".to_owned()])
        );
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn fold_conversion_leaves_are_read_from_their_own_nodes() {
        use crate::kernel::{
            AddressObjectClass, KernelFold, KernelFoldIndex, KernelTermExport, KernelTermImport,
            MachineCastSpelling, SharedPureApplication,
        };
        let _session = VerificationSession::enter();
        let int32 = MachineIntegerType::Int32;
        let pointer = Address::symbolic(Variable(1005395))
            .with_offset(scale_int32(int32_var(Variable(1005396)), 4));
        let address = KernelTerm::numeric_address_term(
            MachineIntegerType::UInt64,
            &pointer,
            AddressObjectClass::NONE,
        );
        let application = SharedPureApplication::intern_fixture(
            "opaque_body".into(),
            vec![PureFunctionArgument::Value(ProgramValue::int32_variable(
                Variable(1005397),
            ))],
        );
        let mut import = KernelTermImport::default();
        let call = import.machine_call(int32, &application);
        let body = KernelTerm::machine_binary_shared(
            int32,
            MachineBinaryOp::Add,
            [
                KernelTerm::machine_cast_shared(
                    MachineCastSpelling::Generic,
                    MachineIntegerType::UInt64,
                    int32,
                    address.clone(),
                ),
                call.clone(),
            ],
        );
        let zero = int32_literal(0);
        let end = int32_var(Variable(1005398));
        let root = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(1005399),
            Variable(1005400),
            [zero.clone(), end, zero, body],
        )
        .unwrap()
        .into_term();
        assert!(matches!(call.node(), KernelTermNode::Call { .. }));
        let expected = BTreeSet::from([
            BitvectorEqualityAtomKey::Constant(0),
            BitvectorEqualityAtomKey::Variable(Variable(1005395)),
            BitvectorEqualityAtomKey::Variable(Variable(1005396)),
            BitvectorEqualityAtomKey::Variable(Variable(1005398)),
        ]);
        let value = SharedMachineIntegerTerm::from_shared(int32, root).unwrap();
        let before = KernelTermExport::machine_export_count();
        let mut actual = BTreeSet::new();
        collect(&value, &mut actual);
        assert_eq!(
            summary(&actual),
            (expected, 1, 0, vec!["opaque_body".to_owned()])
        );
        assert!(actual.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005396))));
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(!address.has_cached_machine_leaf());
        assert!(!call.has_cached_machine_leaf());
    }

    #[test]
    fn guarded_call_atoms_share_the_selected_identity_and_keep_argument_widths() {
        let _session = VerificationSession::enter();
        let name = "guarded_call_atom";
        let id = Variable(1005413);
        let application = crate::kernel::SharedPureApplication::intern_carried(
            name.into(),
            vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_value(int32_var(id)),
            )],
            DeclaredResultType::int32(),
        );
        let source = crate::kernel::KernelTermImport::click_call_root(
            crate::kernel::MachineIntegerType::Int32,
            &application,
        );
        let [signed, unsigned] = [ProgramType::Int32, ProgramType::UInt32].map(|ty| {
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                name.into(),
                vec![KernelTerm::variable(KernelType::Program(ty), id)],
            )
        });
        let exports = KernelTermExport::machine_export_count();
        let key =
            |root| guarded_implication_operand_atom(MachineOperandView::Shared(root)).unwrap();
        assert_eq!(key(&source), key(&signed));
        assert_ne!(key(&source), key(&unsigned));
        assert!(
            !source
                .captured_machine_application()
                .unwrap()
                .has_native_call_output()
        );
        assert!(!signed.has_exported_machine_leaf() && !unsigned.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn ordinary_shared_atom_selection_does_not_adopt_fold_leaf_rules() {
        let _session = VerificationSession::enter();
        let arguments = vec![PureFunctionArgument::Value(
            crate::kernel::test_terms::int32_variable_value(1005394),
        )];
        let call_atom = click_function_atom_key("ordinary_opaque_call", &arguments);
        let call = click_call(
            "ordinary_opaque_call",
            arguments,
            crate::kernel::DeclaredResultType::int32(),
        );
        let native = binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            call,
            int32_literal(1),
        );
        let machine = shared_machine(MachineIntegerType::Int32, native);
        assert!(machine.shared_operand().is_some());
        let mut atoms = BTreeSet::new();
        collect(&machine, &mut atoms);
        assert!(!atoms.contains(&call_atom));
        assert_eq!(
            atoms,
            BTreeSet::from([BitvectorEqualityAtomKey::Constant(1)])
        );
    }

    #[test]
    fn selected_shared_atoms_preserve_literal_conversion_and_load_rules() {
        let _session = VerificationSession::enter();
        let pointer = Address::new(
            AddressBase::Symbolic(Variable(1005300)),
            scale_int32(int32_var(Variable(1005301)), 4),
        );
        let memory = intern_memory(SymbolicMemory::new());
        let load = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            LoadKind::Int32,
        );
        let conversion = integer_to_machine(
            MachineIntegerType::Int32,
            IntegerTerm::Machine(shared_machine(
                MachineIntegerType::Int32,
                int32_var(Variable(1005302)),
            )),
        );
        // The registered load is its structural read, as importing its
        // variable spelled it.
        let (load_point, load_pointer) =
            crate::kernel::registered_load_point_for_variable(&load).expect("registered load");
        let read = crate::kernel::test_terms::read_word(load_point, load_pointer, LoadKind::Int32);
        let read_atom = root_atom(MachineOperandView::Shared(&read)).expect("read atom");
        let native = binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            read,
            binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Multiply,
                conversion,
                uint32_literal(7),
            ),
        );
        let machine = shared_machine(MachineIntegerType::Int32, native);
        assert!(machine.shared_operand().is_some());
        let expected = BTreeSet::from([
            BitvectorEqualityAtomKey::Constant(7),
            BitvectorEqualityAtomKey::Variable(Variable(1005300)),
            BitvectorEqualityAtomKey::Variable(Variable(1005301)),
            read_atom,
        ]);
        let exports = KernelTermExport::machine_export_count();
        let mut found = BTreeSet::new();
        collect(&machine, &mut found);
        assert_eq!(summary(&found), (expected, 1, 0, Vec::new()));
        assert!(found.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005301))));
        assert!(found.contains(&BitvectorEqualityAtomKey::Constant(7)));
        assert!(!found.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005302))));
        let wide = shared_machine(
            MachineIntegerType::UInt64,
            machine_arithmetic(
                MachineIntegerType::UInt64,
                MachineBinaryOp::Add,
                uint64_var(Variable(1005303)),
                uint64_literal(7),
            ),
        );
        let mut wide_atoms = BTreeSet::new();
        collect(&wide, &mut wide_atoms);
        assert_eq!(
            wide_atoms,
            BTreeSet::from([BitvectorEqualityAtomKey::Variable(Variable(1005303))])
        );
        // Structural reads own their addresses independently of the registry.
        crate::kernel::eval::clear_load_variable_registry();
        let mut restored = BTreeSet::new();
        collect(&machine, &mut restored);
        assert_eq!(restored, found);
        assert!(!restored.contains(&BitvectorEqualityAtomKey::Variable(load)));
        assert!(restored.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005301))));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../../../scaling_tests/kernel/proof/facts/selected_atoms.rs");
    }
}
