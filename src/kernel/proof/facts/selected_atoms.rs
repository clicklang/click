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
                | KernelTermNode::MachineIf {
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
    if !seen.insert(root.id()) {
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
                KernelTermNode::MachineIf {
                    arguments: [guard, ..],
                } => {
                    collect_condition_atoms(BooleanOperandView::Shared(guard), atoms, seen);
                }
                KernelTermNode::BoolCast { operand, .. } => {
                    collect_condition_atoms(BooleanOperandView::Shared(operand), atoms, seen);
                }
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::ApplicationCount(_) => {}
                _ => {
                    collect_bitvector_atoms(
                        &MachineOperandView::Shared(leaf).written_predicate_operand(),
                        atoms,
                    );
                }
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

fn collect_in(
    machine: &SharedMachineIntegerTerm,
    atoms: &mut BTreeSet<BitvectorEqualityAtomKey>,
    seen: &mut BTreeSet<(u64, bool)>,
    inside_fold: bool,
) {
    let Some(root) = machine.shared_operand() else {
        collect_bitvector_atoms(machine.value(), atoms);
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
            if inside_fold && matches!(leaf.node(), KernelTermNode::FloatConvert { .. }) {
                // Preserve the existing selected fold-body native traversal.
                let native = crate::kernel::KernelTermExport::machine(leaf)
                    .expect("float conversion in machine fold");
                collect_bitvector_atoms(&native, atoms);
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
        KernelTermNode::Call { name, arguments }
            if matches!(leaf.ty(), KernelType::Program(ty)
                if MachineIntegerType::from_program_type(*ty).is_some()) =>
        {
            atoms.insert(click_function_atom_key(
                name,
                &KernelTermExport::default().machine_call_arguments(arguments),
            ));
        }
        _ => {
            if let Some(word) = leaf.retained_machine_input() {
                collect_bitvector_atoms(word, atoms);
            }
        }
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
            let word = OldMachineTerm::read_named(point.clone(), address.clone(), kind);
            let expected = bitvector_equality_atom_key(&word).unwrap();
            let term = KernelTermImport::default().machine(format, &word);
            assert!(!term.has_cached_machine_leaf());
            assert_eq!(
                root_atom(MachineOperandView::Shared(&term)),
                Some(expected.clone())
            );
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
        let mut import = KernelTermImport::default();
        let guard = import.stored_condition(&StoredConditionTerm::int32_equal(
            OldMachineTerm::var(guard_name),
            OldMachineTerm::constant(0),
        ));
        let yes =
            KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, format, format, read);
        let no_guard = import.stored_condition(&StoredConditionTerm::int32_equal(
            OldMachineTerm::var(arm_name),
            OldMachineTerm::constant(7),
        ));
        let no = KernelTerm::bool_cast(format, no_guard).unwrap();
        let choice = KernelTerm::machine_if_shared(format, [guard, yes, no]);
        let comparison = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&choice),
                MachineOperandView::Old(&OldMachineTerm::constant(9)),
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

        let mut written = BTreeSet::new();
        collect_bitvector_atoms(&KernelTermExport::machine(&choice).unwrap(), &mut written);
        collect_bitvector_atoms(&OldMachineTerm::constant(9), &mut written);
        assert_eq!(queried, written);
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
            KernelTermImport::default().stored_condition(&StoredConditionTerm::int32_equal(
                OldMachineTerm::var(visible),
                OldMachineTerm::constant(0),
            ));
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
        let observed =
            IntegerTerm::from_machine(MachineIntegerType::Int32, OldMachineTerm::var(variable))
                .unwrap();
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
    fn retained_float_conversion_preserves_opaque_atom_policy() {
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::opaque_conversion(
            "c_float32_to_int32",
            OldMachineTerm::var(Variable(1005399)),
        );
        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let common =
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap();
        let mut actual = BTreeSet::new();
        collect(&common, &mut actual);
        assert!(actual.is_empty());
    }

    #[test]
    fn shared_match_atom_selection_keeps_native_conditional_guards() {
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::AlgebraicMatch {
            scrutinee: Box::new(crate::kernel::KernelMatch::test_scrutinee(vec![])),
            arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: Default::default(),
                body: OldMachineTerm::If {
                    condition: StoredConditionTerm::int32_equal(
                        OldMachineTerm::var(Variable(1005397)),
                        OldMachineTerm::var(Variable(1005398)),
                    ),
                    then_term: Box::new(OldMachineTerm::constant(1)),
                    else_term: Box::new(OldMachineTerm::constant(0)),
                },
            }],
        };
        let mut expected = BTreeSet::new();
        collect_bitvector_atoms(&native, &mut expected);
        let root =
            crate::kernel::KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let common =
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap();
        let mut actual = BTreeSet::new();
        collect(&common, &mut actual);
        assert_eq!(actual, expected);
        assert!(actual.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005397))));
    }

    #[test]
    fn shared_fold_atom_selection_keeps_call_bodies_opaque() {
        use crate::kernel::{KernelTermExport, KernelTermImport};
        let _session = VerificationSession::enter();
        let native = OldMachineTerm::RangeFold {
            start: Box::new(OldMachineTerm::constant(0)),
            end: Box::new(OldMachineTerm::var(Variable(1005390))),
            initial: Box::new(OldMachineTerm::constant(0)),
            accumulator: Variable(1005391),
            item: Variable(1005392),
            body: Box::new(OldMachineTerm::ClickFunctionApplication {
                name: "opaque_body".into(),
                arguments: vec![PureFunctionArgument::Value(
                    crate::kernel::test_terms::int32_variable_value(1005393),
                )],
                declared: crate::kernel::DeclaredResultType::int32(),
            }),
        };
        let mut expected = BTreeSet::new();
        collect_bitvector_atoms(&native, &mut expected);
        let root = KernelTermImport::default().machine(MachineIntegerType::Int32, &native);
        let value = SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        let before = KernelTermExport::machine_export_count();
        let mut actual = BTreeSet::new();
        collect(&value, &mut actual);
        assert_eq!(actual, expected);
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
        let pointer = Address::symbolic(Variable(1005395)).with_offset(
            crate::kernel::AddressOffset::scale_int32(OldMachineTerm::var(Variable(1005396)), 4),
        );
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
        let zero = import.machine(int32, &OldMachineTerm::constant(0));
        let end = import.machine(int32, &OldMachineTerm::var(Variable(1005398)));
        let root = KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(1005399),
            Variable(1005400),
            [zero.clone(), end, zero, body],
        )
        .unwrap()
        .into_term();
        assert!(matches!(call.node(), KernelTermNode::Call { .. }));
        let mut expected = BTreeSet::new();
        collect_bitvector_atoms(&KernelTermExport::machine(&root).unwrap(), &mut expected);
        let value = SharedMachineIntegerTerm::from_shared(int32, root).unwrap();
        let before = KernelTermExport::machine_export_count();
        let mut actual = BTreeSet::new();
        collect(&value, &mut actual);
        assert_eq!(actual, expected);
        assert!(actual.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005396))));
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(!address.has_cached_machine_leaf());
        assert!(!call.has_cached_machine_leaf());
    }

    #[test]
    fn ordinary_shared_atom_selection_does_not_adopt_fold_leaf_rules() {
        let _session = VerificationSession::enter();
        let call = OldMachineTerm::ClickFunctionApplication {
            name: "ordinary_opaque_call".into(),
            arguments: vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_variable_value(1005394),
            )],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let call_atom = bitvector_equality_atom_key(&call).expect("opaque call atom");
        let native = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            call,
            OldMachineTerm::constant(1),
        );
        let machine = SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, native);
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
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(1005301)), 4),
        );
        let memory = intern_memory(SymbolicMemory::new());
        let load = crate::kernel::eval::load_variable_for_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            LoadKind::Int32,
        );
        let conversion = OldMachineTerm::IntegerToMachine {
            destination: MachineIntegerType::Int32,
            value: IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                MachineIntegerType::Int32,
                OldMachineTerm::var(Variable(1005302)),
            ))
            .into(),
        };
        let native = OldMachineTerm::written_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            OldMachineTerm::var(load),
            OldMachineTerm::written_binary(
                MachineIntegerType::Int32,
                MachineBinaryOp::Multiply,
                conversion,
                OldMachineTerm::uint32_constant(7),
            ),
        );
        let machine = SharedMachineIntegerTerm::intern(MachineIntegerType::Int32, native.clone());
        assert!(machine.shared_operand().is_some());
        let mut expected = BTreeSet::new();
        collect_bitvector_atoms(&native, &mut expected);
        let exports = KernelTermExport::machine_export_count();
        let mut found = BTreeSet::new();
        collect(&machine, &mut found);
        assert_eq!(found, expected);
        assert!(found.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005301))));
        assert!(found.contains(&BitvectorEqualityAtomKey::Constant(7)));
        assert!(!found.contains(&BitvectorEqualityAtomKey::Variable(Variable(1005302))));
        let wide = SharedMachineIntegerTerm::intern(
            MachineIntegerType::UInt64,
            OldMachineTerm::uint64_add(
                OldMachineTerm::var(Variable(1005303)),
                OldMachineTerm::uint64_constant(7),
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
