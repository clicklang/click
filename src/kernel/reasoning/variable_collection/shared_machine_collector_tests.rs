use super::*;
use crate::kernel::{KernelTermExport, KernelTermImport, VerificationSession};

fn shared(value: &OldMachineTerm, format: MachineIntegerType) -> SharedMachineIntegerTerm {
    let root = KernelTermImport::default()
        .machine_arithmetic(format, value)
        .unwrap();
    let machine = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
    assert!(!machine.has_boxed_operand());
    machine
}

#[test]
fn shared_machine_collectors_preserve_carriers_binders_and_loads() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let _session = VerificationSession::enter();
        let machine_variable = Variable(989961);
        let integer_variable = Variable(989962);
        let accumulator = Variable(989963);
        let item = Variable(989964);
        let folded = IntegerTerm::range_fold(
            IntegerRangeFoldIndex::Integer {
                start: IntegerTerm::constant_i64(0).into(),
                end: IntegerTerm::var(integer_variable).into(),
            },
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            IntegerTerm::Add(
                IntegerTerm::var(accumulator).into(),
                IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
                    MachineIntegerType::Int32,
                    OldMachineTerm::var(accumulator),
                ))
                .into(),
            ),
        );
        let converted = OldMachineTerm::IntegerToMachine {
            value: folded.into(),
            destination: format,
        };
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &Address::symbolic(Variable(989965)),
            crate::kernel::LoadKind::Int32,
            4,
        );
        for leaf in [
            converted,
            crate::kernel::eval::registered_load_term_for_variable(&load).unwrap(),
        ] {
            let native = OldMachineTerm::written_binary(
                format,
                MachineBinaryOp::Add,
                OldMachineTerm::var(machine_variable),
                leaf,
            );
            let machine = shared(&native, format);
            let KernelTermNode::MachineBinary { arguments, .. } =
                machine.shared_operand().unwrap().node()
            else {
                panic!("expected the native binary expression")
            };
            let conversion = matches!(arguments[1].node(), KernelTermNode::IntegerToMachine { .. })
                .then(|| arguments[1].clone());
            check_pointer_index_collectors(&native, &machine);
            let observed = IntegerTerm::Machine(machine);
            let exports = KernelTermExport::machine_export_count();
            let mut expected = BTreeSet::new();
            let mut actual = BTreeSet::new();
            collect_bitvector_integer_variables(&native, &mut expected);
            collect_integer_carrier_variables(&observed, &mut actual);
            assert_eq!(actual, expected);
            actual.clear();
            collect_integer_free_variables(&observed, &mut actual);
            assert_eq!(actual, expected);
            actual.clear();
            collect_integer_bound_identities(&observed, &mut actual, &mut SeenTerms::default());
            assert_eq!(actual, expected);
            expected.clear();
            actual.clear();
            collect_bitvector_variables(&native, &mut expected);
            collect_integer_variables(&observed, &mut actual);
            assert_eq!(actual, expected);
            assert!(actual.contains(&machine_variable));
            expected.clear();
            actual.clear();
            collect_bitvector_capture_variables_seen(
                &native,
                &mut expected,
                &mut SeenTerms::default(),
            );
            collect_integer_bitvector_capture_variables(
                &observed,
                &mut actual,
                &mut SeenTerms::default(),
            );
            assert_eq!(actual, expected);
            let (mut expected_i, mut expected_c, mut actual_i, mut actual_c) = Default::default();
            collect_bitvector_binder_variables_seen(
                &native,
                &mut expected_i,
                &mut expected_c,
                &mut SeenTerms::default(),
            );
            collect_integer_binder_variables_seen(
                &observed,
                &mut actual_i,
                &mut actual_c,
                &mut SeenTerms::default(),
            );
            assert_eq!(actual_i, expected_i);
            assert_eq!(actual_c, expected_c);
            assert_eq!(
                collect_integer_scope_summary(&observed, &mut Default::default()).max,
                collect_bitvector_scope_summary(&native, &mut Default::default()).max
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if let Some(conversion) = conversion {
                assert!(
                    !conversion.has_cached_machine_leaf(),
                    "collectors must read the retained Integer operand"
                );
            }
        }
    }
}

#[test]
fn root_cast_capture_and_scope_keep_the_stored_operand() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let variable = Variable(1_006_690);
    for native in [
        OldMachineTerm::IntegerToMachine {
            destination: format,
            value: IntegerTerm::var(variable).into(),
        },
        OldMachineTerm::BoolCast {
            to: format,
            value: StoredConditionTerm::variable(variable),
        },
    ] {
        let word = shared(&native, format);
        let root = word.shared_operand().unwrap();
        let mut expected = BTreeSet::new();
        collect_bitvector_capture_variables_seen(&native, &mut expected, &mut SeenTerms::default());
        let maximum = collect_bitvector_scope_summary(&native, &mut Default::default()).max;
        let exports = KernelTermExport::integer_export_count();
        let mut actual = BTreeSet::new();
        collect_integer_bitvector_capture_variables(
            &IntegerTerm::Machine(word.clone()),
            &mut actual,
            &mut SeenTerms::default(),
        );
        assert_eq!(actual, expected);
        assert_eq!(
            collect_machine_scope_summary(&word, &mut Default::default()).max,
            maximum
        );
        assert_eq!(KernelTermExport::integer_export_count(), exports);
        assert!(!root.has_cached_machine_leaf());
    }
}

#[test]
fn conditional_conversion_capture_and_scope_use_written_operands() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let guard = Variable(990031);
    let machine_variable = Variable(990032);
    let integer_variable = Variable(990033);
    let convert = |value: IntegerTerm| {
        Box::new(OldMachineTerm::IntegerToMachine {
            destination: format,
            value: value.into(),
        })
    };
    let native = OldMachineTerm::If {
        condition: StoredConditionTerm::variable(guard),
        then_term: convert(IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::var(machine_variable),
        ))),
        else_term: convert(IntegerTerm::var(integer_variable)),
    };
    let observed = IntegerTerm::Machine(shared(&native, format));
    let mut expected = BTreeSet::new();
    collect_bitvector_capture_variables_seen(&native, &mut expected, &mut SeenTerms::default());
    assert!(expected.contains(&machine_variable));
    let expected_max = collect_bitvector_scope_summary(&native, &mut Default::default()).max;
    assert_eq!(expected_max, integer_variable.0);
    let machine_exports = KernelTermExport::machine_export_count();
    let integer_exports = KernelTermExport::integer_export_count();
    let mut actual = BTreeSet::new();
    collect_integer_bitvector_capture_variables(&observed, &mut actual, &mut SeenTerms::default());
    assert_eq!(actual, expected);
    assert_eq!(
        collect_integer_scope_summary(&observed, &mut Default::default()).max,
        expected_max
    );
    assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
    assert_eq!(KernelTermExport::integer_export_count(), integer_exports);
}

#[test]
fn a_conditional_index_and_comparison_capture_the_guard_and_both_scoped_arms() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let guard = Variable(990041);
    let limit = Variable(990042);
    let otherwise = Variable(990043);
    let accumulator = Variable(990044);
    let item = Variable(990045);
    let word = OldMachineTerm::If {
        condition: StoredConditionTerm::variable(guard),
        then_term: Box::new(OldMachineTerm::RangeFold {
            start: OldMachineTerm::constant(0).into(),
            end: OldMachineTerm::var(limit).into(),
            initial: OldMachineTerm::constant(0).into(),
            accumulator,
            item,
            body: OldMachineTerm::var(item).into(),
        }),
        else_term: OldMachineTerm::var(otherwise).into(),
    };
    let machine = shared(&word, format);
    let comparison = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::Equal,
        [
            machine.shared_operand().unwrap().clone(),
            KernelTermImport::default().machine(format, &OldMachineTerm::constant(0)),
        ],
    );
    let offset = AddressOffset::int32_scaled(machine, 4);
    let mut expected = BTreeSet::new();
    collect_bitvector_capture_variables_seen(&word, &mut expected, &mut SeenTerms::default());
    assert_eq!(expected, BTreeSet::from([guard, limit, otherwise]));
    let exports = KernelTermExport::machine_export_count();
    let mut actual = BTreeSet::new();
    collect_pointer_offset_capture_variables(&offset, &mut actual, &mut SeenTerms::default());
    assert_eq!(actual, expected);
    actual.clear();
    collect_condition_capture_variables(
        BooleanOperandView::Shared(&comparison),
        &mut actual,
        &mut SeenTerms::default(),
    );
    assert_eq!(actual, expected);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn shared_fold_endpoint_collectors_keep_outer_variables_and_inner_binders() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let outer = Variable(989971);
    let item = Variable(989972);
    let accumulator = Variable(989973);
    let native = OldMachineTerm::written_binary(
        format,
        MachineBinaryOp::Add,
        OldMachineTerm::var(outer),
        OldMachineTerm::var(item),
    );
    let machine = shared(&native, format);
    let endpoint = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0))
        .with_shared_operand(machine.shared_operand().unwrap().clone())
        .unwrap();
    let fold = IntegerTerm::range_fold(
        IntegerRangeFoldIndex::Int32 {
            start: endpoint.clone(),
            end: endpoint,
        },
        IntegerTerm::constant_i64(0),
        accumulator,
        item,
        IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            format,
            OldMachineTerm::var(item),
        )),
    );
    let exports = KernelTermExport::machine_export_count();
    let mut variables = BTreeSet::new();
    collect_integer_variables(&fold, &mut variables);
    assert_eq!(variables, BTreeSet::from([outer, item]));
    variables.clear();
    collect_integer_bitvector_capture_variables(&fold, &mut variables, &mut SeenTerms::default());
    assert_eq!(variables, BTreeSet::from([outer, item]));
    let (mut integers, mut machines) = Default::default();
    collect_integer_binder_variables_seen(
        &fold,
        &mut integers,
        &mut machines,
        &mut SeenTerms::default(),
    );
    assert_eq!(integers, BTreeSet::from([accumulator]));
    assert_eq!(machines, BTreeSet::from([item]));
    assert_eq!(
        collect_integer_scope_summary(&fold, &mut Default::default()).max,
        accumulator.0
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[cfg(test)]
mod scaling_tests {
    use super::*;
    include!(
        "../../../scaling_tests/kernel/reasoning/variable_collection/shared_machine_collector_tests.rs"
    );
}

#[test]
fn shared_scope_maximum_covers_empty_syntax_and_extreme_identities() {
    use crate::kernel::{KernelTerm, KernelType};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let literal = shared(&OldMachineTerm::constant(1), format);
    assert_eq!(
        collect_machine_scope_summary(&literal, &mut Default::default()).max,
        0
    );
    let fresh = Variable::allocate_fresh().unwrap();
    let root = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), fresh),
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(u64::MAX)),
        ],
    );
    let machine = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
    assert_eq!(
        collect_machine_scope_summary(&machine, &mut Default::default()).max,
        u64::MAX
    );
}

#[test]
fn machine_fold_endpoints_retain_mathematical_variables_in_conversions() {
    for unsigned in [false, true] {
        let _session = VerificationSession::enter();
        let item = Variable(989991);
        let accumulator = Variable(989992);
        let format = if unsigned {
            MachineIntegerType::UInt64
        } else {
            MachineIntegerType::Int32
        };
        let converted = OldMachineTerm::IntegerToMachine {
            destination: format,
            value: IntegerTerm::var(item).into(),
        };
        let root = KernelTermImport::default()
            .machine_arithmetic(MachineIntegerType::Int32, &converted)
            .unwrap();
        let endpoint = SharedIntegerRangeEndpoint::intern(OldMachineTerm::constant(0))
            .with_shared_operand(root)
            .unwrap();
        let index = if unsigned {
            IntegerRangeFoldIndex::UInt64 {
                start: endpoint.clone(),
                end: endpoint,
            }
        } else {
            IntegerRangeFoldIndex::Int32 {
                start: endpoint.clone(),
                end: endpoint,
            }
        };
        let fold = IntegerTerm::range_fold(
            index,
            IntegerTerm::constant_i64(0),
            accumulator,
            item,
            IntegerTerm::var(accumulator),
        );
        let exports = KernelTermExport::machine_export_count();
        let mut variables = BTreeSet::new();
        collect_integer_free_variables(&fold, &mut variables);
        assert_eq!(
            variables,
            BTreeSet::from([item]),
            "the C item binder does not bind the Integer endpoint variable"
        );
        variables.clear();
        collect_integer_carrier_variables(&fold, &mut variables);
        assert_eq!(variables, BTreeSet::from([item, accumulator]));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

// The same carrier fixture enters through a scaled pointer index, not a scalar
// observation: these edges must not implicitly Deref the shared operand.
fn check_pointer_index_collectors(native: &OldMachineTerm, machine: &SharedMachineIntegerTerm) {
    let offset = if machine.ty() == MachineIntegerType::Int32 {
        AddressOffset::int32_scaled(machine.clone(), 4)
    } else {
        AddressOffset::int64_scaled(machine.clone(), 8, true)
    };
    let before = KernelTermExport::machine_export_count();
    let (mut expected, mut actual) = (BTreeSet::new(), BTreeSet::new());
    collect_bitvector_integer_variables(native, &mut expected);
    collect_pointer_offset_integer_variables(
        &offset.clone(),
        &mut actual,
        &mut SeenTerms::default(),
    );
    assert_eq!(actual, expected);
    expected.clear();
    actual.clear();
    collect_bitvector_capture_variables_seen(native, &mut expected, &mut SeenTerms::default());
    collect_pointer_offset_capture_variables(
        &offset.clone(),
        &mut actual,
        &mut SeenTerms::default(),
    );
    assert_eq!(actual, expected);
    expected.clear();
    actual.clear();
    collect_bitvector_variables(native, &mut expected);
    collect_pointer_offset_bitvector_variables(&offset.clone(), &mut actual);
    assert_eq!(actual, expected);
    let (mut expected_i, mut expected_c, mut actual_i, mut actual_c) = Default::default();
    collect_bitvector_binder_variables_seen(
        native,
        &mut expected_i,
        &mut expected_c,
        &mut SeenTerms::default(),
    );
    collect_pointer_offset_binder_variables(
        &offset.clone(),
        &mut actual_i,
        &mut actual_c,
        &mut SeenTerms::default(),
    );
    assert_eq!((actual_i, actual_c), (expected_i, expected_c));
    assert_eq!(
        collect_pointer_offset_scope_summary(&offset.clone(), &mut Default::default()).max,
        collect_bitvector_scope_summary(native, &mut Default::default()).max,
    );
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[test]
fn cell_variable_counts_and_deltas_traverse_the_retained_value() {
    let _session = VerificationSession::enter();
    let [x, y] = [Variable(989_980), Variable(989_981)];
    let format = MachineIntegerType::Int32;
    let [a, b] = [x, y].map(|variable| {
        KernelTermImport::default().machine(format, &OldMachineTerm::var(variable))
    });
    let root = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [a, b]);
    let cell = crate::kernel::StoredMemoryValue::from(ExecutionValue::Shared(root));
    let base = SymbolicMemory::new();
    let address = Address::symbolic(Variable(989_982));
    for union in [false, true] {
        let mut memory = base.clone();
        if union {
            std::sync::Arc::make_mut(&mut memory.union_cells)
                .insert((address.clone(), ProgramType::Int32), cell.clone());
        } else {
            std::sync::Arc::make_mut(&mut memory.cells)
                .insert_retained(address.clone(), cell.clone());
        }
        let exports = KernelTermExport::machine_export_count();
        let mut whole = BTreeSet::new();
        collect_memory_bitvector_variables_whole(&memory, &mut whole);
        assert!(whole.contains(&x) && whole.contains(&y));
        assert_eq!(variables_entering(&base, &memory), whole);
        let counts = counts_from_base(counts_whole(&base, WholeCount::Uncharged), &base, &memory);
        assert_eq!(counts.get(&x), Some(&1));
        assert_eq!(
            counts_whole(&memory, WholeCount::Uncharged).get(&y),
            Some(&1)
        );
        let removed = counts_from_base(counts, &memory, &base);
        assert!(removed.get(&x).is_none() && removed.get(&y).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn address_conversion_scope_reads_the_retained_address() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let [base, index] = [1_006_701, 1_006_702].map(Variable);
    let pointer = Address::symbolic(base)
        .with_offset(AddressOffset::scale_int32(OldMachineTerm::var(index), 4));
    let native = OldMachineTerm::IntegerAddress(Box::new(pointer), AddressObjectClass::NONE);
    let root = KernelTermImport::default().machine(format, &native);
    assert!(matches!(root.node(), KernelTermNode::IntegerAddress { .. }));
    let maximum = collect_bitvector_scope_summary(&native, &mut Default::default()).max;
    assert!(maximum >= index.0);
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        collect_machine_operand_scope_summary(
            MachineOperandView::Shared(&root),
            &mut Default::default()
        )
        .max,
        maximum
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_machine_leaf());
}

#[test]
fn address_carrier_leaves_are_collected_from_the_retained_address() {
    let _session = VerificationSession::enter();
    let [base, index] = [1_006_711, 1_006_712].map(Variable);
    let pointer = Address::symbolic(base)
        .with_offset(AddressOffset::scale_int32(OldMachineTerm::var(index), 4));
    let native = OldMachineTerm::IntegerAddress(Box::new(pointer), AddressObjectClass::NONE);
    let root = KernelTermImport::default().machine(MachineIntegerType::UInt64, &native);
    assert!(matches!(root.node(), KernelTermNode::IntegerAddress { .. }));
    let (mut bits, mut integers) = (BTreeSet::new(), BTreeSet::new());
    collect_written_bitvector_variables(&native, &mut bits);
    collect_bitvector_integer_variables_seen(&native, &mut integers, &mut SeenTerms::default());
    let (mut integer_binders, mut machine_binders) = (BTreeSet::new(), BTreeSet::new());
    collect_bitvector_binder_variables_seen(
        &native,
        &mut integer_binders,
        &mut machine_binders,
        &mut SeenTerms::default(),
    );
    let binders = (integer_binders, machine_binders);
    assert!(bits.contains(&index));
    let exports = KernelTermExport::machine_export_count();
    let (mut actual_bits, mut actual_integers) = (BTreeSet::new(), BTreeSet::new());
    let (mut actual_integer_binders, mut actual_machine_binders) =
        (BTreeSet::new(), BTreeSet::new());
    let mut visited = 0;
    visit_machine_operand_carrier_leaves(MachineOperandView::Shared(&root), |leaf| {
        visited += 1;
        assert!(matches!(leaf, MachineOperandView::Shared(_)));
        collect_operand_bitvector_variables(leaf, &mut actual_bits);
        collect_operand_integer_variables_seen(
            leaf,
            &mut actual_integers,
            &mut SeenTerms::default(),
        );
        collect_operand_binder_variables_seen(
            leaf,
            &mut actual_integer_binders,
            &mut actual_machine_binders,
            &mut SeenTerms::default(),
        );
    });
    assert_eq!(visited, 1);
    assert_eq!(actual_bits, bits);
    assert_eq!(actual_integers, integers);
    assert_eq!((actual_integer_binders, actual_machine_binders), binders);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_machine_leaf());
}
