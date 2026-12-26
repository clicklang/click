use super::*;
use crate::kernel::test_terms as terms;
use crate::kernel::{KernelTermExport, VerificationSession};

fn machine(root: KernelTerm, format: MachineIntegerType) -> SharedMachineIntegerTerm {
    let machine = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
    assert!(!machine.has_boxed_operand());
    machine
}

fn set<const N: usize>(variables: [Variable; N]) -> BTreeSet<Variable> {
    BTreeSet::from(variables)
}

/// What each machine collector reports for one operand: its Integer
/// variables, expression variables, capture variables, Integer and machine
/// binders, and scope maximum.
#[derive(Debug, PartialEq)]
struct Expected {
    integer: BTreeSet<Variable>,
    expression: BTreeSet<Variable>,
    capture: BTreeSet<Variable>,
    binders: (BTreeSet<Variable>, BTreeSet<Variable>),
    maximum: u64,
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
                IntegerTerm::Machine(terms::shared_machine(
                    MachineIntegerType::Int32,
                    terms::int32_var(accumulator),
                ))
                .into(),
            ),
        );
        let converted = terms::integer_to_machine(format, folded);
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        let load_address = Variable(989965);
        let load = crate::kernel::eval::load_variable_for_exact_cell(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &Address::symbolic(load_address),
            crate::kernel::LoadKind::Int32,
            4,
        );
        let read = KernelTerm::from_owned_machine_read(
            MachineIntegerType::Int32,
            crate::kernel::eval::registered_load_read_for_variable(&load).unwrap(),
        );
        for (leaf, expected) in [
            (
                converted,
                Expected {
                    integer: set([integer_variable]),
                    expression: set([machine_variable, integer_variable]),
                    capture: set([machine_variable, accumulator]),
                    binders: (set([accumulator, item]), set([])),
                    maximum: item.0,
                },
            ),
            (
                read,
                Expected {
                    integer: set([]),
                    expression: set([machine_variable, load_address]),
                    capture: set([machine_variable, load_address]),
                    binders: (set([]), set([])),
                    maximum: load_address.0,
                },
            ),
        ] {
            let root = terms::binary(
                format,
                MachineBinaryOp::Add,
                terms::int32_var(machine_variable),
                leaf,
            );
            let machine = machine(root, format);
            let KernelTermNode::MachineBinary { arguments, .. } =
                machine.shared_operand().unwrap().node()
            else {
                panic!("expected the binary expression")
            };
            let conversion = matches!(arguments[1].node(), KernelTermNode::IntegerToMachine { .. })
                .then(|| arguments[1].clone());
            check_pointer_index_collectors(&machine, &expected);
            let observed = IntegerTerm::Machine(machine);
            let exports = KernelTermExport::machine_export_count();
            let mut actual = BTreeSet::new();
            collect_integer_carrier_variables(&observed, &mut actual);
            assert_eq!(actual, expected.integer);
            actual.clear();
            collect_integer_free_variables(&observed, &mut actual);
            assert_eq!(actual, expected.integer);
            actual.clear();
            collect_integer_bound_identities(&observed, &mut actual, &mut SeenTerms::default());
            assert_eq!(actual, expected.integer);
            actual.clear();
            collect_integer_variables(&observed, &mut actual);
            assert_eq!(actual, expected.expression);
            actual.clear();
            collect_integer_bitvector_capture_variables(
                &observed,
                &mut actual,
                &mut SeenTerms::default(),
            );
            assert_eq!(actual, expected.capture);
            let (mut actual_i, mut actual_c) = Default::default();
            BinderVariables {
                integers: &mut actual_i,
                machines: &mut actual_c,
                seen: &mut SeenTerms::default(),
            }
            .integer(&observed);
            assert_eq!((actual_i, actual_c), expected.binders);
            assert_eq!(
                collect_integer_scope_summary(&observed, &mut Default::default()).max,
                expected.maximum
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
    for (root, capture) in [
        (
            terms::integer_to_machine(format, IntegerTerm::var(variable)),
            set([]),
        ),
        (
            KernelTerm::bool_cast(
                format,
                StoredConditionTerm::variable(variable).kernel_operand(),
            )
            .unwrap(),
            set([variable]),
        ),
    ] {
        let word = machine(root, format);
        let root = word.shared_operand().unwrap();
        let exports = KernelTermExport::integer_export_count();
        let mut actual = BTreeSet::new();
        collect_integer_bitvector_capture_variables(
            &IntegerTerm::Machine(word.clone()),
            &mut actual,
            &mut SeenTerms::default(),
        );
        assert_eq!(actual, capture);
        assert_eq!(
            collect_machine_scope_summary(&word, &mut Default::default()).max,
            variable.0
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
    let root = terms::machine_if(
        &StoredConditionTerm::variable(guard),
        terms::integer_to_machine(
            format,
            IntegerTerm::Machine(terms::shared_machine(
                MachineIntegerType::Int32,
                terms::int32_var(machine_variable),
            )),
        ),
        terms::integer_to_machine(format, IntegerTerm::var(integer_variable)),
    );
    let observed = IntegerTerm::Machine(machine(root, format));
    let machine_exports = KernelTermExport::machine_export_count();
    let integer_exports = KernelTermExport::integer_export_count();
    let mut actual = BTreeSet::new();
    collect_integer_bitvector_capture_variables(&observed, &mut actual, &mut SeenTerms::default());
    assert_eq!(actual, set([guard, machine_variable]));
    assert_eq!(
        collect_integer_scope_summary(&observed, &mut Default::default()).max,
        integer_variable.0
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
    let root = terms::machine_if(
        &StoredConditionTerm::variable(guard),
        terms::int32_fold_node(
            terms::int32_literal(0),
            terms::int32_var(limit),
            terms::int32_literal(0),
            accumulator,
            item,
            terms::int32_var(item),
        ),
        terms::int32_var(otherwise),
    );
    let machine = machine(root, format);
    let comparison = KernelTerm::boolean_comparison_raw(
        format,
        CompareRelation::Equal,
        [
            machine.shared_operand().unwrap().clone(),
            terms::int32_literal(0),
        ],
    );
    let offset = AddressOffset::int32_scaled(machine, 4);
    let expected = set([guard, limit, otherwise]);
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
    let endpoint = SharedIntegerRangeEndpoint::from_shared(terms::binary_root!(
        Int32,
        Add,
        terms::int32_var(outer),
        terms::int32_var(item)
    ))
    .unwrap();
    let fold = IntegerTerm::range_fold(
        IntegerRangeFoldIndex::Int32 {
            start: endpoint.clone(),
            end: endpoint,
        },
        IntegerTerm::constant_i64(0),
        accumulator,
        item,
        IntegerTerm::Machine(terms::shared_machine(format, terms::int32_var(item))),
    );
    let exports = KernelTermExport::machine_export_count();
    let mut variables = BTreeSet::new();
    collect_integer_variables(&fold, &mut variables);
    assert_eq!(variables, BTreeSet::from([outer, item]));
    variables.clear();
    collect_integer_bitvector_capture_variables(&fold, &mut variables, &mut SeenTerms::default());
    assert_eq!(variables, BTreeSet::from([outer, item]));
    let (mut integers, mut machines) = Default::default();
    BinderVariables {
        integers: &mut integers,
        machines: &mut machines,
        seen: &mut SeenTerms::default(),
    }
    .integer(&fold);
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
    let literal = machine(terms::int32_literal(1), format);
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
        let endpoint = SharedIntegerRangeEndpoint::from_shared(terms::integer_to_machine(
            format,
            IntegerTerm::var(item),
        ))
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
fn check_pointer_index_collectors(machine: &SharedMachineIntegerTerm, expected: &Expected) {
    let offset = if machine.ty() == MachineIntegerType::Int32 {
        AddressOffset::int32_scaled(machine.clone(), 4)
    } else {
        AddressOffset::int64_scaled(machine.clone(), 8, true)
    };
    let before = KernelTermExport::machine_export_count();
    let mut actual = BTreeSet::new();
    collect_pointer_offset_integer_variables(&offset, &mut actual, &mut SeenTerms::default());
    assert_eq!(actual, expected.integer);
    actual.clear();
    collect_pointer_offset_capture_variables(&offset, &mut actual, &mut SeenTerms::default());
    assert_eq!(actual, expected.capture);
    actual.clear();
    collect_pointer_offset_bitvector_variables(&offset, &mut actual);
    assert_eq!(actual, expected.expression);
    let (mut actual_i, mut actual_c) = Default::default();
    BinderVariables {
        integers: &mut actual_i,
        machines: &mut actual_c,
        seen: &mut SeenTerms::default(),
    }
    .pointer_offset(&offset);
    assert_eq!((actual_i, actual_c), expected.binders);
    assert_eq!(
        collect_pointer_offset_scope_summary(&offset, &mut Default::default()).max,
        expected.maximum,
    );
    assert_eq!(KernelTermExport::machine_export_count(), before);
}
#[test]
fn cell_variable_counts_and_deltas_traverse_the_retained_value() {
    let _session = VerificationSession::enter();
    let [x, y] = [Variable(989_980), Variable(989_981)];
    let format = MachineIntegerType::Int32;
    let [a, b] = [x, y].map(terms::int32_var);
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

/// The range a call dropped can be all that still names its length, which a
/// fresh variable must not reuse.
#[test]
fn a_dropped_ranges_bounds_are_collected_whole_and_by_difference() {
    let _session = VerificationSession::enter();
    let [pointer, length, other] = [989_990, 989_991, 989_992].map(Variable);
    let start = Address::symbolic(pointer);
    let dropping = |memory: SymbolicMemory, length: Variable| {
        let (zero, end) = (terms::uint64_literal(0), terms::uint64_var(length));
        let range = MemoryRange::new_wide(start.clone(), &zero, &end, 1);
        let size = SymbolicMemory::UNBOUNDED_UNWRITTEN_SPAN;
        let range = Some(range);
        let dropped = crate::kernel::primitives::DroppedBytes { size, range };
        memory.with_dropped_object(start.clone(), size, dropped)
    };
    let base = SymbolicMemory::new();
    let memory = dropping(base.clone(), length);
    let mut whole = BTreeSet::new();
    collect_memory_bitvector_variables_whole(&memory, &mut whole);
    assert_eq!(whole, BTreeSet::from([pointer, length]));
    assert_eq!(variables_entering(&base, &memory), whole);
    let counts = counts_from_base(counts_whole(&base, WholeCount::Uncharged), &base, &memory);
    assert_eq!(counts, counts_whole(&memory, WholeCount::Uncharged));
    let removed = counts_from_base(counts, &memory, &base);
    assert!(removed.get(&length).is_none());

    // A second, different range at the address leaves neither on record.
    let both = dropping(memory.clone(), other);
    let counts = counts_whole(&memory, WholeCount::Uncharged);
    let counts = counts_from_base(counts, &memory, &both);
    assert!(counts.get(&length).is_none() && counts.get(&other).is_none());
}

#[test]
fn address_conversion_scope_reads_the_retained_address() {
    let _session = VerificationSession::enter();
    let [base, index] = [1_006_701, 1_006_702].map(Variable);
    let pointer =
        Address::symbolic(base).with_offset(terms::scale_int32_root(terms::int32_var(index), 4));
    let root = terms::numeric_address(&pointer, AddressObjectClass::NONE);
    assert!(matches!(root.node(), KernelTermNode::IntegerAddress { .. }));
    let maximum = index.0;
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
    let pointer =
        Address::symbolic(base).with_offset(terms::scale_int32_root(terms::int32_var(index), 4));
    let root = terms::numeric_address(&pointer, AddressObjectClass::NONE);
    assert!(matches!(root.node(), KernelTermNode::IntegerAddress { .. }));
    let bits = set([base, index]);
    let integers = set([]);
    let binders = (set([]), set([]));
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
        BinderVariables {
            integers: &mut actual_integer_binders,
            machines: &mut actual_machine_binders,
            seen: &mut SeenTerms::default(),
        }
        .operand(leaf);
    });
    assert_eq!(visited, 1);
    assert_eq!(actual_bits, bits);
    assert_eq!(actual_integers, integers);
    assert_eq!((actual_integer_binders, actual_machine_binders), binders);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_machine_leaf());
}
