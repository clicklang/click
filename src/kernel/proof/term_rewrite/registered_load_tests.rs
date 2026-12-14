//! Regression coverage for registered-load capture and nested reminting.
//!
//! These tests deliberately use checked `TermRewrite` entry points; they do
//! not inspect the collector's private summaries directly.

use super::*;
use crate::kernel::test_terms::{
    int32_add, int32_literal, int32_literal_value, int32_read, int32_value, int32_var,
    scaled_int32_root,
};
use crate::kernel::{
    Address, AddressBase, AddressOffset, IntegerRangeFoldIndex, IntegerTerm, MachineIntegerType,
    SharedIntegerRangeEndpoint, SharedMachineIntegerTerm, SharedMemory, SymbolicMemory, Term,
    Variable,
};
use std::collections::BTreeMap;

fn memory() -> SharedMemory {
    crate::kernel::intern_memory(SymbolicMemory::new().with_block("registered-load-capture", 64))
}

fn exact_load(memory: &SharedMemory, pointer: &Address) -> Variable {
    crate::kernel::eval::load_variable_for_exact_cell(
        &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        pointer,
        crate::kernel::LoadKind::Int32,
        4,
    )
}

fn int32_fold(accumulator: Variable, item: Variable, body: IntegerTerm) -> IntegerTerm {
    IntegerTerm::range_fold(
        IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::from_shared(int32_literal(0)).unwrap(),
            end: SharedIntegerRangeEndpoint::from_shared(int32_literal(1)).unwrap(),
        },
        IntegerTerm::constant_i64(0),
        accumulator,
        item,
        body,
    )
}

fn integer_fold(accumulator: Variable, item: Variable, body: IntegerTerm) -> IntegerTerm {
    IntegerTerm::range_fold(
        IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant_i64(0).into(),
            end: IntegerTerm::constant_i64(1).into(),
        },
        IntegerTerm::constant_i64(0),
        accumulator,
        item,
        body,
    )
}

fn machine_variable(variable: Variable) -> IntegerTerm {
    IntegerTerm::Machine(
        SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, int32_var(variable))
            .unwrap(),
    )
}

fn converted_index(variable: Variable) -> KernelTerm {
    KernelTerm::integer_to_machine(
        MachineIntegerType::Int32,
        KernelTerm::variable(KernelType::Integer, variable),
    )
    .unwrap()
}

#[test]
fn checked_program_substitution_reserves_free_integer_in_registered_load_pointer() {
    let memory = memory();
    let source = Variable(3_210_000);
    let free_integer = Variable(3_210_001);
    let accumulator = Variable(3_210_002);
    let inner_load = exact_load(
        &memory,
        &Address::new(
            AddressBase::Concrete("registered-load-capture".into()),
            scaled_int32_root(converted_index(free_integer), 4),
        ),
    );
    let load = exact_load(
        &memory,
        &Address::new(
            AddressBase::Concrete("registered-load-capture".into()),
            AddressOffset::variable(inner_load),
        ),
    );
    let fold = integer_fold(accumulator, free_integer, machine_variable(source));
    let source_term = int32_var(source);
    let replacement_term = int32_add(int32_var(load), int32_literal(1));
    let mut rewrite = TermRewrite::for_bits_checked(&source_term, &replacement_term);
    rewrite.enable_registered_load_resolution();
    let output = rewrite.term(&Term::Integer(fold.into()));
    assert!(!rewrite.integer_work_exhausted);
    assert!(!rewrite.unsupported_integer_scope);

    let term_source_0 @ Term::Integer(_) = output else {
        panic!("checked substitution dropped the Integer fold")
    };
    let (Some(IntegerTerm::RangeFold { item, body, .. }),) = (term_source_0.integer_native(),)
    else {
        panic!("checked substitution dropped the Integer fold")
    };
    assert_ne!(
        *item, free_integer,
        "free Integer pointer input was captured"
    );
    assert_eq!(
        body.as_ref(),
        &IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int32,
                replacement_term.clone()
            )
            .unwrap()
        )
    );
    let (_, pointer) = crate::kernel::eval::registered_load_for_variable(&inner_load)
        .expect("replacement load must retain its defining pointer");
    assert!(matches!(pointer.offset.clone().view(),
        crate::kernel::OffsetView::Int32Scaled { index: value, .. }
            if value.written_root() == Some(&converted_index(free_integer))));
}

#[test]
fn checked_program_substitution_reserves_free_program_in_registered_load_pointer() {
    let memory = memory();
    let source = Variable(3_220_000);
    let free_c = Variable(3_220_001);
    let accumulator = Variable(3_220_002);
    let load = exact_load(
        &memory,
        &Address::new(
            AddressBase::Concrete("registered-load-capture".into()),
            scaled_int32_root(int32_var(free_c), 4),
        ),
    );
    let fold = int32_fold(accumulator, free_c, machine_variable(source));
    let source_term = int32_var(source);
    let replacement_term = int32_var(load);
    let mut rewrite = TermRewrite::for_bits_checked(&source_term, &replacement_term);
    rewrite.enable_registered_load_resolution();
    let output = rewrite.term(&Term::Integer(fold.into()));
    assert!(!rewrite.integer_work_exhausted);
    assert!(!rewrite.unsupported_integer_scope);

    let term_source_0 @ Term::Integer(_) = output else {
        panic!("checked substitution dropped the C fold")
    };
    let (Some(IntegerTerm::RangeFold { item, body, .. }),) = (term_source_0.integer_native(),)
    else {
        panic!("checked substitution dropped the C fold")
    };
    assert_ne!(*item, free_c, "free C pointer input was captured");
    assert_eq!(body.as_ref(), &machine_variable(load));
    let (_, pointer) = crate::kernel::eval::registered_load_for_variable(&load)
        .expect("replacement load must retain its defining pointer");
    assert!(matches!(pointer.offset.clone().view(),
        crate::kernel::OffsetView::Int32Scaled { index: value, .. }
            if value.written_root() == Some(&int32_var(free_c))));
}

#[test]
fn checked_registered_load_rewrite_remints_nested_direct_offset() {
    let memory = memory();
    let source = Variable(3_230_000);
    let inner_pointer = Address::new(
        AddressBase::Concrete("registered-load-capture".into()),
        scaled_int32_root(int32_var(source), 4),
    );
    let inner = exact_load(&memory, &inner_pointer);
    let outer = exact_load(
        &memory,
        &Address::new(
            AddressBase::Concrete("registered-load-capture".into()),
            AddressOffset::variable(inner),
        ),
    );
    let input = Term::Integer(machine_variable(outer).into());
    let source_term = int32_var(source);
    let replacement_term = int32_literal(9);
    let mut rewrite = TermRewrite::for_bits_checked(&source_term, &replacement_term);
    rewrite.enable_registered_load_resolution();
    let output = rewrite.term(&input);
    assert!(!rewrite.integer_work_exhausted);
    assert!(!rewrite.unsupported_integer_scope);

    let term_source_0 @ Term::Integer(_) = output else {
        panic!("nested registered load changed the Integer carrier")
    };
    let (Some(IntegerTerm::Machine(machine)),) = (term_source_0.integer_native(),) else {
        panic!("nested registered load changed the Integer carrier")
    };
    assert!(!machine.has_boxed_operand());
    let (outer_memory, outer_pointer, kind) =
        machine.operand_view().read().expect("structural read");
    assert_eq!(kind, crate::kernel::LoadKind::Int32);
    assert_ne!(
        outer_pointer,
        &crate::kernel::eval::registered_load_for_variable(&outer)
            .unwrap()
            .1
    );
    assert_eq!(&outer_memory, &memory);
    let crate::kernel::OffsetView::Variable(rewritten_inner) = outer_pointer.offset.clone().view()
    else {
        panic!("direct nested offset was not retained")
    };
    assert_ne!(rewritten_inner, inner);
    let (inner_memory, inner_pointer) =
        crate::kernel::eval::registered_load_for_variable(&rewritten_inner)
            .expect("inner remint must remain registered");
    assert_eq!(inner_memory, memory);
    assert_eq!(
        inner_pointer.offset,
        AddressOffset::constant(36),
        "the reminted inner load keeps the canonical byte offset (9 * 4)"
    );
}

#[test]
fn checked_integer_binding_rewrites_registered_load_at_exact_state() {
    let memory = memory();
    let source = Variable(3_240_000);
    let pointer = Address::new(
        AddressBase::Concrete("registered-load-capture".into()),
        scaled_int32_root(converted_index(source), 4),
    );
    let load = exact_load(&memory, &pointer);
    let input = Term::Integer(machine_variable(load).into());
    let program_replacements = BTreeMap::new();
    let integer_replacements = BTreeMap::from([(source, IntegerTerm::constant_i64(9))]);
    let algebraic_replacements = BTreeMap::new();
    let mut rewrite = TermRewrite::for_checked_typed_variables(
        &program_replacements,
        &integer_replacements,
        &algebraic_replacements,
    );
    rewrite.enable_registered_load_resolution();
    let output = rewrite.term(&input);
    assert!(!rewrite.integer_work_exhausted);
    assert!(!rewrite.unsupported_integer_scope);

    let term_source_0 @ Term::Integer(_) = output else {
        panic!("the Integer machine observation changed carrier")
    };
    let (Some(IntegerTerm::Machine(machine)),) = (term_source_0.integer_native(),) else {
        panic!("the Integer machine observation changed carrier")
    };
    let (rewritten_memory, rewritten_pointer, kind) =
        machine.operand_view().read().expect("structural read");
    assert_eq!(kind, crate::kernel::LoadKind::Int32);
    assert_eq!(
        &rewritten_memory, &memory,
        "the proof state must stay exact"
    );
    assert_eq!(
        rewritten_pointer.offset,
        AddressOffset::constant(36),
        "the reminted pointer keeps the canonical byte offset for Integer 9"
    );
}

#[test]
fn shared_carrier_cache_preserves_current_registered_load_dependencies() {
    let _session = VerificationSession::enter();
    let address_variable = Variable(982802);
    let pointer = Address::symbolic(address_variable);
    let load = exact_load(&memory(), &pointer);
    let format = MachineIntegerType::Int32;
    let root = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), load),
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), load),
        ],
    );
    let machine = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
    let proposition = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.written(
            IntegerTerm::Machine(machine.clone()).into(),
            IntegerTerm::constant_i64(0).into(),
        ),
        true,
    );
    let collect = || {
        let mut collector = IntegerSubstitutionVariableCollector::checked();
        collector.collect(&proposition);
        assert!(!collector.exhausted());
        let mut found = BTreeSet::new();
        collector.extend_into(&mut found);
        found
    };
    assert_eq!(collect(), BTreeSet::from([load, address_variable]));
    assert_eq!(collect(), BTreeSet::from([load, address_variable]));
    assert!(!machine.has_boxed_operand());
    // A warm syntax cache must not retain a previous registry's dependencies.
    crate::kernel::eval::clear_load_variable_registry();
    assert_eq!(collect(), BTreeSet::from([load]));
    assert!(!machine.has_boxed_operand());
}

#[test]
fn named_read_replacement_reaches_a_shared_integer_observation() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = memory();
    let address = Address::symbolic(Variable(3_219_000));
    let variable = exact_load(&memory, &address);
    let format = MachineIntegerType::Int32;
    let declaration = KernelTerm::variable(KernelType::Program(format.program_type()), variable);
    let read = crate::kernel::eval::registered_scalar_read_term(&variable, format).unwrap();
    let replacement = KernelTerm::written_machine_literal(format, 7);
    let observed = IntegerTerm::Machine(
        SharedMachineIntegerTerm::observe_shared(format, read.clone()).unwrap(),
    );
    let exports = KernelTermExport::machine_export_count();

    // The declaration is an independent producer. Only its own selected
    // read matches through the registry.
    let other = exact_load(&memory, &address.offset_by_bytes(4));
    let other = crate::kernel::eval::registered_scalar_read_term(&other, format).unwrap();
    // Check selection in both directions. Rewriting a descriptor from a
    // declaration must neither open a machine leaf nor match its neighbor.
    let mut by_name = TermRewrite::for_bits_checked(&declaration, &replacement);
    assert_eq!(by_name.shared_machine_operand(&other), Some(other.clone()));
    assert!(!by_name.changed);
    assert_eq!(
        by_name.shared_machine_operand(&read),
        Some(replacement.clone())
    );
    assert!(by_name.changed);
    assert_eq!(by_name.refusal(), None);
    assert!(!read.has_cached_machine_leaf());
    assert!(!other.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let call = |first: KernelTerm| {
        KernelTerm::written_word_call(
            MachineIntegerType::UInt64,
            "read_argument".into(),
            [first, other.clone()].map(|term| WrittenWordSlot::rewritten_argument(term).unwrap()),
        )
    };
    let input = call(read.clone());
    let mut by_name = TermRewrite::for_bits_checked(&declaration, &replacement);
    let output = by_name.shared_machine_operand(&input).unwrap();
    assert_eq!(by_name.refusal(), None);
    assert_eq!(output, call(replacement.clone()));
    assert!(!input.node().written_call_has_native_output());
    assert!(!output.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let mut untouched = TermRewrite::for_bits_checked(&other, &replacement);
    assert_eq!(
        untouched.shared_machine_operand(&declaration),
        Some(declaration.clone())
    );
    assert_eq!(untouched.refusal(), None);
    assert!(!untouched.changed);

    let mut rewrite = TermRewrite::for_bits_checked(&read, &replacement);
    assert_eq!(
        rewrite.shared_machine_operand(&declaration),
        Some(replacement.clone())
    );
    assert!(rewrite.changed);
    assert_eq!(rewrite.refusal(), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let IntegerTerm::Machine(machine) = &observed else {
        unreachable!()
    };
    assert!(machine.shared_operand().unwrap().has_machine_reads());
    let mut rewrite = TermRewrite::for_bits_checked(&read, &replacement);
    let result = rewrite.integer(&observed);
    assert_eq!(rewrite.refusal(), None);
    assert!(rewrite.changed);
    assert_eq!(result, IntegerTerm::constant_i64(7));
}

#[test]
fn resource_comparison_forms_reach_structural_scalar_read_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let address = Address::symbolic(Variable(3_219_020));
    let memory = crate::kernel::intern_memory(
        SymbolicMemory::new().store(address.clone(), int32_literal_value(37)),
    );
    let relation = |term: KernelTerm| {
        let parent = Resource::Composite {
            name: "storage".into(),
            arguments: vec![AlgebraicValue::Integer(
                IntegerTerm::from_machine(
                    MachineIntegerType::Int32,
                    MachineOperandView::Shared(&term),
                )
                .unwrap(),
            )]
            .into(),
        };
        let child = Resource::Composite {
            name: "allocation".into(),
            arguments: vec![AlgebraicValue::Program(int32_value(term))].into(),
        };
        Proposition::ResourceContains {
            parent: Box::new(parent),
            child: Box::new(child),
        }
    };
    let goal = relation(int32_read(ProgramPoint::at(&memory), address.clone()));
    let expected = relation(int32_literal(37));
    assert_eq!(
        crate::kernel::eval::comparison_form(&goal),
        Some(expected.clone())
    );
    assert!(crate::kernel::eval::proposition_mentions_scalar_read(&goal));
    let other_address = relation(int32_read(
        ProgramPoint::at(&memory),
        address.offset_by_bytes(4),
    ));
    assert_ne!(
        crate::kernel::eval::comparison_form(&other_address),
        Some(expected.clone())
    );
    let other_memory = crate::kernel::intern_memory(
        SymbolicMemory::new().store(address.clone(), int32_literal_value(38)),
    );
    assert_ne!(
        crate::kernel::eval::comparison_form(&relation(int32_read(
            ProgramPoint::at(&other_memory),
            address
        ))),
        Some(expected)
    );
}
