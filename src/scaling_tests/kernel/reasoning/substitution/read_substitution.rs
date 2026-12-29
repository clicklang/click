use super::*;
use crate::instrumentation::measure_deterministic_work;
use crate::kernel::MachineBinaryOp;
use crate::kernel::test_terms::{
    int32_literal, int32_value, int32_var, read_root, scaled_int32_root,
};

#[test]
fn algebraic_read_substitution_preserves_the_site_and_ignores_unrelated_cells() {
    let rewrite = |unrelated, replace| {
        let _session = crate::kernel::VerificationSession::enter();
        let binder = Variable(44);
        let ty = crate::kernel::AlgebraicType::parameter("substitution::ReadModel".into());
        let kind = LoadKind::of_algebraic(&ty);
        let base = SymbolicMemory::global_pointer("algebraic_substitution");
        let source = base.with_offset(scaled_int32_root(int32_var(binder), 8));
        let target = base.with_offset(AddressOffset::constant(24));
        let other = Address::symbolic(Variable(46));
        let memory = (0..unrelated).fold(
            SymbolicMemory::new().with_block(base.base.clone(), 32),
            |memory, i| memory.store(other.offset_by_bytes(i * 4), int32_value(int32_var(binder))),
        );
        let state = ExecutionState::new().with_memory(memory);
        let point = state.program_point().for_exact_read();
        let cell = crate::kernel::eval::select_exact_scalar_cell(&point, &source, kind, 8);
        let read = cell.written_read(kind);
        let term = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::MemoryLoad {
                point: point.clone(),
                pointer: Box::new(source.clone()),
            },
        };
        let stored = term.into();
        let replacement = KernelTerm::int32_literal(3);
        let from = if replace { binder } else { Variable(45) };
        let substitution = BitvectorSubstitution::from_operand(from, &replacement);
        let ((selected, pointer), work) =
            measure_deterministic_work(|| substitution.algebraic_read(&point, &source, &ty));
        let node = AlgebraicTermNode::MemoryLoad {
            point: selected.clone(),
            pointer: Box::new(pointer.clone()),
        };
        assert_eq!(substitution.algebraic_field(&stored).old_form().node, node);
        let root = KernelTerm::algebraic_read(ty.clone(), point.clone(), source.shared().clone());
        let retained = crate::kernel::StoredAlgebraicTerm::from_root(root).unwrap();
        let changed = substitution.algebraic_field(&retained);
        let expected = if replace { &target } else { &source };
        assert_eq!(&pointer, expected);
        let expected_root =
            KernelTerm::algebraic_read(ty.clone(), selected.clone(), expected.shared().clone());
        assert_eq!(changed.root(), Some(&expected_root));
        assert!(selected.written_read_key() == point.written_read_key());
        assert!(selected.is_exact_read());
        let result = AlgebraicTermNode::written_memory_read(&selected, &pointer, &ty);
        assert_eq!(result.written_read_parts().2, kind);
        assert_eq!(result.identity() == read.identity(), !replace);
        assert_eq!(
            crate::kernel::eval::observed_scalar_read_width(&selected, &pointer, kind),
            Some(8)
        );
        work
    };
    for replace in [false, true] {
        let work = rewrite(0, replace);
        assert!(work > 0);
        for size in [16, 64, 256] {
            assert_eq!(
                rewrite(size, replace),
                work,
                "replace={replace}, size={size}"
            );
        }
    }
}

fn rewrite_scaled_read(depth: usize, unrelated: usize) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let [binder, base, output_base] = [40, 41, 42].map(Variable);
    let format = MachineIntegerType::Int32;
    let base = Address::symbolic(base);
    let source = base.with_offset(scaled_int32_root(int32_var(binder), 4));
    let unrelated_cells: Vec<_> = (0..unrelated)
        .map(|i| base.with_offset(AddressOffset::constant(100 + 4 * i as i64)))
        .collect();
    let memory = unrelated_cells
        .iter()
        .fold(SymbolicMemory::new(), |memory, at| {
            memory.store(at.clone(), int32_value(int32_var(binder)))
        });
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let read = crate::kernel::eval::select_exact_scalar_cell(&point, &source, LoadKind::Int32, 8)
        .scalar_operand(format, LoadKind::Int32);
    let mut index = read.clone();
    for _ in 0..depth {
        index =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [index.clone(), index]);
    }
    let pointer = Address::symbolic(output_base).with_offset(AddressOffset::int32_scaled(
        SharedMachineIntegerTerm::from_shared(format, index).unwrap(),
        4,
    ));
    let replacement = int32_literal(3);
    let (rewritten, work) = measure_deterministic_work(|| {
        substitute_bitvector_variable_in_pointer(&pointer, binder, &replacement)
    });
    let OffsetView::Int32Scaled {
        index,
        byte_width: 4,
    } = rewritten.offset.view()
    else {
        panic!("scaled index lost");
    };
    let mut output = index.operand_view();
    for _ in 0..depth {
        let Some((_, MachineBinaryOp::Add, [left, right])) = output.binary() else {
            panic!("shared arithmetic lost");
        };
        let (MachineOperandView::Shared(left_root), MachineOperandView::Shared(right_root)) =
            (left, right);
        assert_eq!(left_root, right_root);
        output = left;
    }
    let (rewritten_point, address, kind) = output.written_read_parts().unwrap();
    assert!(rewritten_point.written_read_key() == point.written_read_key());
    assert_eq!(address, &base.with_offset(AddressOffset::constant(12)));
    assert_eq!(kind, LoadKind::Int32);
    assert_eq!(
        crate::kernel::eval::observed_scalar_read_width(rewritten_point, address, kind),
        Some(8)
    );
    assert!(!read.has_cached_machine_leaf());
    let MachineOperandView::Shared(output) = output;
    assert!(!output.has_cached_machine_leaf());

    let unchanged = substitute_bitvector_variable_in_pointer(&rewritten, binder, &replacement);
    assert!(unchanged.shared().same_handle(rewritten.shared()));
    work
}

#[test]
fn scaled_read_substitution_keeps_the_exact_point_and_visits_shared_nodes_once() {
    let baseline = rewrite_scaled_read(8, 8);
    assert_eq!(rewrite_scaled_read(8, 32), baseline);
    assert_eq!(rewrite_scaled_read(8, 96), baseline);
    assert!(rewrite_scaled_read(32, 8) <= 5 * baseline);
    assert!(rewrite_scaled_read(96, 8) <= 14 * baseline);
    rewrite_scaled_read(0, 8);
}

#[test]
fn inferred_cell_version_is_reselected_after_index_substitution() {
    let measure = |stores: u32, same_block: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let binder = Variable(46);
        let kind = LoadKind::Int32;
        let cell = SymbolicMemory::global_pointer("versioned_substitution");
        let other = SymbolicMemory::global_pointer("disjoint_substitution");
        let initial = SymbolicMemory::new()
            .with_block(cell.base.clone(), 8)
            .with_block(other.base.clone(), 4);
        let stored = |value| int32_value(int32_literal(value));
        let state = ExecutionState::new().with_memory(initial.store(cell.clone(), stored(11)));
        let cell_version = state.program_point().point_for_read(&cell, kind).unwrap();
        let disjoint = if same_block {
            cell.offset_by_bytes(4)
        } else {
            other
        };
        let after = (0..stores).fold(state, |state, value| {
            let memory = state
                .memory()
                .clone()
                .store(disjoint.clone(), stored(value));
            state.with_memory(memory)
        });
        let after = after.program_point();
        let source = cell.with_offset(scaled_int32_root(int32_var(binder), 4));
        let inferred = after.point_for_read(&source, kind).unwrap();
        assert!(inferred.is_cell_version());
        assert_eq!(
            after.point_for_read(&cell, kind),
            Some(cell_version.clone())
        );
        if same_block {
            assert_ne!(inferred, cell_version);
        }

        let replacement = int32_literal(0);
        let rewrite = |point: &ProgramPoint| {
            let cell = crate::kernel::eval::select_exact_scalar_cell(point, &source, kind, 4);
            let written = cell.written_read(kind);
            let (point, address, _) = written.written_read_parts();
            let read = crate::kernel::test_terms::stored(read_root(
                MachineIntegerType::Int32,
                point.clone(),
                address.clone(),
                kind,
            ));
            measure_deterministic_work(|| {
                substitute_bitvector_variable_in_word(&read, binder, &replacement)
            })
        };
        let (result, work) = rewrite(&inferred);
        let exact = after.for_exact_read();
        let (explicit, _) = rewrite(&exact);
        for (value, expected) in [(result, cell_version), (explicit, exact)] {
            let (selected, address, _) = value.operand_view().written_read_parts().unwrap();
            assert_eq!(address, &cell);
            assert_eq!(selected, &expected);
        }
        work
    };

    for same_block in [false, true] {
        let baseline = measure(8, same_block);
        for stores in [32, 96] {
            assert_eq!(measure(stores, same_block), baseline);
        }
    }
}

#[test]
fn exact_pointer_read_substitution_keeps_its_point_after_a_disjoint_store() {
    let _session = crate::kernel::VerificationSession::enter();
    let binder = Variable(43);
    let replacement = int32_literal(1);
    let cell = SymbolicMemory::global_pointer("pointer_substitution");
    let other = SymbolicMemory::global_pointer("other_pointer_substitution");
    let state = ExecutionState::new().with_memory(
        SymbolicMemory::new()
            .with_block(cell.base.clone(), 32)
            .with_block(other.base.clone(), 4),
    );
    // A substituted literal index folds to the displacement `cell[1]` lowers to.
    let target = cell.with_offset(AddressOffset::constant(8));
    let wrote_target = state.clone().with_memory(
        state
            .memory()
            .clone()
            .store(target.clone(), ProgramValue::pointer(Address::null())),
    );
    let saw_sibling = wrote_target.clone().with_memory(
        wrote_target
            .memory()
            .clone()
            .store(other, int32_value(int32_var(binder))),
    );
    let point = saw_sibling.program_point().for_exact_read();
    assert_eq!(
        point.pointer_read_point(&target).id(),
        wrote_target.program_point_id()
    );
    assert_ne!(point.id(), wrote_target.program_point_id());

    let indexed = cell.with_offset(scaled_int32_root(int32_var(binder), 8));
    let pointer = crate::kernel::Load::at(point.clone(), &indexed)
        .address()
        .with_offset(scaled_int32_root(int32_var(binder), 4));
    let result = substitute_bitvector_variable_in_pointer(&pointer, binder, &replacement);
    let read = result.as_loaded_value().expect("pointer read");
    assert_eq!(read.defining_address, target);
    assert!(read.point.written_read_key() == point.written_read_key());
    assert_eq!(read.displacement, AddressOffset::constant(4));
}
