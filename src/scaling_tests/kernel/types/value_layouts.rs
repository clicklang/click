use super::{ValueLayout, ValueLayouts};
use crate::kernel::{
    Address, AddressOffset, AlgebraicType, ExecutionState, KernelTerm, KernelType, ProgramType,
    PureFactContext, TypeApplication, TypeParameterName, Variable,
};

fn ty(name: String) -> AlgebraicType {
    AlgebraicType::primitive(TypeApplication::new(name, vec![]))
}

/// The work of one more store to a struct of `fields` cells, each a datatype
/// of its own that is `width` bytes wide, and of naming a read of another
/// cell after it.
fn store_and_read(fields: u32, width: u32) -> usize {
    let _session = crate::kernel::VerificationSession::enter();
    let name = |field: u32| format!("value_layouts::Field{width}_{field}");
    let layout = ValueLayout {
        size: width,
        alignment: width.min(8),
    };
    let _layouts = ValueLayouts::new((0..fields).map(|field| (ty(name(field)), layout)))
        .unwrap()
        .enter();
    let cell = |field: u32| {
        Address::new(
            "local:fields".into(),
            AddressOffset::constant(i64::from(field * width)),
        )
    };
    let value = |field: u32, variable: u64| {
        KernelTerm::variable(KernelType::Algebraic(ty(name(field))), Variable(variable))
    };
    let assumptions = PureFactContext::new();
    let store = |state: ExecutionState, field: u32, variable: u64| {
        let memory = state
            .memory()
            .clone()
            .without_possible_aliasing_cells(&cell(field), width, &assumptions)
            .store_retained(cell(field), value(field, variable).into());
        state.with_memory(memory)
    };
    let mut state = ExecutionState::new().begin_function_entry_memory();
    for field in 0..fields {
        state = store(state, field, 1 + u64::from(field));
    }
    let read = |state: &ExecutionState, field: u32| {
        state
            .program_point()
            .indexed_typed_version(
                &cell(field),
                ProgramType::Parameter(TypeParameterName::of(&ty(name(field)))),
            )
            .expect("the stored value's version")
            .id()
    };
    let before = read(&state, 1);
    let (after, work) = crate::instrumentation::measure_deterministic_work(|| {
        read(&store(state, fields / 2, 10_000), 1)
    });
    assert_eq!(before, after, "a store to another field keeps this one");
    work
}

/// A store and a read select their own cell: more fields add only index
/// depth, and a wider cell only its own bytes.
#[test]
fn a_datatype_cell_costs_its_own_width() {
    let fields = [8, 64, 512].map(|fields| store_and_read(fields, 24));
    assert!(
        fields[1] <= 2 * fields[0] && fields[2] <= 2 * fields[1],
        "work by fields: {fields:?}"
    );
    let widths = [8, 16, 32, 64, 128, 1024, 4096].map(|width| store_and_read(64, width));
    assert!(
        widths.windows(2).all(|work| work[1] <= 2 * work[0] + 64),
        "work by width: {widths:?}"
    );
}

/// Finding a type's layout does not walk the program's other types.
#[test]
fn a_layout_lookup_ignores_other_types() {
    let work = [16u32, 256, 4096].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let layout = ValueLayout {
            size: 24,
            alignment: 8,
        };
        let name = |index: u32| format!("value_layouts::Lookup{index}");
        let _layouts = ValueLayouts::new((0..count).map(|index| (ty(name(index)), layout)))
            .unwrap()
            .enter();
        let value = TypeParameterName::of(&ty(name(count / 2)));
        let (width, work) =
            crate::instrumentation::measure_deterministic_work(|| value.cell_width());
        assert_eq!(width, 24);
        work
    });
    assert!(work[0] > 0);
    assert_eq!(work, [work[0]; 3]);
}
