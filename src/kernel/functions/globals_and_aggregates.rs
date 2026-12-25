//! Program storage at function entry and aggregate values: static and global initialization, symbolic materialization of arrays and aggregate fields, zero initialization, and checked aggregate copies.

use super::call_initialization::aggregate_copy_meets_unwritten_storage;
use super::*;

fn bind_array_object(
    state: &mut ExecutionState,
    kernel_name: &BindingName,
    source_name: &str,
    program_type: ProgramType,
    slot: Address,
    constant: bool,
) {
    state.locals.set_array_object_at_with_constant(
        kernel_name.clone(),
        program_type,
        slot.clone(),
        constant,
    );
    if kernel_name.named() != Some(source_name) && !state.locals.contains_name(source_name) {
        state.locals.set_array_object_at_with_constant(
            source_name.to_string(),
            program_type,
            slot,
            constant,
        );
    }
}

/// The static storage `function` reads, materialized as one region: every
/// block and initializer it installs reaches one new point together, and a
/// state that already holds all of it stays where it is.
pub(super) fn initialize_program_function_globals_owned(
    state: ExecutionState,
    function: &ProgramFunction,
    initialize_missing_storage: bool,
) -> ExecutionState {
    initialize_function_static_storage(state, function, initialize_missing_storage, true)
}

/// [`initialize_program_function_globals_owned`], with the static storage of
/// the functions `function` calls directly in the same region when
/// `with_callees`: its memory, not its bindings, so each call of them finds
/// its storage in place and adds no point.
fn initialize_function_static_storage(
    state: ExecutionState,
    function: &ProgramFunction,
    initialize_missing_storage: bool,
    with_callees: bool,
) -> ExecutionState {
    let (mut state, mut staged) =
        initialize_program_function_globals_with(state, function, initialize_missing_storage, true);
    if with_callees {
        for callee in function.callee_static_storage() {
            let callee_staged;
            (state, callee_staged) =
                initialize_program_function_globals_with(state, callee, false, false);
            staged |= callee_staged;
        }
    }
    if staged {
        state.complete_staged_memory();
    }
    state
}

/// The static storage a contract call's callee reads, materialized as it
/// builds the callee's entry: one step of the call in progress, installed
/// together at one point before the callee's requirements are read.
pub(super) fn initialize_callee_globals(
    state: &ExecutionState,
    function: &ProgramFunction,
) -> ExecutionState {
    initialize_function_static_storage(state.clone(), function, false, false)
}

/// Stage one install of the static storage region in progress.
fn stage_static_storage(memory: SymbolicMemory, state: &mut ExecutionState, staged: &mut bool) {
    state.stage_memory(memory);
    *staged = true;
}

enum StaticContents<'a> {
    Array(ProgramType, &'a crate::kernel::ArrayContents),
    Aggregate(&'a AggregateLayout, &'a [AggregateInitializer]),
    AggregateArray(&'a AggregateLayout, u32, &'a [AggregateInitializer]),
}

struct StaticObject<'a> {
    shared: bool,
    kernel_name: &'a BindingName,
    source_name: &'a str,
    constant: bool,
    contents: StaticContents<'a>,
}

/// File-scope and function-local declarations have different addresses and
/// access classes, but install the same blocks and bind the same shapes.
fn install_static_object(
    state: &mut ExecutionState,
    staged: &mut bool,
    initialize: bool,
    bind: bool,
    function: Option<&str>,
    declared_class: impl FnOnce() -> Option<crate::kernel::effective_type::CAccessClass>,
    object: StaticObject<'_>,
) {
    use StaticContents::*;
    let StaticObject {
        shared,
        kernel_name,
        source_name,
        constant,
        contents,
    } = object;
    let slot = match function {
        Some(name) => SymbolicMemory::static_pointer(name, kernel_name),
        None => SymbolicMemory::global_pointer(kernel_name),
    };
    let storage = if function.is_some() {
        "static local"
    } else {
        "global"
    };
    let bytes = match contents {
        Array(ty, values) => {
            let element = ty.array_leaf_type().expect("validated array");
            register_block_alignment(&slot.base, element.abi_alignment());
            values
                .length()
                .checked_mul(element.byte_width())
                .unwrap_or_else(|| panic!("validated C {storage} array size"))
        }
        Aggregate(layout, _) => {
            register_block_alignment(&slot.base, layout.alignment_bytes());
            layout.size_bytes()
        }
        AggregateArray(layout, length, _) => {
            register_block_alignment(&slot.base, layout.alignment_bytes());
            length
                .checked_mul(layout.size_bytes())
                .unwrap_or_else(|| panic!("validated C {storage} aggregate array size"))
        }
    };
    if !state.memory().has_block(&slot.base) {
        stage_static_storage(
            state.memory().clone().with_static_block(
                slot.base.clone(),
                declared_class(),
                bytes,
                constant,
                shared,
            ),
            state,
            staged,
        );
        if initialize || constant {
            let memory = state.memory().clone();
            let initialized = match contents {
                Array(ty, values) => store_array_contents(
                    memory,
                    &slot,
                    ty.array_leaf_type().expect("validated array"),
                    values,
                ),
                Aggregate(layout, initializers) => {
                    stage_static_storage(
                        zero_aggregate_fields(memory, &slot, layout),
                        state,
                        staged,
                    );
                    initialize_aggregate_fields(state.memory().clone(), &slot, initializers)
                }
                AggregateArray(layout, length, initializers) => {
                    stage_static_storage(
                        zero_aggregate_array_fields(memory, &slot, layout, length),
                        state,
                        staged,
                    );
                    initialize_aggregate_fields(state.memory().clone(), &slot, initializers)
                }
            };
            stage_static_storage(initialized, state, staged);
        }
    }
    // Storage installed for a callee binds nothing in this frame.
    if !bind {
        return;
    }
    match contents {
        Array(ty, _) => bind_array_object(state, kernel_name, source_name, ty, slot, constant),
        AggregateArray(layout, length, _) => bind_array_object(
            state,
            kernel_name,
            source_name,
            layout.program_type().array(length),
            slot,
            constant,
        ),
        Aggregate(layout, _) => {
            state.locals.set_aggregate_object_at_with_constant(
                kernel_name.clone(),
                layout.clone(),
                slot.clone(),
                constant,
            );
            if kernel_name.named() != Some(source_name) && !state.locals.contains_name(source_name)
            {
                state.locals.set_aggregate_object_at_with_constant(
                    source_name.to_string(),
                    layout.clone(),
                    slot,
                    constant,
                );
            }
        }
    }
}

/// The state with `function`'s static storage staged, and whether anything
/// was staged. When `bind`, the frame also names the storage and holds its
/// literals; otherwise only its memory is installed.
fn initialize_program_function_globals_with(
    mut state: ExecutionState,
    function: &ProgramFunction,
    initialize_missing_storage: bool,
    bind: bool,
) -> (ExecutionState, bool) {
    let mut staged = false;
    for literal in function.string_literals() {
        let slot = SymbolicMemory::string_literal_pointer(literal.identity(), literal.bytes());
        if !state.memory().has_block(&slot.base) {
            stage_static_storage(
                state
                    .memory()
                    .clone()
                    .with_read_only_block(slot.base.clone(), literal.bytes().len() as u32),
                &mut state,
                &mut staged,
            );
            for (offset, byte) in literal.bytes().iter().copied().enumerate() {
                if crate::instrumentation::deadline_exceeded() {
                    break;
                }
                stage_static_storage(
                    state.memory().clone().store(
                        slot.with_offset(AddressOffset::constant(offset as i64)),
                        literal.element_value(byte),
                    ),
                    &mut state,
                    &mut staged,
                );
            }
        }
        let literal_resource = ResourceFact::view_memory(MemoryRange::object(
            slot.clone(),
            crate::kernel::LayoutSize::Bytes(literal.bytes().len() as u32),
        ));
        if !function.is_program_entry()
            && !state
                .resources
                .contains_exact_representation(&literal_resource)
        {
            state.resources = state
                .resources
                .clone()
                .unchecked_with_fact(literal_resource);
        }
        // Storage installed for a callee binds nothing in this frame.
        if !bind {
            continue;
        }
        let value = ExecutionValue::from(ProgramValue::typed_pointer(
            slot.clone(),
            literal.element_type().ptr(),
        ))
        .retain_pointer_result();
        Arc::make_mut(&mut state.literal_values).insert(literal.identity().clone(), value.into());
    }
    for global in function.global_variables() {
        let slot = SymbolicMemory::global_pointer(global.kernel_name());
        register_block_alignment(&slot.base, global.program_type().abi_alignment());
        if !state.memory().has_block(&slot.base) {
            stage_static_storage(
                state.memory().clone().with_static_block(
                    slot.base.clone(),
                    global.declared_class(),
                    global.program_type().byte_width(),
                    global.is_constant(),
                    function.shared_static_storage,
                ),
                &mut state,
                &mut staged,
            );
            if initialize_missing_storage || global.is_constant() {
                stage_static_storage(
                    state.memory().clone().store_retained(
                        slot.clone(),
                        global.retained_initializer().value().clone(),
                    ),
                    &mut state,
                    &mut staged,
                );
            }
        }
        // Storage installed for a callee binds nothing in this frame.
        if !bind {
            continue;
        }
        let library_value = global
            .linked_library_value
            .then(|| StoredExecutionValue::from(global.retained_initializer().value().clone()));
        state.locals.set_global_with_all_qualifiers(
            global.kernel_name().clone(),
            global.program_type(),
            slot.clone(),
            global.is_volatile(),
            global.pointee_is_volatile(),
            global.is_constant(),
            global.pointee_is_constant(),
            library_value.clone(),
        );
        if global.kernel_name().named() != Some(global.name())
            && !state.locals.contains_name(global.name())
        {
            state.locals.set_global_with_all_qualifiers(
                global.name().to_string(),
                global.program_type(),
                slot,
                global.is_volatile(),
                global.pointee_is_volatile(),
                global.is_constant(),
                global.pointee_is_constant(),
                library_value,
            );
        }
    }
    for object in function.global_arrays() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            None,
            || object.declared_class(),
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.name(),
                constant: object.is_constant(),
                contents: StaticContents::Array(object.program_type(), object.initial_values()),
            },
        );
    }
    for object in function.global_aggregates() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            None,
            || object.declared_class.clone(),
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.source_name(),
                constant: object.is_constant(),
                contents: StaticContents::Aggregate(object.layout(), object.initializers()),
            },
        );
    }
    for object in function.global_aggregate_arrays() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            None,
            || object.declared_class.clone(),
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.source_name(),
                constant: object.is_constant(),
                contents: StaticContents::AggregateArray(
                    object.layout(),
                    object.length(),
                    object.initializers(),
                ),
            },
        );
    }
    for static_local in function.static_variables() {
        let slot = SymbolicMemory::static_pointer(function.name(), static_local.kernel_name());
        register_block_alignment(&slot.base, static_local.program_type().abi_alignment());
        if !state.memory().has_block(&slot.base) {
            stage_static_storage(
                state.memory().clone().with_static_block(
                    slot.base.clone(),
                    None,
                    static_local.program_type().byte_width(),
                    static_local.is_constant(),
                    function.shared_static_storage,
                ),
                &mut state,
                &mut staged,
            );
            // A qualified resource can materialize the cell before this
            // function's storage declaration is installed. Adding block
            // metadata must not overwrite that existing value.
            if (initialize_missing_storage || static_local.is_constant())
                && state.memory().known_retained_value(&slot).is_none()
            {
                stage_static_storage(
                    state.memory().clone().store_retained(
                        slot.clone(),
                        static_local.retained_initializer().value().clone(),
                    ),
                    &mut state,
                    &mut staged,
                );
            }
        }
        // Storage installed for a callee binds nothing in this frame.
        if !bind {
            continue;
        }
        state.locals.set_global_with_all_qualifiers(
            static_local.kernel_name().clone(),
            static_local.program_type(),
            slot.clone(),
            static_local.is_volatile(),
            static_local.pointee_is_volatile(),
            static_local.is_constant(),
            static_local.pointee_is_constant(),
            None,
        );
        // Contract C fragments use the source spelling. A nested static may
        // have a kernel-only name to distinguish it from another object in a
        // sibling block; expose the spelling only when the callee has not
        // already installed a parameter or another visible binding with it.
        if static_local.kernel_name().named() != Some(static_local.source_name())
            && !state.locals.contains_name(static_local.source_name())
        {
            state.locals.set_global_with_all_qualifiers(
                static_local.source_name().to_string(),
                static_local.program_type(),
                slot,
                static_local.is_volatile(),
                static_local.pointee_is_volatile(),
                static_local.is_constant(),
                static_local.pointee_is_constant(),
                None,
            );
        }
    }
    for object in function.static_arrays() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            Some(function.name()),
            || None,
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.source_name(),
                constant: object.is_constant(),
                contents: StaticContents::Array(object.program_type(), object.initial_values()),
            },
        );
    }
    for object in function.static_aggregates() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            Some(function.name()),
            || None,
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.source_name(),
                constant: object.is_constant(),
                contents: StaticContents::Aggregate(object.layout(), object.initializers()),
            },
        );
    }
    for object in function.static_aggregate_arrays() {
        install_static_object(
            &mut state,
            &mut staged,
            initialize_missing_storage,
            bind,
            Some(function.name()),
            || None,
            StaticObject {
                shared: function.shared_static_storage,
                kernel_name: object.kernel_name(),
                source_name: object.source_name(),
                constant: object.is_constant(),
                contents: StaticContents::AggregateArray(
                    object.layout(),
                    object.length(),
                    object.initializers(),
                ),
            },
        );
    }
    (state, staged)
}

/// Stores `contents` into the just-declared array storage at `base`, as a
/// store of each element's value in element order leaves it, at a cost of
/// the elements the initializer wrote rather than the declared length: the
/// elements holding the default are one constant [`CellRun`], and the
/// written ones are stored over it. Where a run is refused
/// ([`SymbolicMemory::with_constant_run`]) every element is stored one by one.
///
/// [`CellRun`]: crate::kernel::primitives::CellRun
pub(super) fn store_array_contents(
    mut memory: SymbolicMemory,
    base: &Address,
    element_type: ProgramType,
    contents: &crate::kernel::ArrayContents,
) -> SymbolicMemory {
    let element =
        |index: u32| base.offset_by_bytes(index.saturating_mul(element_type.byte_width()));
    if contents.has_default_elements() {
        match memory.with_constant_run(
            base.clone(),
            element_type,
            contents.length(),
            contents.default_value().clone(),
        ) {
            Ok(mut stored) => {
                for (index, value) in contents.explicit_elements() {
                    // An explicit initializer list is as long as the source
                    // spells it; each element is a checkpoint.
                    if crate::instrumentation::deadline_exceeded() {
                        break;
                    }
                    stored = stored.store(element(*index), value.clone());
                }
                return stored;
            }
            Err(unchanged) => memory = unchanged,
        }
    }
    for index in 0..contents.length() {
        if crate::instrumentation::deadline_exceeded() {
            break;
        }
        memory = memory.store(element(index), contents.value_at(index).clone());
    }
    memory
}

/// The zero-initialized scalar fields of `layout`, as static storage holds
/// them before any initializer: each field's byte offset, how many elements
/// it holds (one, or an inline array's length), each element's width, and
/// the zero every element holds. A field kind with no modeled zero is left
/// out, as it is left without a cell. Unions are not included.
pub(super) fn aggregate_zero_fields(
    layout: &AggregateLayout,
) -> Vec<(u32, u32, u32, ProgramValue)> {
    let mut zero_fields = Vec::with_capacity(layout.fields().len());
    for field in layout.fields() {
        let (element_type, element_count) = field
            .program_type()
            .flat_array_parts()
            .unwrap_or((field.program_type(), 1));
        let zero = match element_type {
            ProgramType::Bool => ProgramValue::bool_constant(false),
            ProgramType::Number(NumericType::Integer(integer)) => integer
                .constant_value(MachineIntegerConstant::from_term_bits(integer, 0))
                .expect("zero has the element format"),
            ProgramType::Float32 => float32(crate::kernel::FloatWord::int32_bits(0)),
            ProgramType::Float64 => float64(crate::kernel::FloatWord::uint64_bits(0)),
            ty if ty.is_thin_pointer() => ProgramValue::typed_pointer(Address::null(), ty),
            _ => continue,
        };
        zero_fields.push((
            field.offset_bytes(),
            element_count,
            element_type.byte_width(),
            zero,
        ));
    }
    zero_fields
}

pub(super) fn zero_aggregate_fields(
    mut memory: SymbolicMemory,
    base: &Address,
    layout: &AggregateLayout,
) -> SymbolicMemory {
    for (field_offset, element_count, element_width, zero) in aggregate_zero_fields(layout) {
        for index in 0..element_count {
            if crate::instrumentation::deadline_exceeded() {
                break;
            }
            let offset = field_offset
                .checked_add(
                    index
                        .checked_mul(element_width)
                        .expect("validated aggregate zero field offset"),
                )
                .expect("validated aggregate zero field offset");
            memory = memory.store(base.offset_by_bytes(offset), zero.clone());
        }
    }
    for union in layout.unions() {
        let union_base = base.offset_by_bytes(union.offset_bytes());
        let views = union
            .fields()
            .iter()
            .filter_map(|field| {
                zero_union_member_value(field.program_type()).map(|value| {
                    (
                        union_base.offset_by_layout(field.offset()),
                        field.program_type(),
                        value,
                    )
                })
            })
            .collect();
        memory = memory.store_union_views(union_base, union.size_bytes(), views);
    }
    memory
}

pub(super) fn zero_union_member_value(program_type: ProgramType) -> Option<ProgramValue> {
    Some(match program_type {
        ProgramType::Int32 => int32(0),
        ProgramType::UInt8 => uint8(0),
        ProgramType::Pointer(_) => ProgramValue::typed_pointer(Address::null(), program_type),
        _ => return None,
    })
}

pub(super) fn initialize_aggregate_fields(
    mut memory: SymbolicMemory,
    base: &Address,
    initializers: &[AggregateInitializer],
) -> SymbolicMemory {
    for initializer in initializers {
        memory = memory.store(
            base.offset_by_bytes(initializer.offset_bytes()),
            initializer.value().clone(),
        );
    }
    memory
}

/// The zero contents of `length` consecutive structs of `layout`, as
/// constant runs: a scalar field is one run over every element, stepping by
/// the struct's size, and an inline array field of `n` elements is `n` such
/// runs or, when the array is the longer of the two, one run per struct
/// stepping by the field's element width. So the runs cost the layout, and
/// never more than the struct count per array field, rather than the
/// struct count times the layout. `None` for a layout with unions, whose
/// zero views are typed overlays a run does not stand for.
pub(super) fn aggregate_array_zero_runs(
    layout: &AggregateLayout,
    length: u32,
) -> Option<Vec<ConstantRun>> {
    if !layout.unions().is_empty() || layout.size_bytes() == 0 {
        return None;
    }
    let stride = layout.size_bytes();
    let mut runs = Vec::new();
    for (field_offset, element_count, element_width, zero) in aggregate_zero_fields(layout) {
        if element_count <= length {
            for index in 0..element_count {
                // As in `symbolic_aggregate_cells`: a stopped run falls back
                // to the checkpointed element-by-element zeroing.
                if crate::instrumentation::deadline_exceeded() {
                    return None;
                }
                runs.push(ConstantRun {
                    offset: field_offset.checked_add(index.checked_mul(element_width)?)?,
                    stride,
                    count: length,
                    value: zero.clone(),
                });
            }
        } else {
            for element in 0..length {
                if crate::instrumentation::deadline_exceeded() {
                    return None;
                }
                runs.push(ConstantRun {
                    offset: element.checked_mul(stride)?.checked_add(field_offset)?,
                    stride: element_width,
                    count: element_count,
                    value: zero.clone(),
                });
            }
        }
    }
    Some(runs)
}

pub(super) fn zero_aggregate_array_fields(
    mut memory: SymbolicMemory,
    base: &Address,
    layout: &AggregateLayout,
    length: u32,
) -> SymbolicMemory {
    if let Some(runs) = aggregate_array_zero_runs(layout, length) {
        match memory.with_constant_runs(base, &runs) {
            Ok(filled) => return filled,
            Err(unchanged) => memory = unchanged,
        }
    }
    for index in 0..length {
        if crate::instrumentation::deadline_exceeded() {
            break;
        }
        let element_base = base.offset_by_bytes(
            index
                .checked_mul(layout.size_bytes())
                .expect("validated aggregate array zero offset"),
        );
        memory = zero_aggregate_fields(memory, &element_base, layout);
    }
    memory
}

/// Copy the modeled cells of an address-backed aggregate into a distinct
/// destination block. Fixed scalar-array fields and flattened embedded-struct
/// array leaves are copied one cell at a time. Pointer fields are
/// shallow-copied: the pointer value is duplicated,
/// but the pointed-to allocation is not. Missing cells in automatic storage
/// remain missing so an uninitialized source field stays uninitialized in the
/// copy; opaque/external source cells are represented by typed symbolic loads.
/// Whether a borrowed local view names storage its block actually has.
///
/// Only a range whose bounds are constant can be placed against the block's
/// size. One with symbolic bounds keeps the previous treatment: it is the
/// caller's own stack object either way, and tightening that case belongs
/// with the range-arithmetic work rather than here.
pub(super) fn local_view_range_within_block(range: &MemoryRange, memory: &SymbolicMemory) -> bool {
    // Signed, both endpoints. `as_const` answers `u32`, so a start of `-1`
    // arrived as `4294967295` and `end <= start` short-circuited to "in
    // bounds" for every range that begins below its block — the exact
    // opposite of what this asks. `pair[-1..3]` was placed inside a
    // two-element local while the contained `pair[0..3]` was refused.
    let (Some(start), Some(end)) = (range.signed_constant_start(), range.signed_constant_end())
    else {
        return true;
    };
    // The span guards and `MemoryRange::loadable_byte_count` use a signed
    // element count. An empty or reversed range names no storage.
    if end <= start {
        return true;
    }
    let Some(bytes) = end
        .checked_sub(start)
        .and_then(|count| count.checked_mul(i64::from(range.element_width())))
        .and_then(|bytes| u32::try_from(bytes).ok())
    else {
        return false;
    };
    let base = range.start_pointer();
    memory.access_in_bounds(&base, bytes)
}

/// Refuses reading the struct at `source` for a by-value copy, as an ordinary
/// struct assignment does: outside the subobject the pointer designates,
/// without permission to read a member, or where the facts place a member in
/// storage nothing wrote.
fn aggregate_read_refusal(
    state: &ExecutionState,
    source: &Pointer,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Option<FunctionOutcome> {
    if let Some(refusal) = crate::kernel::eval::subobject_access_refusal(
        source.address(),
        source,
        layout.size().extent(),
        &ExecutionFacts::new(),
        &[],
        assumptions,
    ) {
        return Some(FunctionOutcome::UndefinedBehavior(refusal));
    }
    if let Some(resource) = crate::kernel::eval::missing_aggregate_copy_read_resource(
        state,
        source,
        layout,
        assumptions,
    ) {
        return Some(FunctionOutcome::RuntimeError(
            RuntimeError::MissingResource {
                resource: Box::new(resource),
            },
        ));
    }
    aggregate_copy_meets_unwritten_storage(
        state.memory(),
        state.path_link(),
        source.address(),
        layout,
        Some(state.resources()),
        assumptions,
    )
    .then_some(FunctionOutcome::UndefinedBehavior(
        UndefinedBehavior::UninitializedRead,
    ))
}

/// Check the read a `return` of a struct value makes before its copy into the
/// caller's result object. A result constructed in place reads nothing.
pub(super) fn aggregate_return_read_refusal(
    state: &ExecutionState,
    function: &ProgramFunction,
    value: &StoredExecutionValue,
    assumptions: &PureFactContext,
) -> Option<FunctionOutcome> {
    if function.contract_interface().aggregate_return_mode() == AggregateReturnMode::Construction {
        return None;
    }
    let layout = function.return_aggregate_layout()?;
    let source = value.pointer()?;
    aggregate_read_refusal(state, source, layout, assumptions)
}

/// Check actual argument reads before allocating the callee's private copy.
pub(super) fn aggregate_argument_read_refusal(
    state: &ExecutionState,
    parameters: &[ProgramParameter],
    values: &[ProgramValue],
    assumptions: &PureFactContext,
) -> Option<FunctionOutcome> {
    for (parameter, value) in parameters.iter().zip(values) {
        let Some(layout) = parameter.aggregate_layout() else {
            continue;
        };
        let ProgramValue::Pointer(source) = value else {
            continue;
        };
        if is_prepared_aggregate_argument(state, source.address(), layout) {
            continue;
        }
        // Entry images are evaluated values, not caller reads.
        if let Some(refusal) = aggregate_read_refusal(state, source, layout, assumptions) {
            return Some(refusal);
        }
        if aggregate_copy_reads_uninitialized(state.memory(), source.address(), layout) {
            return Some(FunctionOutcome::UndefinedBehavior(
                UndefinedBehavior::UninitializedRead,
            ));
        }
    }
    None
}

/// The concrete field cells shared by copy and its uninitialized-read check.
fn aggregate_copy_elements(ty: ProgramType) -> Option<(ProgramType, u32)> {
    let (cell, count) = ty.flat_array_parts().unwrap_or((ty, 1));
    cell.is_value().then_some((cell, count))
}

/// Whole-struct assignment copies every member (C11 6.5.16.1p2), but
/// `copy_aggregate_fields` skips a carried field with no source cell. Copying
/// from never-written source storage would then leave the destination's own
/// cell in place and readable. Every aggregate-copy path (direct assignment,
/// return materialization, return assignment) reports that skipped read as an
/// uninitialized read instead, matching what member-wise assignment reports
/// through the ordinary load path.
pub(super) fn aggregate_copy_reads_uninitialized(
    memory: &SymbolicMemory,
    source: &Address,
    layout: &AggregateLayout,
) -> bool {
    // The same element types as `copy_aggregate_fields_from` copies.
    for field in layout.fields() {
        if let Some((ProgramType::UInt32, count)) = field.program_type().flat_array_parts() {
            let source_field = source.offset_by_layout(field.offset());
            let Some(bytes) = count.checked_mul(4) else {
                return true;
            };
            if bytes == 0
                || memory.has_initialized_bytes_under(&source_field, bytes, &PureFactContext::new())
                || memory.is_zeroed_heap_address(&source_field, bytes, &PureFactContext::new())
            {
                continue;
            }
            if memory.may_read_uninitialized_object(&source_field, bytes)
                || memory.is_uninitialized_heap_address(
                    &source_field,
                    bytes,
                    &PureFactContext::new(),
                )
                || (source_field.base.is_local_block()
                    && memory.access_in_bounds(&source_field, bytes))
            {
                return true;
            }
        }

        let Some((element_type, element_count)) = aggregate_copy_elements(field.program_type())
        else {
            continue;
        };
        if element_count == 1 {
            if uninitialized_aggregate_copy_source_cell(
                memory,
                &source.offset_by_layout(field.offset()),
                element_type,
            ) {
                return true;
            }
            continue;
        }
        // Ask the array's elements from the first one the records do not
        // hold as written, and none where no byte can be unwritten.
        let array = source.offset_by_layout(field.offset());
        if !memory.may_hold_unwritten_bytes(&array.base) {
            continue;
        }
        let width = element_type.byte_width();
        let first = match array.offset.as_const() {
            Some(start) => {
                let end = start + i64::from(element_count) * i64::from(width);
                match memory.first_unwritten_byte(&array.base, start, end) {
                    Some(byte) => ((byte - start) / i64::from(width)) as u32,
                    None => continue,
                }
            }
            None => 0,
        };
        for index in first..element_count {
            crate::instrumentation::record_deterministic_work(1);
            let element_offset = field
                .offset_bytes()
                .checked_add(
                    index
                        .checked_mul(width)
                        .expect("validated aggregate field offset"),
                )
                .expect("validated aggregate field offset");
            if uninitialized_aggregate_copy_source_cell(
                memory,
                &source.offset_by_bytes(element_offset),
                element_type,
            ) {
                return true;
            }
        }
    }
    for union in layout.unions() {
        let union_source = source.offset_by_bytes(union.offset_bytes());
        // A union with any readable member is initialized storage: the copy
        // carries the active member view and skips the rest, so no member
        // read is uninitialized. Only a wholly unread union can leave the
        // destination holding a stale cell.
        let union_initialized = union.fields().iter().any(|field| {
            let source_field = union_source.offset_by_layout(field.offset());
            // Mirror `copy_aggregate_union_member`: a value stored through
            // any member is carried.
            memory
                .known_union_value(&source_field, field.program_type())
                .is_some()
                || memory
                    .known_value(&source_field)
                    .is_some_and(|value| field.program_type().accepts(&value))
                // A member whose cached view was forgotten but whose bytes
                // the initialization record holds was written all the same.
                || memory.has_initialized_bytes_at(&source_field, field.program_type().byte_width())
        });
        if union_initialized {
            continue;
        }
        for field in union.fields() {
            let source_field = union_source.offset_by_layout(field.offset());
            if uninitialized_aggregate_copy_source_cell(memory, &source_field, field.program_type())
            {
                return true;
            }
        }
    }
    false
}

/// Mirrors the silent skip in `copy_aggregate_fields`: no source cell, bytes
/// the initialization record does not hold, and not a zeroed heap address.
/// Reading such a cell is a read of uninitialized
/// storage when the address is a live local or an uninitialized heap cell;
/// anything else (external or symbolic memory) reads back as an unconstrained
/// symbolic load rather than stale storage.
pub(super) fn uninitialized_aggregate_copy_source_cell(
    memory: &SymbolicMemory,
    source_field: &Address,
    element_type: ProgramType,
) -> bool {
    // A narrower cell at the field's address wrote only its own bytes.
    if memory
        .known_value(source_field)
        .is_some_and(|value| value.byte_width() >= element_type.byte_width())
        || memory.has_initialized_bytes_under(
            source_field,
            element_type.byte_width(),
            &PureFactContext::new(),
        )
    {
        return false;
    }
    if memory.is_zeroed_heap_address(
        source_field,
        element_type.byte_width(),
        &PureFactContext::new(),
    ) {
        return false;
    }
    memory.may_read_uninitialized_object(source_field, element_type.byte_width())
        || memory.is_uninitialized_heap_address(
            source_field,
            element_type.byte_width(),
            &PureFactContext::new(),
        )
        || (source_field.base.is_local_block()
            && memory.access_in_bounds(source_field, element_type.byte_width()))
}

/// Whether a copy's source field is storage of this memory that holds no
/// value the copy can carry: a block it allocates (not symbolic or temporary
/// storage), in bounds, with no cached value or zero guarantee (the callers
/// ask those first) and with bytes the initialization record does not hold.
/// The copy skips such a field, and `aggregate_copy_reads_uninitialized`
/// has already refused it where it is uninitialized. A field whose cached
/// value was forgotten (by a store the facts could not place, or a loop,
/// call or join havoc) but whose bytes the record holds was written all the
/// same: the copy carries its unknown value as the typed load of the source,
/// as for external storage, so the destination is initialized too.
pub(super) fn aggregate_copy_source_holds_nothing(
    memory: &SymbolicMemory,
    source_field: &Address,
    element_type: ProgramType,
) -> bool {
    // Static storage is initialized for the whole run: a field function entry
    // left without a cell holds its entry value, which the copy carries.
    memory.has_block(&source_field.base)
        && !source_field.base.is_static_storage_block()
        && !matches!(
            source_field.base,
            AddressBase::Symbolic(_) | AddressBase::Temporary(_)
        )
        && memory.access_in_bounds(source_field, element_type.byte_width())
        && !memory.has_initialized_bytes_under(
            source_field,
            element_type.byte_width(),
            &PureFactContext::new(),
        )
}

/// Every aggregate-copy path goes through this wrapper so a copy from
/// uninitialized source storage is reported as an uninitialized read instead
/// of silently keeping the destination's old value. The raw
/// `copy_aggregate_fields` is deliberately module-private; new call sites in
/// other modules must use this checked form.
///
/// `site` is the point the copy reads at: the point the atomic region that
/// makes the copy began at, before any of its staged steps. `assumptions`
/// decide which cached cells the destination's bytes may overlap.
pub(in crate::kernel) fn copy_aggregate_fields_checked_at(
    state: &ExecutionState,
    site: &ProgramPoint,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Result<SymbolicMemory, UndefinedBehavior> {
    // Caller storage predates this function's locals. Earlier field stores
    // into the local destination leave the caller's array bytes intact.
    let naming = (source.base == AddressBase::ExternalArgument
        && destination.base.is_local_block())
    .then_some(site);
    copy_aggregate_fields_checked_from(
        state.memory().clone(),
        site,
        source,
        destination,
        layout,
        naming,
        Some(state.resources()),
        assumptions,
    )
}

#[cfg(test)]
pub(in crate::kernel) fn copy_aggregate_fields_checked(
    site: &ProgramPoint,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
) -> Result<SymbolicMemory, UndefinedBehavior> {
    copy_aggregate_fields_checked_from(
        site.seen_memory().memory().clone(),
        site,
        source,
        destination,
        layout,
        None,
        None,
        &PureFactContext::new(),
    )
}

/// Record as written each member of `source` that a fact, such as a callee's
/// `ensures defined(p->x)`, says is `defined` in `memory` at `site`. The copy
/// then carries the member's value, as it does for one this function wrote.
///
/// This relies on written bytes staying written: a fact is held only for the
/// memory it names, and a call that may give storage back unwritten ends it.
pub(super) fn record_defined_members(
    mut memory: SymbolicMemory,
    site: &ProgramPoint,
    source: &Address,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> SymbolicMemory {
    if !assumptions.has_memory_read_defined_facts() {
        return memory;
    }
    // The facts are about the memory the copy reads, not one with marks.
    let read = memory.clone();
    for field in layout.fields() {
        let Some((element, count)) = aggregate_copy_elements(field.program_type()) else {
            continue;
        };
        let (start, width) = (
            source.offset_by_layout(field.offset()),
            element.byte_width(),
        );
        // A written member needs no fact, and a large array is decided by its
        // initialization record alone, as for a call's inputs.
        if count > super::call_initialization::DEFINED_EVIDENCE_ELEMENT_LIMIT
            || read.has_initialized_bytes_under(&start, width * count, &PureFactContext::new())
        {
            continue;
        }
        for index in 0..count {
            let member = start.offset_by_bytes(index * width);
            if uninitialized_aggregate_copy_source_cell(&read, &member, element)
                && assumptions.has_memory_read_defined_evidence(
                    &read,
                    site.path_link(),
                    &member,
                    element,
                )
            {
                memory = memory.with_initialized_object(&member, width);
            }
        }
    }
    memory
}

fn copy_aggregate_fields_checked_from(
    memory: SymbolicMemory,
    site: &ProgramPoint,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
    naming: Option<&ProgramPoint>,
    resources: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> Result<SymbolicMemory, UndefinedBehavior> {
    if let Some(bytes) = layout.bit_field_bytes.as_deref() {
        return memory.copy_local_bit_field_record(
            source,
            destination,
            layout.size_bytes(),
            bytes,
            layout.fields(),
        );
    }
    let memory = record_defined_members(memory, site, source, layout, assumptions);
    if aggregate_copy_reads_uninitialized(&memory, source, layout)
        || aggregate_copy_meets_unwritten_storage(
            &memory,
            site.path_link(),
            source,
            layout,
            resources,
            assumptions,
        )
    {
        return Err(UndefinedBehavior::UninitializedRead);
    }
    Ok(copy_aggregate_fields_from(
        memory,
        site,
        source,
        destination,
        layout,
        naming,
        assumptions,
    ))
}

// Module-private on purpose: cross-module aggregate copies must go through
// `copy_aggregate_fields_checked` so the uninitialized-source read is always
// reported. Actual call arguments are checked before binding; entry proof
// images use the raw form because their incoming aggregate values are evaluated.
/// `site` is the point the copy reads `memory` at.
pub(super) fn copy_aggregate_fields(
    memory: SymbolicMemory,
    site: &ProgramPoint,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
) -> SymbolicMemory {
    copy_aggregate_fields_from(
        memory,
        site,
        source,
        destination,
        layout,
        None,
        &PureFactContext::new(),
    )
}

/// The bytes of `layout` that belong to no field and no union, as offsets and
/// lengths in order.
pub(in crate::kernel) fn padding_gaps(layout: &AggregateLayout) -> Vec<(u32, u32)> {
    let Some(size) = layout.size().bytes() else {
        return Vec::new();
    };
    let unions = layout
        .unions()
        .iter()
        .map(|union| (union.offset_bytes(), union.size_bytes()));
    let mut spans = layout
        .fields()
        .iter()
        .map(|field| (field.offset_bytes(), field.program_type().byte_width()))
        .chain(unions)
        .collect::<Vec<_>>();
    spans.sort_unstable();
    spans.push((size, 0));
    let mut end = 0;
    let mut gaps = Vec::new();
    for (start, width) in spans {
        if start > end {
            gaps.push((end, start - end));
        }
        end = end.max(start + width);
    }
    gaps
}

/// The padding bytes a struct assignment leaves written, whichever object's
/// each one keeps. A local's own padding starts unwritten and assignment
/// writes none of it.
fn padding_written_on_both_sides(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
    assumptions: &PureFactContext,
) -> Vec<u32> {
    /// Longer gaps are taken as unwritten.
    const GAP_LIMIT: u32 = 64;
    if destination.base.is_local_block()
        || super::unwritten_overlap::base_spellings(destination, assumptions)
            .iter()
            .any(|name| name.base.is_local_block())
    {
        return Vec::new();
    }
    let written = |object: &Address, byte: u32| {
        crate::instrumentation::record_deterministic_work(1);
        let at = MemoryRange::of_access(
            &object.offset_by_bytes(byte),
            crate::kernel::AccessExtent::Bytes(1),
        );
        super::call_initialization::memory_range_is_initialized(
            memory,
            point,
            &at,
            None,
            None,
            assumptions,
        )
    };
    padding_gaps(layout)
        .into_iter()
        .filter(|&(_, bytes)| bytes <= GAP_LIMIT)
        .flat_map(|(offset, bytes)| offset..offset + bytes)
        .filter(|&byte| written(source, byte) && written(destination, byte))
        .collect()
}

/// Read uncached source fields at `naming` when the caller supplies its
/// point before argument preparation, or at `site` where the copy began.
///
/// Each field is an ordinary store: it drops every cached cell its bytes may
/// overlap, in the destination or in storage that may alias it, and it writes
/// the source's value or, where the source caches none of the field's type,
/// the field's read at the source point. A field is never skipped, which
/// would leave the destination's previous contents readable.
pub(super) fn copy_aggregate_fields_from(
    mut memory: SymbolicMemory,
    site: &ProgramPoint,
    source: &Address,
    destination: &Address,
    layout: &AggregateLayout,
    naming: Option<&ProgramPoint>,
    assumptions: &PureFactContext,
) -> SymbolicMemory {
    // Read every source field before the copy, including union views copied
    // after ordinary destination fields have been stored.
    let source_memory = memory.clone();
    let source_point = naming.unwrap_or(site);
    // The copy may leave any value in the padding. One write of the whole
    // object says so, and the fields are stored over it.
    if let Some(size) = layout.size().bytes()
        && let Some(padding) = ObjectPadding::of_gaps(size, padding_gaps(layout))
    {
        let written = padding_written_on_both_sides(
            &source_memory,
            site.path_link(),
            source,
            destination,
            layout,
            assumptions,
        );
        memory = memory.forget_object_values(destination, size, &padding, &written, assumptions);
    }
    for field in layout.fields() {
        if let Some((element, count)) = field.program_type().flat_array_parts()
            && element.supports_scalar_array_write(true)
        {
            let source_field = source.offset_by_layout(field.offset());
            let target_field = destination.offset_by_layout(field.offset());
            let point = Some(naming.unwrap_or(site));
            if let Ok(copied) = memory.clone().write_scalar_array_region_at(
                &target_field,
                element,
                count,
                ProgramValue::typed_pointer(source_field, element.ptr()),
                true,
                false,
                assumptions,
                point,
            ) {
                memory = copied;
                continue;
            }
            // Forgotten initialized values stay an immutable typed state,
            // without generating one load for each element of the field.
            if let Ok(copied) = memory.clone().write_scalar_array_state_at(
                &target_field,
                element,
                count,
                ProgramValue::typed_pointer(source.offset_by_layout(field.offset()), element.ptr()),
                true,
                false,
                assumptions,
                point,
            ) {
                memory = copied;
                continue;
            }
        }

        let ty = field.program_type();
        let (element_type, element_count) = aggregate_copy_elements(ty)
            .expect("a struct field's type, or its array's element type, has values");
        // A proof's by-value input is copied from its own undeclared storage:
        // each element is its read at entry, and one run holds them all.
        if element_count > 1
            && element_type.is_numeric_scalar()
            && source == destination
            && destination.base.is_local_block()
            && !source_memory.has_block(&destination.base)
        {
            let array = destination.offset_by_layout(field.offset());
            let width = element_type.byte_width();
            memory = memory
                .with_seeded_cells_at(
                    array.clone(),
                    width,
                    element_type,
                    0,
                    element_count,
                    source_point.clone(),
                )
                .with_initialized_object(&array, element_count * width);
            continue;
        }
        for index in 0..element_count {
            // A scalar field is at its offset, a symbolic layout's term
            // included; an array's elements are at byte offsets.
            let (source_field, destination_field) = if element_count == 1 {
                (
                    source.offset_by_layout(field.offset()),
                    destination.offset_by_layout(field.offset()),
                )
            } else {
                let element_offset = field
                    .offset_bytes()
                    .checked_add(
                        index
                            .checked_mul(element_type.byte_width())
                            .expect("validated aggregate field offset"),
                    )
                    .expect("validated aggregate field offset");
                (
                    source.offset_by_bytes(element_offset),
                    destination.offset_by_bytes(element_offset),
                )
            };
            // A cell of another width, such as one character written into an
            // `int` field, is not the field's value.
            let known = source_memory.known_retained_value(&source_field);
            let holds_other_width = known
                .as_ref()
                .is_some_and(|value| value.byte_width() != element_type.byte_width());
            if let Some(value) = known.filter(|_| !holds_other_width) {
                let value = copied_cell_value(value, source_point, &source_field);
                let value = copied_member(element_type, value, source_point, &source_field);
                memory = memory.store_retained_invalidating_with_context(
                    destination_field,
                    value,
                    assumptions,
                );
                continue;
            }
            let zeroed = !holds_other_width
                && source_memory.is_zeroed_heap_address(
                    &source_field,
                    element_type.byte_width(),
                    &PureFactContext::new(),
                );
            // Every copy into storage that already holds values refused such
            // a source; a fresh object's field stays unwritten.
            if !zeroed
                && aggregate_copy_source_holds_nothing(&source_memory, &source_field, element_type)
            {
                continue;
            }
            let value = (|| {
                if zeroed {
                    return match element_type {
                        ProgramType::Int8 => Some(int8(0)),
                        ProgramType::Int16 => Some(int16(0)),
                        ProgramType::Int32 => Some(int32(0)),
                        ProgramType::UInt8 => Some(uint8(0)),
                        ty if ty.is_object_pointer() => {
                            Some(ProgramValue::typed_pointer(Address::null(), element_type))
                        }
                        ProgramType::UInt16 => Some(uint16(0)),
                        ProgramType::UInt32 => Some(uint32(0)),
                        ProgramType::Int64 => Some(ProgramValue::int64_literal(0)),
                        ProgramType::UInt64 => Some(ProgramValue::uint64_literal(0)),
                        ProgramType::Float32 => Some(crate::kernel::float32(
                            crate::kernel::FloatWord::int32_bits(0),
                        )),
                        ProgramType::Float64 => Some(crate::kernel::float64(
                            crate::kernel::FloatWord::uint64_bits(0),
                        )),
                        _ => None,
                    };
                }
                match element_type {
                    ProgramType::Int8
                    | ProgramType::UInt8
                    | ProgramType::Int16
                    | ProgramType::UInt16
                    | ProgramType::Int32
                    | ProgramType::UInt32
                    | ProgramType::Int64
                    | ProgramType::UInt64
                    | ProgramType::Float32
                    | ProgramType::Float64 => {
                        let read = aggregate_field_load(
                            source_point,
                            naming,
                            &source_field,
                            element_type,
                        )?;
                        // A copied word still represents the pointer it holds.
                        crate::kernel::eval::complete_loaded_word(
                            crate::kernel::cell_run_value(element_type, read),
                            source_point,
                            &source_field,
                        )
                        .ok()
                    }
                    ty if ty.is_object_pointer() => {
                        // Keep the caller's entry version or the complete
                        // typed store that supplies this pointer.
                        naming
                            .and_then(|point| {
                                crate::kernel::eval::point_named_pointer_cell_read(
                                    point,
                                    &source_field,
                                    element_type,
                                )
                            })
                            .map(ProgramValue::Pointer)
                            .or_else(|| {
                                // The copy reads the source at its point.
                                crate::kernel::eval::symbolic_storage_cell_value(
                                    source_point,
                                    &source_field,
                                    element_type,
                                )
                            })
                    }
                    ProgramType::Parameter(parameter) => {
                        let point = naming
                            .and_then(|point| {
                                point.ordinary_typed_version(&source_field, element_type)
                            })
                            .or_else(|| {
                                source_point.unchanged_since_extent(
                                    &source_field,
                                    crate::kernel::AccessExtent::of_type(element_type),
                                )
                            })
                            .unwrap_or_else(|| source_point.clone().for_exact_read());
                        Some(crate::kernel::AlgebraicTermNode::parameter_load_at(
                            point,
                            source_field.clone(),
                            parameter,
                        ))
                    }
                    _ => None,
                }
            })()
            .or_else(|| {
                crate::kernel::eval::symbolic_storage_cell_value(
                    source_point,
                    &source_field,
                    element_type,
                )
            });
            if let Some(value) = value {
                let value = copied_member(element_type, value.into(), source_point, &source_field);
                memory = memory.store_retained_invalidating_with_context(
                    destination_field,
                    value,
                    assumptions,
                );
            }
        }
    }
    for union in layout.unions() {
        let source_union = source.offset_by_bytes(union.offset_bytes());
        let destination_union = destination.offset_by_bytes(union.offset_bytes());
        let views = union
            .fields()
            .iter()
            .filter_map(|field| {
                let source_field = source_union.offset_by_layout(field.offset());
                copy_retained_aggregate_union_member(
                    &source_memory,
                    &source_field,
                    field.program_type(),
                    source_point,
                    naming,
                )
                .map(|value| {
                    (
                        destination_union.offset_by_layout(field.offset()),
                        field.program_type(),
                        value,
                    )
                })
            })
            .collect();
        memory = memory.store_retained_union_views(
            destination_union,
            union.size_bytes(),
            views,
            assumptions,
        );
    }
    memory
}

/// The value a copy stores for a `member`-typed field: a `_Bool` member may
/// carry a byte that is no value of its type.
fn copied_member(
    member: ProgramType,
    value: ExecutionValue,
    source_point: &ProgramPoint,
    source_field: &Address,
) -> ExecutionValue {
    if member != ProgramType::Bool {
        return value;
    }
    crate::kernel::eval::copied_boolean_member(source_point, source_field, value)
}

/// The cell a copy writes for a field whose source cell holds `value`. A
/// 64-bit word that is itself a read keeps the pointer its bytes represent, as
/// reading the field and storing it does.
fn copied_cell_value(
    value: ExecutionValue,
    source_point: &ProgramPoint,
    source_field: &Address,
) -> ExecutionValue {
    let word = match value.native().as_ref() {
        ProgramValue::Int64(bits) if bits.written_read().is_some() => {
            ProgramValue::Int64(bits.clone())
        }
        ProgramValue::UInt64(bits) if bits.written_read().is_some() => {
            ProgramValue::UInt64(bits.clone())
        }
        _ => return value,
    };
    crate::kernel::eval::complete_loaded_word(word, source_point, source_field)
        .map_or(value, ExecutionValue::Native)
}

fn aggregate_field_load(
    source: &ProgramPoint,
    naming: Option<&ProgramPoint>,
    field: &Address,
    element_type: ProgramType,
) -> Option<crate::kernel::WrittenMachineRead> {
    if let Some(read) = naming
        .and_then(|point| crate::kernel::eval::point_named_cell_read(point, field, element_type))
    {
        return Some(read);
    }
    let kind = LoadKind::of_type(element_type)?;
    let version = source
        .point_for_read(field, kind)
        .unwrap_or_else(|| source.clone().for_exact_read());
    crate::kernel::eval::record_read_access_width(&version, field, kind, element_type.byte_width());
    Some(crate::kernel::WrittenMachineRead::named(
        version,
        Box::new(field.clone()),
        kind,
    ))
}

fn copy_retained_aggregate_union_member(
    memory: &SymbolicMemory,
    source_field: &Address,
    element_type: ProgramType,
    source_point: &ProgramPoint,
    naming: Option<&ProgramPoint>,
) -> Option<ExecutionValue> {
    if let Some(value) = memory.known_retained_union_value(source_field, element_type) {
        return Some(value);
    }
    if let Some(value) = memory.known_retained_value(source_field)
        && element_type.accepts(&value.native())
    {
        return Some(value);
    }
    if memory.is_zeroed_heap_address(
        source_field,
        element_type.byte_width(),
        &PureFactContext::new(),
    ) {
        return zero_union_member_value(element_type).map(Into::into);
    }
    if aggregate_copy_source_holds_nothing(memory, source_field, element_type) {
        return None;
    }
    if element_type.is_object_pointer() {
        return naming
            .and_then(|point| {
                crate::kernel::eval::point_named_pointer_cell_read(
                    point,
                    source_field,
                    element_type,
                )
            })
            .map(ProgramValue::Pointer)
            .or_else(|| {
                crate::kernel::eval::symbolic_storage_cell_value(
                    source_point,
                    source_field,
                    element_type,
                )
            })
            .map(Into::into);
    }
    let value = match element_type {
        ProgramType::Int32 | ProgramType::UInt8 => {
            let load = aggregate_field_load(source_point, naming, source_field, element_type)?;
            crate::kernel::cell_run_value(element_type, load)
        }
        ProgramType::Pointer(interned!(ProgramType::Function(_))) => {
            // The function pointer is carried as a word, but all its bytes
            // must be unchanged for two reads to name the same value.
            let version = source_point
                .unchanged_since(source_field, element_type.byte_width())
                .unwrap_or_else(|| source_point.clone().for_exact_read());
            let read = crate::kernel::WrittenMachineRead::named(
                version,
                Box::new(source_field.clone()),
                LoadKind::Int32,
            );
            let index = read.producer(MachineIntegerType::Int32);
            let pointer = source_field.with_offset(AddressOffset::int32_scaled(
                SharedAddressOffset::exact_index(&index),
                1,
            ));
            ProgramValue::typed_pointer(pointer, element_type)
        }
        _ => return None,
    };
    Some(value.into())
}
