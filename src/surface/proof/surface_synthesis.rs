use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::{CompareRelation, MachineIntegerType, MachineOperandView, OverflowOperation};
use crate::kernel::{KernelTerm, MachineBinaryOp, WrittenMachineRead};
use crate::kernel::{OffsetTree as _, OffsetView};
use crate::languages::interface::ImportedParameter;

#[cfg(test)]
mod tests;

pub(super) mod folds;
mod matches;
mod pointer_indices;
mod pointer_names;
mod slices;
pub(in crate::surface) use slices::raise_program_slice_operation;

use crate::kernel::program_local_source_name as surface_local_name;
use crate::surface::diagnostics::has_surface_iterator_binding;

const SURFACE_SYNTHESIS_WORK_LIMIT: usize = 16_384;
pub(super) const SURFACE_SYNTHESIS_DEPTH_LIMIT: usize = 128;

#[derive(Clone, Copy)]
struct SurfaceSynthesisBudget {
    remaining_work: usize,
    depth: usize,
    exhausted_category: Option<&'static str>,
}

type IteratedProjections =
    std::sync::Arc<BTreeMap<String, std::sync::Arc<crate::kernel::IteratedProjection>>>;

thread_local! {
    static SYNTHESIS_ITERATED_PROJECTIONS: std::cell::RefCell<Option<IteratedProjections>> =
        const { std::cell::RefCell::new(None) };
}

pub(super) struct IteratedProjectionScope(Option<IteratedProjections>);

impl IteratedProjectionScope {
    pub(super) fn enter(resources: Option<&ResourceEnvironment>) -> Self {
        Self(SYNTHESIS_ITERATED_PROJECTIONS.with(|slot| {
            slot.replace(resources.map(|resources| resources.iterated_projections.clone()))
        }))
    }
}

impl Drop for IteratedProjectionScope {
    fn drop(&mut self) {
        SYNTHESIS_ITERATED_PROJECTIONS.with(|slot| slot.replace(self.0.take()));
    }
}

thread_local! {
    static STRUCTURAL_GOAL_SYNTHESIS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static SYNTHESIS_QUALIFIED_SOURCES: std::cell::RefCell<Option<SurfacePropositionMap>> = const { std::cell::RefCell::new(None) };
    static SYNTHESIS_ENTRY_STATE: std::cell::RefCell<Option<ExecutionState>> = const { std::cell::RefCell::new(None) };
    static SYNTHESIS_RESULT_POINTER: std::cell::RefCell<Option<crate::kernel::Pointer>> = const { std::cell::RefCell::new(None) };
    static SYNTHESIS_RESULT_VARIABLE: std::cell::Cell<Option<(Variable, ProgramType)>> = const { std::cell::Cell::new(None) };
    static SYNTHESIS_RESULT_TERM: std::cell::RefCell<Option<crate::kernel::KernelTerm>> = const { std::cell::RefCell::new(None) };
    static SYNTHESIS_PROGRAM_FUNCTIONS: std::cell::RefCell<Option<ExecutionEnvironment>> = const { std::cell::RefCell::new(None) };
    /// A second reference state, named by its own recorded program point selector
    /// rather than by `old(...)`. A loop back edge needs this: the iteration
    /// entry is neither the function entry nor the current state, and the
    /// ranking members compare the two ends of one iteration.
    static SYNTHESIS_REFERENCE_STATE: std::cell::RefCell<Option<(ExecutionState, ProgramPointSelector)>> = const { std::cell::RefCell::new(None) };
    /// The mints of the path the outermost proposition is raised against:
    /// where every part of it looks a model-field value's origin up.
    static SYNTHESIS_PATH_MINTS: std::cell::RefCell<Option<crate::kernel::MintLog>> = const { std::cell::RefCell::new(None) };
    /// The proof's recorded points. A load registered in a memory that
    /// neither the spelled state nor the entry state reads is spelled at the
    /// point whose memory reads it, found by
    /// [`RecordedStates::point_reading_memory`].
    static SYNTHESIS_RECORDED_POINTS: std::cell::RefCell<Option<RecordedStates>> = const { std::cell::RefCell::new(None) };
    /// While a recorded cell's term is spelled in its point's state: the
    /// term's held fingerprint and the cell that held it there, so a local
    /// aggregate's field is placed by that cell's address.
    static SYNTHESIS_RECORDED_HOLDING_CELL: std::cell::RefCell<Option<(u64, crate::kernel::Address)>> = const { std::cell::RefCell::new(None) };
    /// The entry of the region whose footprint the proposition being raised
    /// places a resource in (`contains(X, R.footprint)`): an instance in `X`
    /// that region consumed or changed is spelled `at(R.entry, b)`.
    static SYNTHESIS_FOOTPRINT_ENTRY: std::cell::RefCell<Option<ProgramPointSelector>> = const { std::cell::RefCell::new(None) };
    static SURFACE_SYNTHESIS_BUDGET: std::cell::RefCell<Option<SurfaceSynthesisBudget>> =
        const { std::cell::RefCell::new(None) };
    static LAST_SURFACE_SYNTHESIS_EXHAUSTION: std::cell::Cell<Option<&'static str>> =
        const { std::cell::Cell::new(None) };
    static SYNTHESIS_ACTIVE_POINTERS: std::cell::RefCell<std::collections::HashSet<PointerSynthesisKey>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
    static SURFACE_SYNTHESIS_BITVECTOR_NESTING: std::cell::Cell<usize> =
        const { std::cell::Cell::new(0) };
    /// The struct layouts synthesis may read memory through for the
    /// function under proof: its automatic struct-pointer locals and its
    /// `void *` parameters cast to a struct in the sidecar, each by C
    /// spelling. A generated obligation over memory reached through one of
    /// them (the loadability of `job->output[k]`, say) has no written
    /// spelling; this is what lets synthesis name that memory as the field
    /// read the source performs.
    static SYNTHESIS_STRUCT_OWNERS: std::cell::RefCell<Option<std::sync::Arc<SynthesisStructOwners>>> =
        const { std::cell::RefCell::new(None) };
    /// The names the source wrote for kernel quantifier binders, when the
    /// proposition being spelled came from lowering a written quantifier.
    /// A synthesized binder takes its written name instead of a generated
    /// generated one, so a proof focused on the synthesized goal names it
    /// the way the source did.
    static SYNTHESIS_BINDER_NAMES: std::cell::RefCell<Option<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>>> =
        const { std::cell::RefCell::new(None) };
}

/// Goal production uses only the selected term's indexed names. Speculative
/// local alias selection belongs to premise search, not every rewrite step.
pub(in crate::surface::proof) fn with_structural_goal_synthesis<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.set(self.0));
        }
    }
    let _restore = Restore(STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.replace(true)));
    f()
}

pub(super) struct SynthesisResultPointerScope(Option<crate::kernel::Pointer>);

impl SynthesisResultPointerScope {
    pub(super) fn enter(pointer: Option<&crate::kernel::Pointer>) -> Self {
        let pointer = pointer.filter(|pointer| !pointer.is_wide()).cloned();
        Self(SYNTHESIS_RESULT_POINTER.with(|slot| slot.replace(pointer)))
    }
}

impl Drop for SynthesisResultPointerScope {
    fn drop(&mut self) {
        SYNTHESIS_RESULT_POINTER.with(|slot| slot.replace(self.0.take()));
    }
}

pub(super) fn with_synthesis_result_variable<T>(
    variable: Option<(Variable, ProgramType)>,
    synthesize: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<(Variable, ProgramType)>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SYNTHESIS_RESULT_VARIABLE.with(|slot| slot.set(self.0));
        }
    }
    let _restore = Restore(SYNTHESIS_RESULT_VARIABLE.with(|slot| slot.replace(variable)));
    synthesize()
}

/// Runs `synthesize` with `term` as the function's returned value: a value
/// that is no bare variable, such as a computed term a Rust function returns.
/// `result` lowers to exactly that term, so it raises as `result`.
pub(super) fn with_synthesis_result_term<T>(
    term: Option<crate::kernel::KernelTerm>,
    synthesize: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<crate::kernel::KernelTerm>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SYNTHESIS_RESULT_TERM.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(SYNTHESIS_RESULT_TERM.with(|slot| slot.replace(term)));
    synthesize()
}

fn synthesis_result_term(term: &crate::kernel::KernelTerm) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode::MemoryLoad;
    // One read of a cell at a version is one observation, though it can
    // have two roots that differ only in whether the point was written
    // (`TODO(M5)` in `integer_node.rs`).
    let same_observation = |result: &crate::kernel::KernelTerm| {
        result == term
            || matches!(
                (result.node(), term.node()),
                (
                    MemoryLoad { point, address, kind, block_payload, .. },
                    MemoryLoad {
                        point: other_point,
                        address: other_address,
                        kind: other_kind,
                        block_payload: other_payload,
                        ..
                    },
                ) if point == other_point
                    && address == other_address
                    && kind == other_kind
                    && block_payload == other_payload
            )
    };
    SYNTHESIS_RESULT_TERM
        .with(|slot| slot.borrow().as_ref().is_some_and(same_observation))
        // Spelled as the contract writes it: bare `result` is the returned
        // value (a program binding of that name is `program::result`).
        .then(|| {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::BindingName::Named("result".into()),
            ))
        })
}

fn synthesis_result_variable(variable: Variable) -> Option<SyntaxTerm> {
    SYNTHESIS_RESULT_VARIABLE
        .with(|slot| slot.get().is_some_and(|(result, _)| result == variable))
        .then(|| {
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                crate::kernel::CONTRACT_RESULT,
            ))
        })
}

/// Name the exact function result even inside a resource viewed before the
/// return. The inner selector makes the result independent of that view.
fn function_result_pointer_name(
    matches: impl FnOnce(&crate::kernel::Pointer) -> bool,
) -> Option<SyntaxTerm> {
    SYNTHESIS_RESULT_POINTER
        .with(|slot| slot.borrow().as_ref().is_some_and(matches))
        .then_some(())?;
    let selector = ProgramPointSelector::from(ProgramPointRef {
        region: CodeRegionRef::Function,
        kind: ProgramPointKind::Exit,
    });
    // Lowering resolves `function.exit` from the completed path's frame.
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            "result".into(),
        ))),
    })
}

/// Runs `synthesize` with `names` as the written names of kernel quantifier
/// binders; see `SYNTHESIS_BINDER_NAMES`. A name is used only where it does
/// not collide with a parameter, a local, or an enclosing binder, and the
/// caller still validates the result by lowering it.
pub(in crate::surface) fn with_synthesis_binder_names<T>(
    names: &std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>,
    synthesize: impl FnOnce() -> T,
) -> T {
    struct Restore(Option<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            SYNTHESIS_BINDER_NAMES.with(|slot| {
                slot.replace(self.0.take());
            });
        }
    }
    let _restore = Restore(SYNTHESIS_BINDER_NAMES.with(|slot| slot.replace(Some(names.clone()))));
    synthesize()
}

#[derive(Default)]
pub(in crate::surface) struct SynthesisStructOwners {
    /// A rigid binder in a Rust function has a program carrier. A pure
    /// theorem can quantify over the same logical sort without one.
    rust: bool,
    locals: BTreeMap<crate::kernel::BindingName, crate::languages::interface::RecordLayout>,
    /// The function's struct layouts by tag: the fields a C name declared
    /// to point to one has.
    structs: crate::languages::c::syntax::DeclarationMap<crate::languages::interface::RecordLayout>,
    /// The nominal layouts a native frontend prepared, by record name: a
    /// symbolic layout's fields are found here by the layout's name.
    prepared_record_layouts:
        std::sync::Arc<BTreeMap<String, crate::languages::interface::RecordLayout>>,
    cast_parameters: BTreeMap<String, (String, crate::languages::interface::RecordLayout)>,
    callback_sources: std::sync::Arc<BTreeMap<crate::kernel::BindingName, syntax::CExpression>>,
    /// The function's global and static arrays by kernel and source name: the source name and
    /// declared shape an element read is spelled with.
    storage_arrays: BTreeMap<crate::kernel::BindingName, ProgramType>,
    storage_scalars: BTreeMap<Address, (crate::kernel::BindingName, ProgramType)>,
    /// The scalar fields of the function's global and static struct objects,
    /// by the address of the field: the object, the field and its type.
    storage_fields: BTreeMap<Address, StorageField>,
    /// Declaration spellings for kernel identifiers in retained C arguments.
    storage_source_names: BTreeMap<String, SyntaxTerm>,
}

impl SynthesisStructOwners {
    pub(super) fn from_theorem_parameters(
        types: &BTreeMap<String, ClickType>,
        resources: Option<&ResourceEnvironment>,
    ) -> Option<std::sync::Arc<Self>> {
        let layouts = resources?.struct_layouts();
        let locals: BTreeMap<_, _> = types
            .iter()
            .filter_map(|(name, ty)| {
                let struct_name = ty.pointed_struct()?;
                Some((name.clone().into(), layouts.get(struct_name)?.clone()))
            })
            .collect();
        (!locals.is_empty()).then(|| {
            std::sync::Arc::new(Self {
                locals,
                ..Self::default()
            })
        })
    }
}

/// A scalar field of a global or static struct object.
struct StorageField {
    object: crate::kernel::BindingName,
    field: String,
    offset: crate::kernel::LayoutOffset,
    ty: ProgramType,
}

/// Installs the function's struct owners for synthesis while the guard
/// lives, restoring the previous scope on drop.
pub(in crate::surface) struct LocalStructLayoutScope(Option<std::sync::Arc<SynthesisStructOwners>>);

impl LocalStructLayoutScope {
    pub(super) fn enter_owners(owners: std::sync::Arc<SynthesisStructOwners>) -> Self {
        Self(SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.replace(Some(owners))))
    }

    pub(in crate::surface) fn enter(
        function: &crate::languages::interface::ImportedFunction,
        block: &FunctionBlock,
    ) -> Self {
        let locals = function
            .local_struct_pointers()
            .filter_map(|(local, struct_name)| {
                Some((local.clone(), function.structs().get(struct_name)?.clone()))
            })
            .collect::<BTreeMap<_, _>>();
        let cast_parameters = block
            .parameter_struct_casts()
            .iter()
            .filter_map(|(parameter, struct_name)| {
                Some((
                    parameter.clone(),
                    (
                        struct_name.clone(),
                        function.structs().get(struct_name)?.clone(),
                    ),
                ))
            })
            .collect::<BTreeMap<_, _>>();
        // The slot index names an array by its source name, or by its
        // kernel name where another object shadows the source name.
        let storage_arrays = function
            .global_arrays()
            .values()
            .filter_map(|array| {
                let spelling = array.complete_c_type()?.to_kernel_type();
                Some([
                    (array.kernel_name().clone(), spelling),
                    (array.name().into(), spelling),
                ])
            })
            .flatten()
            .chain(function.static_arrays().values().flat_map(|array| {
                let spelling = array.interface_type().to_kernel_type();
                [
                    (array.kernel_name().clone(), spelling),
                    (array.name().into(), spelling),
                ]
            }))
            .collect();
        let storage_scalars = function
            .globals()
            .values()
            .map(|global| {
                (
                    SymbolicMemory::global_pointer(global.kernel_name()),
                    (
                        global.kernel_name().clone(),
                        global.interface_type().to_kernel_type(),
                    ),
                )
            })
            .chain(function.static_locals().values().map(|local| {
                (
                    SymbolicMemory::static_pointer(function.name(), local.kernel_name()),
                    (
                        local.kernel_name().clone(),
                        local.interface_type().to_kernel_type(),
                    ),
                )
            }))
            .collect();
        let storage_fields = function
            .global_aggregates()
            .values()
            .map(|object| {
                (
                    SymbolicMemory::global_pointer(object.kernel_name()),
                    object.kernel_name(),
                    object.layout(),
                )
            })
            .chain(function.static_aggregates().values().map(|object| {
                (
                    SymbolicMemory::static_pointer(function.name(), object.kernel_name()),
                    object.kernel_name(),
                    object.layout(),
                )
            }))
            .flat_map(|(pointer, object, layout)| {
                layout
                    .fields()
                    .iter()
                    .filter(|(_, field)| {
                        field.struct_name().is_none() && field.union_name().is_none()
                    })
                    .map(move |(name, field)| {
                        (
                            pointer.offset_by_layout(field.offset()),
                            StorageField {
                                object: object.clone(),
                                field: name.clone(),
                                offset: field.offset(),
                                ty: field.interface_type().to_kernel_type(),
                            },
                        )
                    })
                    .collect::<Vec<_>>()
            })
            .collect();
        let storage_source_names = function
            .globals()
            .values()
            .map(|object| (object.kernel_name(), object.name()))
            .chain(
                function
                    .global_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .global_aggregates()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .global_aggregate_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_locals()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_arrays()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .chain(
                function
                    .static_aggregates()
                    .values()
                    .map(|object| (object.kernel_name(), object.name())),
            )
            .filter_map(|(kernel, source)| {
                Some((
                    kernel.named()?.to_owned(),
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        (source.to_owned()).into(),
                    )),
                ))
            })
            .collect();
        let owners = SynthesisStructOwners {
            rust: block.signature().uses_rust_syntax(),
            storage_source_names,
            storage_scalars,
            storage_fields,
            locals,
            structs: function.structs().clone(),
            prepared_record_layouts: function.prepared_record_layouts().clone(),
            cast_parameters,
            callback_sources: function.callback_statement_sources().clone(),
            storage_arrays,
        };
        Self::enter_owners(std::sync::Arc::new(owners))
    }
}

/// Restore declaration names in one retained call argument. This traverses
/// only that argument and performs indexed name lookups; it never synthesizes
/// an alias from facts or memory history.
pub(in crate::surface) fn source_c_argument(argument: &ProgramExpression) -> ProgramExpression {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners
            .as_ref()
            .expect("call argument has a function source scope");
        crate::surface::lowering::substitute_program_expression(
            argument,
            &owners.storage_source_names,
        )
        .expect("declaration names are C fragments")
    })
}

pub(in crate::surface) fn callback_source_name(name: &str) -> Option<String> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let expression = owners.as_ref()?.callback_sources.get(&name.into())?;
        Some(crate::surface::diagnostics::describe_callback_source(
            expression,
        ))
    })
}

impl Drop for LocalStructLayoutScope {
    fn drop(&mut self) {
        SYNTHESIS_STRUCT_OWNERS.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// One object synthesis may spell field reads through: how its pointer is
/// written, the pointer's value here, and the struct layout at that value.
#[derive(Clone)]
struct StructOwner {
    base: ProgramExpression,
    pointer: crate::kernel::Pointer,
    layout: crate::languages::interface::RecordLayout,
}

/// The cast `void *` parameters, with their argument values, and the
/// struct-pointer locals present in this state. Declared struct-pointer
/// parameters keep their own parameter-based spelling paths.
fn struct_owners(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<StructOwner> {
    let Some(owners) = SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.borrow().clone()) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some((struct_name, layout)), Some(base)) = (
            owners.cast_parameters.get(parameter.name()),
            argument.pointer_literal(),
        ) else {
            continue;
        };
        found.push(StructOwner {
            base: parameter_struct_cast(parameter, struct_name, layout),
            pointer: base.clone(),
            layout: layout.clone(),
        });
    }
    for (name, value) in state.locals().object_values() {
        // A C name declared to point to a struct reads that struct's fields,
        // whatever its value's carrier (`binding_pointer_type`).
        let layout = match declared_struct_pointer(name) {
            Some(tag) => owners.structs.get(tag),
            None => owners.locals.get(name),
        };
        if let (Some(layout), Some(base)) = (layout, value.pointer()) {
            found.push(StructOwner {
                base: ProgramExpression::Variable(surface_local_name(name)),
                pointer: base.clone(),
                layout: layout.clone(),
            });
        }
    }
    found
}

/// The declared sidecar cast of a `void *` parameter, `(parameter as
/// (struct S *))`, together with its checked stride.
fn parameter_struct_cast(
    parameter: &crate::languages::interface::ImportedParameter,
    struct_name: &str,
    layout: &crate::languages::interface::RecordLayout,
) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(ProgramExpression::Variable(
            crate::surface::surface_parameter_binding(parameter.binding_name()),
        )),
        target_type: ProgramType::struct_type(struct_name).ptr(),
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: layout.size().bytes(),
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    }
}

/// `expression` spelled through its parameter's declared struct cast when
/// it names a cast `void *` parameter but `pointer`, the value it stands
/// for, has the cast's struct-pointer type rather than the parameter's own:
/// such a value is the parameter read through `(parameter as (struct S *))`.
fn spelled_through_parameter_cast(
    expression: SyntaxTerm,
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
) -> SyntaxTerm {
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = &expression else {
        return expression;
    };
    let Some(tag) = pointer
        .program_type()
        .pointee()
        .and_then(ProgramType::struct_name)
    else {
        return expression;
    };
    let Some(owners) = SYNTHESIS_STRUCT_OWNERS.with(|slot| slot.borrow().clone()) else {
        return expression;
    };
    let cast = parameter_binding
        .parameters
        .iter()
        .find(|parameter| {
            crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
        })
        .and_then(|parameter| {
            let (struct_name, layout) = owners.cast_parameters.get(parameter.name())?;
            (tag == struct_name).then(|| parameter_struct_cast(parameter, struct_name, layout))
        });
    match cast {
        Some(cast) => SyntaxTerm::ProgramExpression(cast),
        None => expression,
    }
}

/// A program parameter or local raised as a Surface operand: `program::name`
/// where its name is also a Click value (`result`, `iterations`), so it
/// lowers to the program's binding rather than that value; otherwise the
/// C expression itself. Only a caller that knows `expression` names a
/// program binding uses this: the same name can also carry the contract
/// result.
fn program_operand(expression: ProgramExpression) -> SyntaxTerm {
    match &expression {
        ProgramExpression::Variable(name) if crate::surface::is_click_value_name(name.clone()) => {
            SyntaxTerm::ProgramBinding(name.to_string())
        }
        _ => SyntaxTerm::ProgramExpression(expression),
    }
}

fn owner_field_pointer(
    base: &ProgramExpression,
    offset: impl Into<crate::kernel::LayoutOffset>,
) -> ProgramExpression {
    let offset = offset.into();
    if offset.bytes() == Some(0) {
        base.clone()
    } else {
        ProgramExpression::PointerOffsetBytes {
            pointer: Box::new(base.clone()),
            bytes: offset,
        }
    }
}

/// The address the parser lowers a written member read `base->field` to:
/// the field's place, narrowed to the field as the C frontend's member
/// address is. A raised field read lowers through this address, so it must
/// be the parser's; a pointer converted from the field's word checks its
/// complete read against it.
fn owner_member_pointer(
    base: &ProgramExpression,
    field: &crate::languages::interface::RecordField,
) -> ProgramExpression {
    let pointer = owner_field_pointer(base, field.offset());
    if field.byte_width() == 0 {
        return pointer;
    }
    ProgramExpression::Subobject {
        pointer: Box::new(pointer),
        width: field.byte_width(),
    }
}

/// A range base synthesis can name: a parameter or local by its spelling,
/// or a pointer field read through a struct-pointer parameter or local.
struct NamedRangeBase {
    lowered: ProgramExpression,
    surface: SyntaxTerm,
    pointer: crate::kernel::Pointer,
    width: u32,
}

fn range_struct_owners(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<StructOwner> {
    let mut owners: Vec<StructOwner> = Vec::new();
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        // A parameter's name spells its entry value only while its local
        // still holds that value; a loop that reassigns it holds another.
        let name = crate::surface::surface_parameter_binding(parameter.binding_name());
        if !parameter_names_its_argument(&name, argument, state) {
            continue;
        }
        if let (Some(layout), Some(base)) = (parameter.struct_layout(), argument.pointer_literal())
            && parameter_names_its_argument(
                &crate::surface::surface_parameter_binding(parameter.binding_name()),
                argument,
                state,
            )
        {
            owners.push(StructOwner {
                base: ProgramExpression::Variable(name),
                pointer: base.clone(),
                layout: layout.clone(),
            });
        }
    }
    owners.extend(struct_owners(parameter_binding, state));
    owners
}

/// Spell a byte span inside a declared struct as an exact field slot. A
/// shorter span excludes the field's padding, so it needs an explicit byte
/// pointer instead; a range on the struct pointer would count whole structs.
fn synthesize_struct_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let bytes = bytes.word32_constant()?;
    for owner in range_struct_owners(parameter_binding, state) {
        let Some(start) = base
            .shared_element_index_from_base_with_width(&owner.pointer, 1)
            .and_then(|index| index.operand_view().word32_constant())
        else {
            continue;
        };
        let Some(end) = start.checked_add(bytes).filter(|end| {
            // A symbolic size bounds nothing here: the span is spelled
            // from the owner's address either way.
            let size = owner.layout.size().bytes();
            size.is_none_or(|size| *end <= size)
        }) else {
            continue;
        };
        for (name, field) in owner.layout.fields() {
            if field.offset().bytes() != Some(start) {
                continue;
            }
            if Some(end) != owner.layout.field_slot_end(field)
                || field.array_shape().is_some()
                || matches!(
                    field.interface_type(),
                    InterfaceType::Struct(_) | InterfaceType::Union(_) | InterfaceType::Array(..)
                )
            {
                continue;
            }
            let width = field.interface_type().to_kernel_type().byte_width();
            if width == 0 || !start.is_multiple_of(width) || !end.is_multiple_of(width) {
                continue;
            }
            return Some(SyntaxProposition::Loadable {
                segment: ContractSegment {
                    element_type: None,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: owner.base,
                    start: ProgramExpression::value(int32(start / width)),
                    end: ProgramExpression::value(int32(end / width)),
                    surface: ContractSegmentSurface::Field {
                        base: None,
                        name: name.clone(),
                        ty: Some(field.interface_type().to_kernel_type()),
                    },
                },
            });
        }
        let cast = ProgramExpression::Cast {
            expression: Box::new(owner.base),
            target_type: ProgramType::UInt8.ptr(),
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        };
        let start = ProgramExpression::value(int32(start));
        let end = ProgramExpression::value(int32(end));
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: cast.clone(),
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: SyntaxTerm::ProgramExpression(cast),
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    None
}

/// Pointer-typed fields of struct-pointer parameters and locals whose cell
/// currently holds a data pointer, spelled as the field read. The struct
/// layouts come from the parameter declarations and the installed local
/// layout scope; the pointer values come from this state's memory.
fn field_pointer_bases(
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Vec<NamedRangeBase> {
    let owners = range_struct_owners(parameter_binding, state);
    let mut bases = Vec::new();
    for owner in owners {
        for (field_name, field) in owner.layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            let Some(width) = value_type.pointee_width() else {
                continue;
            };
            if width == 0 {
                continue;
            }
            let field_pointer = owner.pointer.offset_by_layout(field.offset());
            let loaded = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(loaded)) => loaded,
                // Contract memory can keep a pointer field as the
                // pointer-width load of the field: the pointer it names is
                // that read.
                ExpressionOutcome::Value(ProgramValue::Int32(value)) => {
                    let Some(pointer) = Address::loaded_from_operand(value.operand_view()) else {
                        continue;
                    };
                    let ProgramValue::Pointer(loaded) =
                        ProgramValue::typed_pointer(pointer, value_type)
                    else {
                        continue;
                    };
                    loaded
                }
                _ => continue,
            };
            let lowered = ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&owner.base, field)),
                value_type,
                volatile: false,
                pointee_constant: false,
                access_class: None,
                source: Default::default(),
            };
            bases.push(NamedRangeBase {
                surface: SyntaxTerm::Field {
                    base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
                    field: field_name.clone(),
                    field_type: Some(field.interface_type()),
                    lowered: lowered.clone(),
                    offset_bytes: field.offset(),
                },
                lowered,
                pointer: loaded,
                width,
            });
        }
    }
    bases
}

fn named_range_bases(
    parameter_binding: ParameterBinding<'_>,
    state: Option<&ExecutionState>,
    full_state: &ExecutionState,
) -> Vec<NamedRangeBase> {
    let mut bases = named_pointer_bases(parameter_binding, state)
        .map(|(lowered, pointer, width)| NamedRangeBase {
            surface: SyntaxTerm::ProgramExpression(lowered.clone()),
            lowered,
            pointer,
            width,
        })
        .collect::<Vec<_>>();
    bases.extend(field_pointer_bases(parameter_binding, full_state));
    bases
}

pub(super) struct ProgramFunctionSynthesisScope(Option<ExecutionEnvironment>);

impl ProgramFunctionSynthesisScope {
    pub(super) fn enter(environment: &ExecutionEnvironment) -> Self {
        Self(SYNTHESIS_PROGRAM_FUNCTIONS.with(|slot| slot.replace(Some(environment.clone()))))
    }
}

impl Drop for ProgramFunctionSynthesisScope {
    fn drop(&mut self) {
        SYNTHESIS_PROGRAM_FUNCTIONS.with(|slot| slot.replace(self.0.take()));
    }
}

pub(super) struct QualifiedSynthesisScope(Option<SurfacePropositionMap>);

impl QualifiedSynthesisScope {
    pub(super) fn enter(sources: &SurfacePropositionMap) -> Self {
        Self(SYNTHESIS_QUALIFIED_SOURCES.with(|slot| slot.replace(Some(sources.clone()))))
    }
}

impl Drop for QualifiedSynthesisScope {
    fn drop(&mut self) {
        SYNTHESIS_QUALIFIED_SOURCES.with(|slot| slot.replace(self.0.take()));
    }
}

struct SynthesisEntryScope(Option<ExecutionState>);
impl Drop for SynthesisEntryScope {
    fn drop(&mut self) {
        SYNTHESIS_ENTRY_STATE.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

pub(in crate::surface) fn synthesize_surface_proposition_at_entry_and_post(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))));
    synthesize_surface_proposition(proposition, parameter_binding, post)
}

/// [`synthesize_surface_value`] at `state`, spelling a value only the
/// function's entry holds as `old(...)`.
pub(in crate::surface) fn synthesize_surface_value_at_entry_and_post(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    entry: Option<&ExecutionState>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let _entry = entry.map(|entry| {
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))))
    });
    synthesize_surface_value(value, parameter_binding, state)
}

/// [`synthesize_surface_proposition_at_entry_and_post`] with names for
/// bound variables.
pub(in crate::surface) fn synthesize_surface_proposition_at_entry_post_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _entry =
        SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))));
    synthesize_surface_proposition_with_bound_variable_names(
        proposition,
        parameter_binding,
        post,
        bound_variables,
    )
}

/// As above, plus one further reference state addressed by a recorded
/// program point selector. A value the current state no longer holds but the
/// state state does reads as `at(<selector>, name)`, which is the same
/// spelling loop-body premises already use, so the synthesized form lowers
/// back to exactly this term at the state the selector names.
pub(in crate::surface) fn synthesize_surface_proposition_at_entry_post_and_state(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
    post: &ExecutionState,
    retained_state: Option<(&ExecutionState, &ProgramPointSelector)>,
) -> Option<SyntaxProposition> {
    let _state = SynthesisReferenceStateScope(SYNTHESIS_REFERENCE_STATE.with(|slot| {
        slot.replace(retained_state.map(|(state, selector)| (state.clone(), selector.clone())))
    }));
    synthesize_surface_proposition_at_entry_and_post(proposition, parameter_binding, entry, post)
}

struct SynthesisReferenceStateScope(Option<(ExecutionState, ProgramPointSelector)>);
impl Drop for SynthesisReferenceStateScope {
    fn drop(&mut self) {
        SYNTHESIS_REFERENCE_STATE.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// Holds the raised state's mints for the outermost proposition, so every
/// part of it looks origins up on that one path.
struct SynthesisPathMintsScope(bool);

impl SynthesisPathMintsScope {
    fn enter_outermost(state: &ExecutionState) -> Self {
        Self(SYNTHESIS_PATH_MINTS.with(|slot| {
            let mut slot = slot.borrow_mut();
            slot.is_none()
                .then(|| *slot = Some(state.mint_log().clone()))
                .is_some()
        }))
    }
}

impl Drop for SynthesisPathMintsScope {
    fn drop(&mut self) {
        if self.0 {
            SYNTHESIS_PATH_MINTS.with(|slot| slot.borrow_mut().take());
        }
    }
}

/// The origin of a minted model-field value, where it was minted: one
/// lookup in the mint log of the state the outermost proposition is raised
/// against, which holds every mint the proposition names. `at(...)` changes
/// which state memory reads use, not where origins are looked up. A term
/// raised outside a proposition is its own outermost raise.
fn model_field_origin_on_path(
    variable: Variable,
    state: &ExecutionState,
) -> Option<crate::kernel::model_fields::ModelFieldOrigin> {
    SYNTHESIS_PATH_MINTS.with(|slot| match slot.borrow().as_ref() {
        Some(path) => path.origin(variable).cloned(),
        None => state.model_field_origin(variable).cloned(),
    })
}

/// Spells loads registered at the proof's recorded points while alive.
pub(in crate::surface) struct SynthesisRecordedPointsScope(Option<RecordedStates>);

impl SynthesisRecordedPointsScope {
    pub(in crate::surface) fn enter(points: &RecordedStates) -> Self {
        Self(SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(Some(points.clone()))))
    }
}

impl Drop for SynthesisRecordedPointsScope {
    fn drop(&mut self) {
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            slot.replace(self.0.take());
        });
    }
}

/// The recorded state whose selector reproduces this read's version.
fn recorded_point_of_load(
    read: &WrittenMachineRead,
) -> Option<(ProgramPointSelector, ExecutionState)> {
    let (point, _, _) = read.written_read_parts();
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        use crate::surface::proof::raise_lower_audit::note_reason;
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let Some(selector) = point.id().and_then(|id| points.point_name(id)) else {
            note_reason(|| "point read: its version point has no name".to_string());
            return None;
        };
        let Some(state) = points.get_exact(selector) else {
            note_reason(|| "point read: its named point has no recorded state".to_string());
            return None;
        };
        if !(state.program_point().names_read_view(point) && scalar_read_in_state(read, state)) {
            note_reason(|| {
                "point read: the recorded state at its point selects another version".to_string()
            });
            return None;
        }
        Some((selector.clone(), state.clone()))
    })
}

/// An indexed algebraic load names the value held by a local at its
/// defining write. Check the local's read before offering its spelling.
fn synthesize_point_held_value(
    ty: &crate::kernel::AlgebraicType,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let raise = |selected: &ExecutionState| {
        let name = selected.locals().name_for_slot(pointer)?;
        let ProgramValue::Parameter(held) = selected.held_local_value(name)? else {
            return None;
        };
        let crate::kernel::AlgebraicTermNode::MemoryLoad {
            point: held_point,
            pointer: held_pointer,
        } = &held.node
        else {
            return None;
        };
        (&held.algebraic_type == ty && held_point == point && held_pointer.as_ref() == pointer)
            .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
    };
    raise(state).or_else(|| synthesize_at_program_point(point, state, raise))
}

fn synthesize_point_algebraic_read(
    ty: &crate::kernel::AlgebraicType,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // A read through a reference to a program enum has the same
    // recorded point and typed address as a read of an abstract object.
    synthesize_point_held_value(ty, point, pointer, state).or_else(|| {
        synthesize_point_read(
            point,
            pointer,
            ProgramType::Parameter(crate::kernel::TypeParameterName::of(ty)),
            parameter_binding,
            state,
            bound_variables,
        )
    })
}

/// The name of the local that keeps `term` in its object at `pointer`, in
/// `state`: a borrowed Rust enum local `o` read there is spelled `o`. The
/// local's name reads its object at the point it was last written
/// ([`ExecutionState::held_local_value`]), so it spells exactly that read.
fn synthesize_held_value_local(
    term: &crate::kernel::AlgebraicTerm,
    pointer: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let (name, _, _) = state.locals().held_value_locals().find(|(_, _, slot)| {
        crate::instrumentation::record_deterministic_work(1);
        *slot == pointer
    })?;
    matches!(state.held_local_value(name), Some(ProgramValue::Parameter(held)) if held.as_ref() == term)
        .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
}

/// `at(point, o)` for a read of a held-value local's object that no nearer
/// state names: the recorded point whose memory reads that version.
fn synthesize_recorded_held_value_local(
    term: &crate::kernel::AlgebraicTerm,
    pointer: &Address,
) -> Option<SyntaxTerm> {
    let crate::kernel::AlgebraicTermNode::MemoryLoad {
        point: memory,
        pointer: _address,
    } = &term.node
    else {
        return None;
    };
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.point_naming_read(memory)?;
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(synthesize_held_value_local(term, pointer, recorded)?),
        })
    })
}

/// `at(point, read)` for a load variable no nearer state names.
fn synthesize_load_at_recorded_point(
    variable: &Variable,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let read = crate::kernel::registered_load_read_for_variable(variable)?;
    synthesize_read_at_recorded_point(&read, parameter_binding, bound_variables)
}

fn synthesize_read_at_recorded_point(
    read: &WrittenMachineRead,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (selector, state) = recorded_point_of_load(read)?;
    let expression = raise_kernel_term(
        &read.integer_operand()?,
        parameter_binding,
        &state,
        bound_variables,
    )?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(expression),
    })
}

/// Iterate through locals holding the supplied operand in name order.
fn names_holding_view<'a>(
    locals: &'a crate::kernel::LocalEnvironment,
    term: MachineOperandView<'a>,
) -> Box<dyn Iterator<Item = &'a crate::kernel::BindingName> + 'a> {
    match term {
        MachineOperandView::Shared(root) => locals.names_holding_operand(root),
    }
}

/// The `at(<selector>, name)` spelling of a term the state state's own
/// scalar local holds exactly. Only a term the current state cannot name
/// reaches this, so the state spelling never shadows a current name.
fn synthesize_state_local(term: MachineOperandView<'_>) -> Option<SyntaxTerm> {
    SYNTHESIS_REFERENCE_STATE.with(|slot| {
        let slot = slot.borrow();
        let (state, selector) = slot.as_ref()?;
        let integer_local = |name: &&crate::kernel::BindingName| {
            state.locals().get(*name).is_some_and(|value| {
                crate::kernel::MachineIntegerType::from_program_type(value.program_type()).is_some()
            })
        };
        let name = names_holding_view(state.locals(), term).find(integer_local)?;
        if !has_surface_iterator_binding(name) {
            return None;
        }
        if name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return SYNTHESIS_RECORDED_POINTS.with(|slot| {
                slot.borrow().as_ref()?.call_capture_expression(
                    name,
                    state.locals().get(name)?,
                    Some(selector),
                )
            });
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(program_operand(ProgramExpression::Variable(
                surface_local_name(name),
            ))),
        })
    })
}

/// The `at(point, name)` spelling of a term a scalar local held at a
/// recorded point: the point where the value was introduced, found in one
/// index lookup. Only a term no nearer state names reaches this.
fn synthesize_recorded_local(term: MachineOperandView<'_>) -> Option<SyntaxTerm> {
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, name, state) = points.point_naming_integer(term)?;
        if !has_surface_iterator_binding(name) {
            return None;
        }
        if name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return state
                .locals()
                .get(name)
                .and_then(|value| points.call_capture_expression(name, value, Some(selector)));
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(program_operand(ProgramExpression::Variable(
                surface_local_name(name),
            ))),
        })
    })
}

/// A scalar local can hold the read in its storage slot. The cell index
/// locates the assignment, even when no logical binding changed there.
/// Check the local's value at that point before using its name. A field
/// copied into an aggregate still raises by its source place.
fn synthesize_recorded_scalar_read(term: MachineOperandView<'_>) -> Option<SyntaxTerm> {
    if let Some(held) = synthesize_state_local(term).or_else(|| synthesize_recorded_local(term)) {
        return Some(held);
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, state) = points.newest_point_holding_cell_integer(term)?;
        let name = state
            .locals()
            .name_for_slot(points.newest_cell_holding(term)?)?;
        let value = state.retained_scalar_local_value(name)?;
        if !crate::kernel::value_holds_operand(&value, term) {
            return None;
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(synthesize_named_integer_local(
                state,
                std::iter::once(name),
            )?),
        })
    })
}

fn synthesize_recorded_cell_value_with(
    term: MachineOperandView<'_>,
    spell: impl FnOnce(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let (selector, cell, state) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, state) = points.newest_point_holding_cell_integer(term)?;
        let cell = points.newest_cell_holding(term).cloned();
        Some((selector.clone(), cell, state.clone()))
    })?;
    let points = SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(None));
    let holding = SYNTHESIS_RECORDED_HOLDING_CELL.with(|slot| {
        slot.replace(
            cell.and_then(|cell| Some((crate::kernel::held_operand_fingerprint(term)?, cell))),
        )
    });
    let spelled = spell(&state);
    SYNTHESIS_RECORDED_HOLDING_CELL.with(|slot| slot.replace(holding));
    SYNTHESIS_RECORDED_POINTS.with(|slot| slot.replace(points));
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(spelled.or_declined(|| {
            "recorded cell: the term does not spell at the newest point holding it".to_string()
        })?),
    })
}

struct SurfaceSynthesisScope(Option<SurfaceSynthesisBudget>);

impl SurfaceSynthesisScope {
    fn enter() -> Self {
        LAST_SURFACE_SYNTHESIS_EXHAUSTION.with(|last| last.set(None));
        let previous = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            slot.replace(Some(SurfaceSynthesisBudget {
                remaining_work: SURFACE_SYNTHESIS_WORK_LIMIT,
                depth: 0,
                exhausted_category: None,
            }))
        });
        Self(previous)
    }
}

impl Drop for SurfaceSynthesisScope {
    fn drop(&mut self) {
        let exhausted = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let current = slot.replace(self.0.take());
            current.and_then(|budget| budget.exhausted_category)
        });
        if exhausted.is_some() {
            LAST_SURFACE_SYNTHESIS_EXHAUSTION.with(|last| last.set(exhausted));
        }
    }
}

struct SurfaceSynthesisFrame {
    counted: bool,
}

// Spelling an offset may ask for the address currently being spelled.
// Reject that candidate edge; another local can still name the pointer.
#[derive(Clone, Eq, PartialEq, Hash)]
struct PointerSynthesisKey {
    pointer: Address,
    state: usize,
    parameters: usize,
    arguments: usize,
    bound_variables: usize,
}

struct SurfacePointerFrame(PointerSynthesisKey);

impl SurfacePointerFrame {
    fn enter(
        pointer: &Address,
        parameter_binding: ParameterBinding<'_>,
        state: &ExecutionState,
        bound_variables: &BTreeMap<Variable, SurfaceBinder>,
    ) -> Option<Self> {
        // All borrowed inputs remain live for this frame. Their addresses
        // distinguish state and binder environments without cloning or
        // structurally hashing the surrounding proof state.
        crate::instrumentation::record_deterministic_work(1);
        let key = PointerSynthesisKey {
            pointer: pointer.clone(),
            state: state as *const _ as usize,
            parameters: parameter_binding.parameters.as_ptr() as usize,
            arguments: parameter_binding.arguments.as_ptr() as usize,
            bound_variables: bound_variables as *const _ as usize,
        };
        SYNTHESIS_ACTIVE_POINTERS
            .with(|active| active.borrow_mut().insert(key.clone()).then(|| Self(key)))
    }
}

impl Drop for SurfacePointerFrame {
    fn drop(&mut self) {
        SYNTHESIS_ACTIVE_POINTERS.with(|active| {
            active.borrow_mut().remove(&self.0);
        });
    }
}

impl SurfaceSynthesisFrame {
    fn enter(category: &'static str) -> Option<Self> {
        let counted = SURFACE_SYNTHESIS_BUDGET.with(|slot| {
            let mut slot = slot.borrow_mut();
            let Some(budget) = slot.as_mut() else {
                return Some(false);
            };
            if budget.remaining_work == 0 || budget.depth >= SURFACE_SYNTHESIS_DEPTH_LIMIT {
                budget.exhausted_category.get_or_insert(category);
                return None;
            }
            budget.remaining_work -= 1;
            budget.depth += 1;
            Some(true)
        })?;
        Some(Self { counted })
    }
}

impl Drop for SurfaceSynthesisFrame {
    fn drop(&mut self) {
        if self.counted {
            SURFACE_SYNTHESIS_BUDGET.with(|slot| {
                if let Some(budget) = slot.borrow_mut().as_mut() {
                    budget.depth = budget.depth.saturating_sub(1);
                }
            });
        }
    }
}

fn consume_surface_synthesis_work(category: &'static str) -> bool {
    SURFACE_SYNTHESIS_BUDGET.with(|slot| {
        let mut slot = slot.borrow_mut();
        let Some(budget) = slot.as_mut() else {
            return true;
        };
        if budget.remaining_work == 0 {
            budget.exhausted_category.get_or_insert(category);
            return false;
        }
        budget.remaining_work -= 1;
        true
    })
}

pub(in crate::surface) fn synthesize_surface_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        &BTreeMap::new(),
    )
}

/// Spell a checked case guard without relying on how one state's native
/// operands happen to lower. An Integer comparison must stay Integer when
/// the case is replayed using its recorded program point.
pub(super) fn synthesize_surface_case_condition(
    condition: &crate::kernel::StoredConditionTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    if let Some((operator, [left, right])) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(
            condition.operand_view(),
        )
    {
        let _scope = SurfaceSynthesisScope::enter();
        return integer_observation_comparison(
            &left,
            operator.into(),
            &right,
            true,
            parameter_binding,
            state,
            &BTreeMap::new(),
        );
    }
    synthesize_surface_proposition(
        &Proposition::condition_is(condition.clone(), true),
        parameter_binding,
        state,
    )
}

/// A load's address case, `&loc[0] == &loc[u]`: the comparison of the two
/// addresses its producer compared. Its condition keeps only their offsets
/// within the one block, which name no place on their own, so the case is
/// spelled from the retained addresses.
pub(super) fn synthesize_surface_address_equality(
    left: &Address,
    right: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    let bound_variables = BTreeMap::new();
    let spell = |address: &Address| {
        if matches!(address.base, AddressBase::AutomaticLocal { .. }) {
            return synthesize_local_array_element_address(
                address,
                parameter_binding,
                state,
                &bound_variables,
            );
        }
        synthesize_surface_pointer_expression(address, parameter_binding, state, &bound_variables)
    };
    Some(SyntaxProposition::Comparison {
        left: spell(left)?,
        operator: ComparisonOperator::Equal,
        right: spell(right)?,
    })
}

/// `&array[i]`: an element address found through the array's storage slot,
/// with the index read from the address's offset at the declared width.
fn synthesize_local_array_element_address(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let [(name, element_type, slot)] = state
        .locals()
        .array_objects_with_slot_in(&address.base)
        .try_into()
        .ok()?;
    let width = element_type.byte_width();
    // `(array + a) + b` keeps both additions. `&array[a + b]` lowers to one.
    if matches!(slot.offset.view(), OffsetView::Constant(0))
        && matches!(address.offset.view(), OffsetView::Add(..))
    {
        return named_element_pointer(
            address,
            slot,
            width,
            ProgramExpression::Variable(surface_local_name(name)),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let index = if address.base.is_static_storage_block() {
        synthesis_element_index(address, slot, width)?
    } else {
        pointer_indices::SourceIndex::Shared(
            address.shared_element_index_from_base_with_width(slot, width)?,
        )
    };
    let index = contract_expression_to_program_expression(&pointer_indices::raise(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    Some(SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(
        Box::new(ProgramExpression::Index(
            Box::new(ProgramExpression::Variable(surface_local_name(name))),
            Box::new(index),
        )),
    )))
}

/// Whether `pointer` is in the storage of an automatic local whose
/// declaration is an array of `element_type` scalars. An array of structs
/// keeps byte-wide storage and is spelled through its fields instead.
fn in_declared_scalar_array(pointer: &Address, element_type: ProgramType) -> bool {
    matches!(&pointer.base, AddressBase::AutomaticLocal { binding, .. }
        if binding.struct_name().is_none()
            && binding
                .program_type()
                .and_then(|declared| declared.array_element_type())
                == Some(element_type))
}

/// The automatic local array whose storage starts at `pointer`, found
/// through the locals' slot index for its block.
fn local_array_at_storage<'state>(
    pointer: &Address,
    state: &'state ExecutionState,
) -> Option<&'state crate::kernel::BindingName> {
    if !matches!(pointer.base, AddressBase::AutomaticLocal { .. }) {
        return None;
    }
    let [(name, element_type, slot)] = state
        .locals()
        .array_objects_with_slot_in(&pointer.base)
        .try_into()
        .ok()?;
    (slot == pointer && in_declared_scalar_array(pointer, element_type)).then_some(name)
}

/// `loc[i]`: a read of an element of the automatic local array whose
/// storage block `pointer` is in, at the array's element type, found through
/// the locals' slot index, with its index read from the address's offset.
fn synthesize_local_array_element(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if !matches!(pointer.base, AddressBase::AutomaticLocal { .. }) {
        return None;
    }
    let [(name, element_type, slot)] = state
        .locals()
        .array_objects_with_slot_in(&pointer.base)
        .try_into()
        .ok()?;
    if element_type != value_type || !in_declared_scalar_array(pointer, element_type) {
        return None;
    }
    let index = synthesis_element_index(pointer, slot, element_type.byte_width())?;
    Some(SyntaxTerm::Index(
        Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            surface_local_name(name),
        ))),
        Box::new(pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?),
    ))
}

/// The disequality of two array element indices a store compares (or a
/// pointer disequality's two element addresses differ by), spelled as a
/// comparison of the index words: `((m - 1) as int32) != 0` for `int32`
/// indices, `((n - 1u64) as uint64) != 0u64` or `j != 0u64` for `uint64`
/// ones. Each word keeps its written producer;
/// a word that spells as arithmetic is converted to its format with `as`,
/// since Click arithmetic on C operands is Integer arithmetic and the store
/// compares the wrapped word. The caller states it for the kernel comparison
/// it built from the same two words; the requirement's round trip checks the
/// lowering.
pub(in crate::surface) fn synthesize_store_index_disequality(
    store_index: MachineOperandView<'_>,
    cell_index: MachineOperandView<'_>,
    format: MachineIntegerType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    let word = |operand| {
        let expression = raise_written_word(operand, parameter_binding, state, bound_variables)?;
        let ctype = match format {
            MachineIntegerType::Int32 => ProgramType::Int32,
            MachineIntegerType::Int64 => ProgramType::Int64,
            MachineIntegerType::UInt64 => ProgramType::UInt64,
            _ => return None,
        };
        if matches!(
            expression,
            SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
        ) {
            synthesize_observation_operand(expression, ctype)
        } else {
            Some(expression)
        }
    };
    // Both words are spelled before either refusal is read: synthesis
    // charges work.
    let left = word(store_index);
    let right = word(cell_index);
    Some(SyntaxProposition::Comparison {
        left: left?,
        operator: ComparisonOperator::NotEqual,
        right: right?,
    })
}

/// Raise one selected machine operand in the caller's state. Diagnostic
/// callers can print this spelling directly. Tactics check it through
/// ordinary instantiation before using it in a proof.
pub(super) fn synthesize_surface_machine_operand_expression(
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let _scope = SurfaceSynthesisScope::enter();
    raise_written_word(operand, parameter_binding, state, &BTreeMap::new())
}

thread_local! {
    /// The kernel variables the proof's own binders (`let`,
    /// `obtain`, `unfold`) name. A C local or parameter holding the same
    /// value is spelled first, since it carries its declared type; these
    /// name what no C name holds.
    static PROOF_BINDER_NAMES: std::cell::RefCell<std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>> =
        std::cell::RefCell::new(std::sync::Arc::default());
}

/// Runs `operation` with `names` as the proof binders' names; see
/// `PROOF_BINDER_NAMES`.
pub(in crate::surface) fn with_proof_binder_names<R>(
    names: std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>,
    operation: impl FnOnce() -> R,
) -> R {
    struct Restore(std::sync::Arc<BTreeMap<Variable, SurfaceBinder>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = std::mem::take(&mut self.0);
            PROOF_BINDER_NAMES.with(|names| *names.borrow_mut() = previous);
        }
    }
    let _restore = Restore(PROOF_BINDER_NAMES.with(|current| current.replace(names)));
    operation()
}

thread_local! {
    static PROOF_BINDING_NAMES: std::cell::RefCell<(
        super::proof_object::binding_names::BindingNames,
        PersistentBinderMap<SyntaxTerm>,
    )> = std::cell::RefCell::new((
        super::proof_object::binding_names::BindingNames::default(),
        PersistentBinderMap::default(),
    ));
}

pub(super) struct ProofBindingNamesScope(
    super::proof_object::binding_names::BindingNames,
    PersistentBinderMap<SyntaxTerm>,
);
impl ProofBindingNamesScope {
    pub(super) fn enter(
        names: super::proof_object::binding_names::BindingNames,
        shadows: PersistentBinderMap<SyntaxTerm>,
    ) -> Self {
        let (names, shadows) = PROOF_BINDING_NAMES.with(|slot| slot.replace((names, shadows)));
        Self(names, shadows)
    }
}
impl Drop for ProofBindingNamesScope {
    fn drop(&mut self) {
        PROOF_BINDING_NAMES.with(|slot| {
            slot.replace((std::mem::take(&mut self.0), std::mem::take(&mut self.1)));
        });
    }
}

fn proof_binder_name(variable: Variable) -> Option<SurfaceBinder> {
    PROOF_BINDER_NAMES
        .with(|names| names.borrow().get(&variable).cloned())
        .or_else(|| {
            PROOF_BINDING_NAMES.with(|slot| {
                let (names, shadows) = &*slot.borrow();
                let name = names.name(variable)?;
                // An intro may shadow a proof-local name. Its selected binding,
                // rather than an ambient alias search, decides whether it is live.
                if shadows.get(name).is_some_and(|expression| {
                    super::proof_object::binding_names::variable(expression) != Some(variable)
                }) {
                    return None;
                }
                Some(name.to_owned())
            })
        })
}

thread_local! {
    static PROOF_BINDER_VALUES: std::cell::RefCell<PersistentBinderMap<SyntaxTerm>> = Default::default();
}

pub(super) struct ProofBinderValuesScope(PersistentBinderMap<SyntaxTerm>);

impl ProofBinderValuesScope {
    pub(super) fn enter(values: PersistentBinderMap<SyntaxTerm>) -> Self {
        Self(PROOF_BINDER_VALUES.with(|slot| slot.replace(values)))
    }
}

impl Drop for ProofBinderValuesScope {
    fn drop(&mut self) {
        PROOF_BINDER_VALUES.with(|slot| slot.replace(std::mem::take(&mut self.0)));
    }
}

thread_local! {
    static PROOF_LOCAL_VALUE_NAMES: std::cell::RefCell<Vec<pointer_names::NamedValue>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Runs `operation` with the proof locals that name C values, such as an
/// unfold's named witnesses, in scope for [`synthesize_surface_value`].
pub(in crate::surface) fn with_proof_local_value_names<R>(
    names: Vec<(impl Into<crate::kernel::StoredProgramValue>, SurfaceBinder)>,
    operation: impl FnOnce() -> R,
) -> R {
    struct Restore(Vec<pointer_names::NamedValue>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let previous = std::mem::take(&mut self.0);
            PROOF_LOCAL_VALUE_NAMES.with(|names| *names.borrow_mut() = previous);
        }
    }
    let names = names
        .into_iter()
        .map(pointer_names::NamedValue::new)
        .collect();
    let _restore = Restore(PROOF_LOCAL_VALUE_NAMES.with(|current| current.replace(names)));
    operation()
}

pub(in crate::surface) fn synthesize_stored_surface_value(
    value: &crate::kernel::StoredProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let root = value.producer_root();
    if let Some(root) = root.as_ref()
        && root.ty() == &crate::kernel::KernelType::Bool
    {
        let _scope = SurfaceSynthesisScope::enter();
        return raise_kernel_term(root, parameter_binding, state, &BTreeMap::new());
    }
    let Some(root) = root.filter(|root| {
        matches!(root.ty(), crate::kernel::KernelType::Program(ty)
            if MachineIntegerType::from_program_type(*ty).is_some()
                || crate::kernel::KernelFloatType::from_program_type(*ty).is_some())
    }) else {
        return synthesize_surface_value(value.old_form(), parameter_binding, state);
    };
    if let Some(name) = pointer_names::stored_name(value) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .read_event_naming_stored_value(value)
    }) {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.call_result_naming_machine(value))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    let _scope = SurfaceSynthesisScope::enter();
    raise_kernel_term(&root, parameter_binding, state, &BTreeMap::new())
}

/// A pointer into a storage object (a static, a string literal, a
/// contract result) at an element index, such as `&rounding[j]` for a
/// static array: the object's storage stepped at the element's stride by
/// the raised index, `((storage as (uint8 *)) as (uint32 *)) + j`, which
/// lowers back to the same base and the same scaled offset. The index is a
/// kernel value, so it is raised as the source names it; an index with no
/// spelling at `state` has none here either, never an embedded value.
fn synthesize_storage_element_pointer(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ProgramExpression> {
    // The indexed span can start at a field or interior byte of the object.
    let (origin, index_offset) = match address.offset.view() {
        OffsetView::Add(base, index) if matches!(base.view(), OffsetView::Constant(_)) => {
            (address.with_offset(base.clone()), index)
        }
        _ => (
            address.with_offset(AddressOffset::constant(0)),
            &address.offset,
        ),
    };
    let stride = match index_offset.view() {
        OffsetView::Int32Scaled { byte_width, .. } | OffsetView::Int64Scaled { byte_width, .. } => {
            byte_width
        }
        _ => return None,
    };
    let stride_type = match stride {
        1 => ProgramType::UInt8.ptr(),
        2 => ProgramType::UInt16.ptr(),
        4 => ProgramType::UInt32.ptr(),
        8 => ProgramType::UInt64.ptr(),
        16 => ProgramType::UInt128.ptr(),
        _ => return None,
    };
    let index = synthesis_element_index(address, &origin, u32::try_from(stride).ok()?)?;
    let index = contract_expression_to_program_expression(&pointer_indices::raise(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let storage = crate::kernel::program_expression::cast(
        ProgramExpression::value(ProgramValue::typed_pointer(
            origin,
            ProgramType::UInt8.ptr(),
        )),
        stride_type,
    );
    Some(ProgramExpression::Add(Box::new(storage), Box::new(index)))
}

pub(in crate::surface) fn synthesize_surface_value(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_surface_value_in_scope(value, parameter_binding, state, &BTreeMap::new())
}

fn synthesize_surface_value_in_scope(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if let ProgramValue::Pointer(pointer) = value
        && is_materialized_address(pointer.address())
    {
        return synthesize_materialized_result(pointer.address());
    }
    if let ProgramValue::Pointer(pointer) = value
        && matches!(
            pointer.address().base,
            AddressBase::ContractResult
                | AddressBase::ContractException
                | AddressBase::AggregateReturn { .. }
                | AddressBase::StringLiteral { .. }
                | AddressBase::AutomaticLocal { .. }
                | AddressBase::ReferenceCarrier { .. }
                | AddressBase::StaticObject { .. }
        )
    {
        // A storage base prints as itself, and a constant byte offset as
        // `byte_offset`. An element index is a kernel value: it is raised,
        // never embedded, so the spelling names it as the source does.
        if matches!(pointer.address().offset.view(), OffsetView::Constant(_)) {
            return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                value.clone(),
            )));
        }
        let element = synthesize_storage_element_pointer(
            pointer.address(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::cast(element, pointer.program_type()),
        ));
    }
    if let Some(name) = pointer_names::native_name(value) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            (name).into(),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_value(value))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    let _scope = SurfaceSynthesisScope::enter();
    if crate::surface::diagnostics::exact_float_literal_spelling(value).is_some() {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            value.clone(),
        )));
    }
    if let Some(float) = crate::kernel::FloatOperandView::from_value(value) {
        // Float import preserves matches as typed nodes, including in captured arguments.
        let crate::kernel::FloatOperandView::Shared(root) = float.producer();
        return match root.node() {
            crate::kernel::KernelTermNode::Match(_) => {
                raise_kernel_term(root, parameter_binding, state, bound_variables)
            }
            _ => None,
        };
    }
    let operand = match value {
        ProgramValue::Bool(word) => Some(word.operand_view()),
        _ => value.written_integer_operand().map(|(_, word)| word),
    };
    if let Some(MachineOperandView::Shared(root)) = operand
        && matches!(root.node(), crate::kernel::KernelTermNode::Match(_))
    {
        return raise_kernel_term(root, parameter_binding, state, bound_variables);
    }
    match value {
        ProgramValue::Pointer(pointer) if pointer.is_wide() => {
            slices::raise_slice(pointer, parameter_binding, state, bound_variables)
        }
        ProgramValue::Pointer(pointer) => {
            raise_whole_pointer(pointer, parameter_binding, state, bound_variables)
        }
        // A held resource can be indexed by an imported program enum.
        // Its argument has the same spelling as its algebraic value.
        ProgramValue::Parameter(term) => {
            synthesize_surface_algebraic(term, parameter_binding, state, bound_variables)
        }
        ProgramValue::Int32(_) | ProgramValue::UInt32(_) => {
            raise_written_word(operand?, parameter_binding, state, bound_variables)
        }
        _ => None,
    }
}

pub(in crate::surface) fn synthesize_surface_proposition_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// Reconstruct one checked chosen-body leaf. The exact external byte-range
/// spelling is available only at this source-identified projection boundary;
/// ordinary synthesis must not gain a new global search candidate from it.
pub(in crate::surface::proof) fn synthesize_source_projection_proposition_with_bound_variable_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    if let Proposition::MemoryLoadable { base, bytes, .. } = proposition {
        match synthesize_exact_external_zero_based_byte_range(
            base,
            bytes.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        ) {
            Ok(Some(surface)) => return Some(surface),
            Ok(None) => {}
            Err(()) => return None,
        }
    }
    synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// The Surface spelling of `proposition` where each of `names` spells its
/// variable: a proof binder's kernel value.
pub(in crate::surface) fn synthesize_surface_proposition_with_names(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    names: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _scope = SurfaceSynthesisScope::enter();
    synthesize_surface_proposition_with_bound_variables(
        proposition,
        parameter_binding,
        state,
        names,
    )
}

#[inline(never)]
fn synthesize_surface_proposition_with_bound_variables(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    crate::surface::proof::raise_lower_audit::spelling(
        || {
            format!(
                "proposition {}",
                super::raise_lower_census::kind(proposition)
            )
        },
        || {
            synthesize_surface_proposition_with_bound_variables_unaudited(
                proposition,
                parameter_binding,
                state,
                bound_variables,
            )
        },
    )
}

fn synthesize_surface_proposition_with_bound_variables_unaudited(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let _frame = SurfaceSynthesisFrame::enter("proposition")?;
    let _path_mints = SynthesisPathMintsScope::enter_outermost(state);
    match proposition {
        Proposition::And(left, right)
        | Proposition::Or(left, right)
        | Proposition::Implies(left, right) => {
            let construct: fn(Box<SyntaxProposition>, Box<SyntaxProposition>) -> SyntaxProposition =
                match proposition {
                    Proposition::And(..) => SyntaxProposition::And,
                    Proposition::Or(..) => SyntaxProposition::Or,
                    Proposition::Implies(..) => SyntaxProposition::Implies,
                    _ => unreachable!(),
                };
            let synthesized_left = synthesize_surface_proposition_with_bound_variables(
                left,
                parameter_binding,
                state,
                bound_variables,
            )?;
            let synthesized_right = synthesize_surface_proposition_with_bound_variables(
                right,
                parameter_binding,
                state,
                bound_variables,
            )?;
            Some(construct(
                Box::new(synthesized_left),
                Box::new(synthesized_right),
            ))
        }
        Proposition::ForAll { .. } | Proposition::Exists { .. } => {
            synthesize_surface_quantified_proposition(
                proposition,
                parameter_binding,
                state,
                bound_variables,
            )
        }
        _ => synthesize_surface_atomic_proposition(
            proposition,
            parameter_binding,
            state,
            bound_variables,
        ),
    }
}

/// The names and states that raise a kernel form at one proof's context:
/// a pure proof's source state, or a program proof's state with its entry
/// state for `old(...)`.
pub(in crate::surface) struct RaisingSite<'a> {
    pub(in crate::surface) parameter_binding: ParameterBinding<'a>,
    pub(in crate::surface) entry: Option<&'a ExecutionState>,
    pub(in crate::surface) state: &'a ExecutionState,
    pub(in crate::surface) names: &'a BTreeMap<Variable, SurfaceBinder>,
}

impl RaisingSite<'_> {
    pub(in crate::surface) fn proposition(
        &self,
        proposition: &Proposition,
    ) -> Option<SyntaxProposition> {
        match self.entry {
            Some(entry) => synthesize_surface_proposition_at_entry_post_with_bound_variable_names(
                proposition,
                self.parameter_binding,
                entry,
                self.state,
                self.names,
            ),
            None => synthesize_surface_proposition_with_names(
                proposition,
                self.parameter_binding,
                self.state,
                self.names,
            ),
        }
    }

    pub(in crate::surface) fn machine_operand(
        &self,
        operand: MachineOperandView<'_>,
    ) -> Option<SyntaxTerm> {
        self.with_operand_scope(|| {
            raise_written_word(operand, self.parameter_binding, self.state, self.names)
        })
    }

    pub(in crate::surface::proof) fn integer_operand(
        &self,
        operand: &crate::kernel::SharedIntegerTerm,
    ) -> Option<SyntaxTerm> {
        self.with_operand_scope(|| {
            synthesize_surface_integer(operand, self.parameter_binding, self.state, self.names)
        })
    }

    fn with_operand_scope<T>(&self, raise: impl FnOnce() -> T) -> T {
        let _entry = self.entry.map(|entry| {
            SynthesisEntryScope(
                SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(Some(entry.clone()))),
            )
        });
        let _scope = SurfaceSynthesisScope::enter();
        raise()
    }

    /// `old(cell)` for an operand that is the read of a cell at entry, by the
    /// cell rather than by a local that holds the value it read.
    pub(in crate::surface) fn entry_read(
        &self,
        operand: MachineOperandView<'_>,
        format: MachineIntegerType,
    ) -> Option<SyntaxTerm> {
        let entry = self.entry?;
        let _scope = SurfaceSynthesisScope::enter();
        let read = crate::kernel::written_read_operand(operand)?;
        let (point, cell, _) = read.written_read_parts();
        synthesize_point_read(
            point,
            cell,
            format.program_type(),
            self.parameter_binding,
            entry,
            self.names,
        )
        .map(|cell| SyntaxTerm::Old(Box::new(cell)))
    }
}

/// Re-lower a spelling through the ordinary fixed-state path and require
/// the complete proposition to retain its shared alpha/load identity: a
/// context-free round-trip check for tests.
#[cfg(test)]
fn synthesized_surface_matches_proposition(
    candidate: &SyntaxProposition,
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> bool {
    // A retained call requirement may carry a caller variable as the
    // selected pointer argument. The normal contract environment builder
    // expects already-evaluated call values, so resolve only this exact
    // pointer variable through the current state's indexed local binding for
    // the round-trip check. Other expressions remain rejected.
    let resolved_arguments = parameter_binding
        .arguments
        .iter()
        .map(|argument| match argument {
            ProgramExpression::Variable(name) => match state.locals().get(name) {
                Some(value) if value.pointer().is_some() => ProgramExpression::value(value.clone()),
                _ => argument.clone(),
            },
            _ => argument.clone(),
        })
        .collect::<Vec<_>>();
    let Ok(parameter_values) = parameter_values(ParameterBinding::new(
        parameter_binding.parameters,
        &resolved_arguments,
    )) else {
        return false;
    };
    let array_refs = array_refs_for_parameters(
        parameter_binding.parameters,
        &parameter_values,
        &state.program_point(),
    );
    let (values, array_refs) = contract_environment_at_state(&parameter_values, &array_refs, state);
    let record_sizes = parameter_binding
        .parameters
        .iter()
        .filter_map(|parameter| {
            let layout = parameter.struct_layout()?;
            Some((
                layout.record_type()?.to_kernel_type(),
                layout.size().bytes()?,
            ))
        })
        .collect();
    let lowered = super::execution_planning::without_open_obligation_probe(|| {
        crate::surface::proof::fixed_state_proofs::lower_fixed_state_proposition_through_kernel_with(
            candidate.into(),
            &PureFactContext::new(),
            ContractEnvironment::new(&values, &array_refs).with_parameters(parameter_binding),
            FixedStateFrame::new(state, state, None, &RecordedStates::default()),
            SpecDefinitions::of_file(
                &PredicateEnvironment::new(&[]),
                &ClickFunctionEnvironment::new(&[]),
                &record_sizes,
            ),
            FixedStateLoweringOptions::default(),
        )
    });
    lowered.is_ok_and(|lowered| {
        crate::kernel::proof::propositions_are_alpha_equal(&lowered, proposition)
    })
}

#[inline(never)]
fn synthesize_surface_quantified_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    match proposition {
        Proposition::ForAll {
            var, sort, body, ..
        }
        | Proposition::Exists {
            var, sort, body, ..
        } => {
            // A slice binder names its slice, its data pointer and its count
            // (`design/rust-slice-values.md`, step 2b-iii-b-i).
            let slice_element = match sort.pointer_type() {
                Some(
                    element @ ProgramType::Pointer(
                        interned!(ProgramType::Slice(_) | ProgramType::Str),
                    ),
                ) => Some(element),
                _ => None,
            };
            // An Integer or algebraic binder raises at its own type and is
            // named in its own carrier's namespace.
            let (click_type, carrier) = match sort {
                Sort::Integer => (ClickType::Integer, folds::BinderCarrier::Integer),
                Sort::Algebraic(ty)
                    if ty.is_parameter()
                        && SYNTHESIS_STRUCT_OWNERS.with(|owners| {
                            owners.borrow().as_ref().is_some_and(|owners| owners.rust)
                        }) =>
                {
                    // The variable still belongs to the algebraic namespace.
                    // Its source binder uses the type that program fields take.
                    (
                        ClickType::Program(InterfaceType::Parameter(
                            crate::kernel::TypeParameterName::of(ty),
                        )),
                        folds::BinderCarrier::Algebraic,
                    )
                }
                Sort::Algebraic(algebraic_type) => (
                    ClickType::Algebraic(surface_algebraic_type(algebraic_type)),
                    folds::BinderCarrier::Algebraic,
                ),
                _ => {
                    let binder_type = match (sort, slice_element) {
                        (_, Some(element)) => element,
                        (Sort::Pointer(domain), None) if domain.object_class().is_none() => {
                            domain.program_type()
                        }
                        _ => sort.machine_integer_type()?.program_type(),
                    };
                    (
                        ClickType::Program(InterfaceType::from(binder_type)),
                        folds::BinderCarrier::Program,
                    )
                }
            };
            // The binder keeps the name it was written with when nothing the
            // body can name is spelled the same; otherwise a generated
            // binder, which never captures a source name, that still records
            // the written name, as a capture-avoiding substitution does.
            let written = match proposition {
                Proposition::ForAll { name, .. } => name.as_str(),
                Proposition::Exists { name, .. } => Some(name.as_str()),
                _ => None,
            };
            let free = written.filter(|name| {
                written_binder_name_is_free(name, parameter_binding, state, bound_variables)
            });
            let written_name = written.filter(|_| free.is_none()).map(str::to_string);
            let name = free
                .map(|name| SurfaceBinder::Written(name.to_string()))
                .unwrap_or_else(SurfaceBinder::fresh);
            let program_type =
                slice_element.or_else(|| sort.machine_integer_type().map(|ty| ty.program_type()));
            let _binder = folds::Binding::enter((carrier, **var), name.clone(), program_type);
            let body = Box::new(synthesize_surface_proposition_with_bound_variables(
                body,
                parameter_binding,
                state,
                bound_variables,
            )?);
            Some(match proposition {
                Proposition::ForAll { .. } => SyntaxProposition::ForAll {
                    click_type: click_type.clone(),
                    name,
                    written_name,
                    body,
                },
                Proposition::Exists { .. } => SyntaxProposition::Exists {
                    click_type: click_type.clone(),
                    name,
                    written_name,
                    body,
                },
                _ => unreachable!(),
            })
        }
        _ => unreachable!("non-quantified proposition dispatched to binder synthesis"),
    }
}

/// Whether a binder written `name`, a quantifier's or a match arm's, can keep
/// that name when raised: no parameter, local, given or proof binder, or
/// enclosing binder is spelled the same, so the new binder shadows nothing
/// its body names.
pub(super) fn written_binder_name_is_free(
    name: &str,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> bool {
    !name.is_empty()
        && name != "_"
        // A contract reads this name as the function's result.
        && name != "result"
        && !name.starts_with("__")
        && !parameter_binding
            .parameters
            .iter()
            .any(|parameter| parameter.name() == name)
        && state.locals().get(name).is_none()
        && !bound_variables
            .values()
            .any(|binder| binder.written() == Some(name))
        && !PROOF_BINDER_NAMES.with(|names| {
            names
                .borrow()
                .values()
                .any(|binder| binder.written() == Some(name))
        })
        && !folds::written_name_in_scope(name)
}

/// A nonnegative literal written and read at `int32`, spelled as the source
/// writes it: unsuffixed, with the type lowering infers from its context
/// (an array index, or a comparison with a machine operand that has no
/// arithmetic spine).
pub(in crate::surface::proof) fn unsuffixed_int32_literal(
    expression: &SyntaxTerm,
) -> Option<SyntaxTerm> {
    let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) = expression else {
        return None;
    };
    if value.program_type() != ProgramType::Int32 {
        return None;
    }
    let crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::Int32, bits) =
        value.int32_word()?.written_leaf()?
    else {
        return None;
    };
    (bits <= i32::MAX as u128).then(|| SyntaxTerm::IntegerLiteral(bits.to_string()))
}

fn raise_literal_at(root: &KernelTerm, format: MachineIntegerType) -> SyntaxTerm {
    let value = crate::kernel::ExecutionValue::Shared(root.with_machine_observation_type(format));
    SyntaxTerm::ProgramExpression(ProgramExpression::value(value))
}

fn raise_written_word(
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match operand {
        crate::kernel::MachineOperandView::Shared(root) => {
            // A normalized Boolean local holds the byte cast of its truth
            // condition. Name that byte before descending into the guard.
            if matches!(
                root.node(),
                crate::kernel::KernelTermNode::BoolCast {
                    destination: MachineIntegerType::UInt8,
                    ..
                }
            ) && let Some(name) = synthesize_named_integer_local(
                state,
                state.locals().names_holding_kernel_integer(root),
            ) {
                return Some(name);
            }
            // The predicate can read a literal at a different format than it
            // was written, such as an unsigned word in a signed guard.
            if let crate::kernel::KernelTermNode::MachineLiteral(literal) = root.node()
                && let (format, _) = literal.written_bits()
                && root.ty() != &crate::kernel::KernelType::Program(format.program_type())
            {
                return Some(raise_literal_at(root, format));
            }
            raise_kernel_term(root, parameter_binding, state, bound_variables)
        }
    }
}

/// Raises a comparison operand as [`raise_written_word`] does, with the
/// slot format the caller reads it at for a supplied written word.
fn raise_operand_word(
    format: Option<MachineIntegerType>,
    operand: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match operand {
        // A retained root is read at the slot's format, as a supplied word
        // is imported at it: a 64-bit read the slot reads as `uint64` is
        // spelled as that unsigned read.
        MachineOperandView::Shared(root)
            if let Some(format) = format
                && let crate::kernel::KernelType::Program(ty) = root.ty()
                && MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|own| own != format && own.width() == format.width()) =>
        {
            let root = root.with_machine_observation_type(format);
            raise_written_word(
                MachineOperandView::Shared(&root),
                parameter_binding,
                state,
                bound_variables,
            )
        }
        MachineOperandView::Shared(_) => {
            raise_written_word(operand, parameter_binding, state, bound_variables)
        }
    }
}

/// A pointer-width `int32` cell value as the scaled offset it stands for:
/// a literal folds into its displacement, any other root is the scaled index.
fn int32_scaled_offset(word: MachineOperandView<'_>, byte_width: i64) -> Option<AddressOffset> {
    use crate::kernel::OffsetTree as _;
    if let Some(bits) = word.word32_constant() {
        return Some(AddressOffset::constant(i64::from(bits as i32) * byte_width));
    }
    let MachineOperandView::Shared(word) = word;
    let index = crate::kernel::SharedMachineIntegerTerm::from_shared(
        MachineIntegerType::Int32,
        word.with_machine_observation_type(MachineIntegerType::Int32),
    )?;
    Some(AddressOffset::int32_scaled(index, byte_width))
}

/// Whether a root is a scalar read of a described cell.
fn is_descriptor_read(term: &crate::kernel::KernelTerm) -> bool {
    term.written_read_descriptor().is_some()
}

/// For a narrow segment, try the pointer read's own selector before
/// using a current field that could select a later state.
fn synthesize_viewable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    wide: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    // A range over a retained pointer read can use that read's own selector.
    // A current field may store the address but lower through a later read.
    if !wide
        && let Some(saved) = synthesize_loaded_base_viewable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(saved);
    }
    if !wide
        && let Some(range) = synthesize_model_field_viewable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(range);
    }
    if !wide
        && let Some(segment) =
            synthesize_struct_range_viewable(base, bytes, parameter_binding, state, bound_variables)
    {
        return Some(segment);
    }
    let segment = if wide {
        synthesize_wide_zero_based_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
        .or_else(|| {
            synthesize_loaded_base_viewable_segment(
                base,
                bytes,
                parameter_binding,
                state,
                bound_variables,
            )
        })
        .or_else(|| {
            synthesize_wide_displaced_loadable_segment(
                base,
                bytes,
                parameter_binding,
                state,
                bound_variables,
            )
        })
    } else {
        synthesize_zero_based_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
        .or_else(|| {
            synthesize_named_range_loadable_segment(
                base,
                bytes,
                parameter_binding,
                state,
                bound_variables,
            )
        })
    };
    segment
        .or_else(|| {
            synthesize_slice_loadable_segment(
                base,
                bytes,
                wide,
                parameter_binding,
                state,
                bound_variables,
            )
        })
        .or_else(|| {
            synthesize_pointer_expression_viewable(
                base,
                bytes,
                wide,
                parameter_binding,
                state,
                bound_variables,
            )
        })
}

/// `viewable((e as (uint8*))[0..n])` for a constant number of bytes at a
/// pointer `e` that names no range base, such as a loaded or computed pointer.
fn synthesize_pointer_expression_viewable(
    base: &Address,
    bytes: MachineOperandView<'_>,
    wide: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let count = bytes.word32_constant().filter(|_| !wide)?;
    let pointer = match base.shared().integer_address_root() {
        Some(word) => {
            raise_integer_address_pointer(word, parameter_binding, state, bound_variables)?
        }
        None => {
            synthesize_surface_pointer_expression(base, parameter_binding, state, bound_variables)?
        }
    };
    let base = synthesize_observation_operand(pointer, ProgramType::UInt8.ptr())?;
    let literal = |value| SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(value)));
    Some(SyntaxProposition::ResourceViewable {
        resource: ResourceSubject::SavedMemory {
            base,
            start: literal(0),
            end: Some(literal(count)),
        },
    })
}

/// `viewable(d[a..b])` for a range that starts `a` elements past the pointer a
/// resource field `d` holds. The address and the byte count both retain `a`.
fn synthesize_model_field_viewable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let OffsetView::Int32Scaled { index, byte_width } = base.offset.view() else {
        return None;
    };
    let (start, end, width) = loadable_range_ends(bytes)?;
    if i64::from(width) != byte_width
        || !crate::kernel::machine_operand_syntax_cmp(index.operand_view(), start).is_eq()
    {
        return None;
    }
    let (field, field_type) = synthesize_displaced_model_field(base, state)?;
    if field_type.pointee_width() != Some(width) {
        return None;
    }
    let raise = |operand| raise_written_word(operand, parameter_binding, state, bound_variables);
    Some(SyntaxProposition::ResourceViewable {
        resource: ResourceSubject::SavedMemory {
            base: field,
            start: raise(start)?,
            end: Some(raise(end)?),
        },
    })
}

/// A zero-based struct span counts the pointee's declared object size.
/// The multiplication in its byte count retains the unscaled source end.
fn synthesize_struct_range_viewable(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right]) = bytes.binary()?
    else {
        return None;
    };
    let (width, count) = left
        .word32_constant()
        .map(|width| (width, right))
        .or_else(|| right.word32_constant().map(|width| (width, left)))?;
    let owner = range_struct_owners(parameter_binding, state)
        .into_iter()
        .find(|owner| {
            owner.pointer.address() == base && owner.layout.size().bytes() == Some(width)
        })?;
    let surface_base = program_operand(owner.base.clone());
    let start = crate::kernel::program_expression::int32_literal(0);
    let surface_end = raise_written_word(count, parameter_binding, state, bound_variables)?;
    let Some(end) = contract_expression_to_program_expression(&surface_end) else {
        return Some(SyntaxProposition::ResourceViewable {
            resource: ResourceSubject::SavedMemory {
                base: surface_base,
                start: SyntaxTerm::ProgramExpression(start),
                end: Some(surface_end),
            },
        });
    };
    let layout = std::sync::Arc::new(RecordRangeLayout {
        layout: owner.layout,
    });
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: owner.base,
            start: start.clone(),
            end,
            surface: ContractSegmentSurface::RecordRange {
                base: surface_base,
                start: SyntaxTerm::ProgramExpression(start),
                end: surface_end,
                layout,
            },
        },
    })
}

/// A slice's data pointer and count are Surface expressions, including a
/// displaced data pointer and lengths selected from an earlier state.
fn synthesize_slice_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    wide: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (base, width) =
        slices::slice_data_pointer_with_width(base, parameter_binding, state, bound_variables)?;
    let (start, end) = if wide {
        let (count, scale) = wide_count_elements(bytes);
        if width != scale {
            return None;
        }
        (
            ProgramValue::uint64_literal(0),
            raise_written_word(count, parameter_binding, state, bound_variables)?,
        )
    } else {
        let byte_count = bytes.word32_constant()?;
        let elements = byte_count
            .checked_div(width)
            .filter(|count| count * width == byte_count)?;
        (
            int32(0),
            program_operand(ProgramExpression::value(int32(elements))),
        )
    };
    Some(SyntaxProposition::ResourceViewable {
        resource: ResourceSubject::SavedMemory {
            base,
            start: program_operand(ProgramExpression::value(start)),
            end: Some(end),
        },
    })
}

/// A wide byte count read as the lowering of a 64-bit range writes it: the
/// element count and the width it was scaled by, `(n, w)` for `n * w` with
/// the constant width on the right, otherwise `(bytes, 1)`.
fn wide_count_elements(bytes: MachineOperandView<'_>) -> (MachineOperandView<'_>, u32) {
    if let Some((MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [elements, width])) =
        bytes.binary()
        && let Some(width) = width
            .uint64_constant()
            .and_then(|width| u32::try_from(width).ok())
            .filter(|width| *width > 1)
    {
        return (elements, width);
    }
    (bytes, 1)
}

/// A 64-bit range that does not start at its named pointer's first element.
/// Its shape picks one spelling, with no trial of the other:
///
/// - `p[a..b]` when the element count is `b - a` and the base is `p`
///   displaced by exactly `a` elements, as the lowering of a written
///   `p[a..b]` builds both;
/// - otherwise `(q)[0u64..n]` over the base pointer's own spelling, the
///   form whose lowering keeps the base and takes the count as written.
fn synthesize_wide_displaced_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (elements, width) = wide_count_elements(bytes);
    let named_range = match elements.binary() {
        Some((MachineIntegerType::UInt64, MachineBinaryOp::Subtract, [end, start])) => {
            named_range_bases(parameter_binding, Some(state), state)
                .into_iter()
                .find(|named| {
                    named.width == width
                        && crate::kernel::range_element_address(
                            &named.pointer,
                            start,
                            width,
                            crate::kernel::RangeIndexKind::UInt64,
                        ) == *base
                })
                .map(|named| (named, start, end))
        }
        _ => None,
    };
    let raise = |operand| {
        contract_expression_to_program_expression(&raise_written_word(
            operand,
            parameter_binding,
            state,
            bound_variables,
        )?)
    };
    if let Some((named, start, end)) = named_range {
        let (Some(start), Some(end)) = (raise(start), raise(end)) else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "loadability: its wide range's bounds have no spelling".to_string()
            });
            return None;
        };
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: named.lowered,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    let element_pointer_type = match width {
        1 => ProgramType::UInt8.ptr(),
        4 => ProgramType::Int32.ptr(),
        _ => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                format!("loadability: its wide count's {width}-byte unit has no pointer type")
            });
            return None;
        }
    };
    let Some(count) = raise(elements) else {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "loadability: its wide count has no spelling".to_string()
        });
        return None;
    };
    // An owning call can return a pointer to an object of symbolic
    // size. Its byte view names the recorded result, even if the result
    // has no program local and its pointee has no concrete width.
    if let Some(result) =
        SYNTHESIS_RECORDED_POINTS.with(|points| points.borrow().as_ref()?.call_address_base(base))
    {
        return Some(SyntaxProposition::ResourceViewable {
            resource: ResourceSubject::SavedMemory {
                base: synthesize_observation_operand(result, element_pointer_type)?,
                start: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    ProgramValue::uint64_literal(0),
                )),
                end: Some(SyntaxTerm::ProgramExpression(count)),
            },
        });
    }
    let byte_view = (width == 1)
        .then(|| displaced_struct_parameter_byte_view(base, parameter_binding, state))
        .flatten();
    // A base displaced from a named pointer to elements of this width,
    // `p + start`, already reads at the element type, as source writes it.
    // Any other base is viewed through a cast to the element pointer.
    let element_typed = named_range_bases(parameter_binding, Some(state), state)
        .iter()
        .any(|named| named.width == width && named.pointer.address().base == base.base);
    let Some(pointer) = byte_view.or_else(|| {
        synthesize_surface_pointer(base, parameter_binding, state, bound_variables).map(|pointer| {
            if element_typed {
                pointer
            } else {
                crate::kernel::program_expression::cast(pointer, element_pointer_type)
            }
        })
    }) else {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "loadability: its displaced base pointer has no spelling".to_string()
        });
        return None;
    };
    let start = ProgramExpression::value(ProgramValue::uint64_literal(0));
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: pointer.clone(),
            start: start.clone(),
            end: count.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(pointer),
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(count),
            },
        },
    })
}

/// A byte address beyond a parameter's declared struct, such as trailing
/// data after an embedded header. Acquire the allocation's bounds before
/// stepping out of the struct.
fn displaced_struct_parameter_byte_view(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramExpression> {
    use crate::kernel::program_expression::{add, cast, int32_literal};
    if address.base != AddressBase::ExternalArgument {
        return None;
    }
    let mut candidates: Box<dyn Iterator<Item = (_, _)>> = match parameter_binding.naming {
        Some(naming) => Box::new(naming.pointer_roots(address)),
        None => Box::new(
            parameter_binding
                .parameters
                .iter()
                .zip(parameter_binding.arguments),
        ),
    };
    candidates.find_map(|(parameter, argument)| {
        let size = pointer_parameter_struct(parameter)?.size().bytes()?;
        let origin = argument.pointer_literal()?;
        let name = crate::surface::surface_parameter_binding(parameter.binding_name());
        if origin.is_wide() || !parameter_names_its_argument(&name, argument, state) {
            return None;
        }
        let bytes = address
            .shared_element_index_from_base_with_width(origin, 1)?
            .operand_view()
            .word32_constant()
            .filter(|bytes| (size..=i32::MAX as u32).contains(bytes))?;
        Some(add(
            cast(ProgramExpression::Variable(name), ProgramType::UInt8.ptr()),
            int32_literal(bytes),
        ))
    })
}

/// The element count and unit of a loadable range of `bytes` bytes: whole
/// four-byte cells where the count is a multiple of four (a constant, or a
/// product with a four-byte unit), otherwise a byte span over a byte view.
fn loadable_element_count(
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    Some(if let Some(byte_count) = bytes.word32_constant() {
        // A count that is not a whole number of four-byte units is a byte
        // span, spelled over the base viewed as bytes.
        if !byte_count.is_multiple_of(4) {
            (
                SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(byte_count))),
                ProgramType::UInt8.ptr(),
            )
        } else {
            (
                SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(byte_count / 4))),
                ProgramType::Int32.ptr(),
            )
        }
    } else if let Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) =
        bytes.binary()
    {
        let elements = if right.word32_constant() == Some(4) {
            left
        } else if left.word32_constant() == Some(4) {
            right
        } else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "loadability: its byte count is a product without a four-byte unit".to_string()
            });
            return None;
        };
        (
            raise_written_word(elements, parameter_binding, state, bound_variables).or_else(
                || {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        "loadability: its element count has no spelling".to_string()
                    });
                    None
                },
            )?,
            ProgramType::Int32.ptr(),
        )
    } else {
        // A byte span remains unscaled over an explicit byte pointer.
        (
            raise_written_word(bytes, parameter_binding, state, bound_variables).or_else(|| {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "loadability: its byte count has no spelling".to_string()
                });
                None
            })?,
            ProgramType::UInt8.ptr(),
        )
    })
}

/// `loadable(<base>[0..n])`: the whole named region, its byte count a
/// multiple of the `int32` cell the segment counts in. The start index is
/// zero, so the pointer's own offset is folded into the printed base.
fn synthesize_zero_based_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    // The offset can retain the start of a range relative to a named pointer.
    // A zero-based range can also count a computed length, such as a saved
    // counter minus one, without that subtraction naming its start.
    let written_range = loadable_range_ends(bytes);
    if (bytes.word32_constant().is_some() || written_range.is_some())
        && let Some(named) = synthesize_named_range_loadable_segment(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(named);
    }
    if written_range.is_some_and(|(start, _, _)| start.word32_constant().is_none()) {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "loadability: its symbolic range start has no matching pointer displacement".into()
        });
        return None;
    }
    let (element_count, element_pointer_type) =
        loadable_element_count(bytes, parameter_binding, state, bound_variables)?;
    let native_count = contract_expression_to_program_expression(&element_count);
    // A named pointer whose elements are already these units names the base
    // itself, as the source wrote `p[0..n]`; no cast is needed.
    let width = if element_pointer_type == ProgramType::UInt8.ptr() {
        1
    } else {
        4
    };
    if base.base.is_static_storage_block() && bytes.word32_constant() == Some(width) {
        let origin = base.with_offset(AddressOffset::constant(0));
        if let Some(name) = state.locals().name_for_slot(&origin)
            && state.global_object_type(name) == element_pointer_type.pointee_type()
            && base
                .shared_element_index_from_base_with_width(&origin, width)
                .is_some_and(|start| start.operand_view().word32_constant() == Some(0))
        {
            // The scalar's address is the base of the range. Adding a
            // second zero index to the recorded base changes its spelling.
            let name = ProgramExpression::Variable(surface_local_name(name));
            return Some(SyntaxProposition::ResourceViewable {
                resource: ResourceSubject::SavedMemory {
                    base: SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(Box::new(
                        name,
                    ))),
                    start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                    end: Some(element_count),
                },
            });
        }
    }
    if let Some(named) = named_range_bases(parameter_binding, Some(state), state)
        .into_iter()
        .find(|named| {
            named.width == width
                && base
                    .shared_element_index_from_base_with_width(&named.pointer, width)
                    .is_some_and(|start| start.operand_view().word32_constant() == Some(0))
        })
    {
        let Some(element_count) = native_count else {
            // A recorded result or saved read can be the bound of a
            // memory descriptor even without a current C expression.
            return Some(SyntaxProposition::ResourceViewable {
                resource: ResourceSubject::SavedMemory {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                    end: Some(element_count),
                },
            });
        };
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: named.lowered,
                start: ProgramExpression::value(int32(0)),
                end: element_count.clone(),
                surface: ContractSegmentSurface::Range {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                    end: SyntaxTerm::ProgramExpression(element_count),
                },
            },
        });
    }
    let saved_base = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (saved, declared) = if let Some(region) = points.call_result_naming_pointer(base) {
            recorded_result_range_base(points, &region, base)?
        } else {
            // A pointer the call introduced in a product names the
            // same range at the component's declared width.
            let (field, ty) = points.call_address_field(base)?;
            (field, ty.pointee_width()?)
        };
        // A pointer cell (for example a box holding another box) is
        // counted at the return type's width, even when the same byte
        // count can also be expressed in four-byte units.
        let count = if width == declared {
            None
        } else {
            let bytes = bytes.word32_constant()?;
            if declared == 0 || !bytes.is_multiple_of(declared) {
                return None;
            }
            Some(program_operand(ProgramExpression::value(int32(
                bytes / declared,
            ))))
        };
        Some((saved, count))
    });
    if let Some((saved_base, count)) = saved_base.or_else(|| {
        function_result_pointer_name(|pointer| {
            pointer.address() == base && pointer.program_type().pointee_width() == Some(width)
        })
        .map(|name| (name, None))
    }) {
        return Some(SyntaxProposition::ResourceViewable {
            resource: ResourceSubject::SavedMemory {
                base: saved_base,
                start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                end: Some(count.unwrap_or(element_count)),
            },
        });
    }
    let saved_range = |base, count| {
        Some(SyntaxProposition::ResourceViewable {
            resource: ResourceSubject::SavedMemory {
                base: synthesize_observation_operand(base, element_pointer_type)?,
                start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                end: Some(count),
            },
        })
    };
    // A specification term can read a proof binding or a recorded
    // result. Spell the whole term under that scope.
    if (native_count.is_none()
        || matches!(
            base.base,
            AddressBase::PureFunctionApplication(_) | AddressBase::Match(_)
        ))
        && let Some(base) =
            synthesize_surface_pointer_expression(base, parameter_binding, state, bound_variables)
    {
        return saved_range(base, element_count);
    }
    let native_count = native_count?;
    let semantic_base = synthesize_surface_pointer(base, parameter_binding, state, bound_variables)
        .or_else(|| {
            // Preserve the declaration that already names the origin.
            // A captured struct pointer may have no whole-element spelling
            // for this byte displacement.
            let (AddressBase::Symbolic(_), OffsetView::Constant(bytes)) =
                (&base.base, base.offset.view())
            else {
                return None;
            };
            let bytes = u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)?;
            let origin = base.with_offset(AddressOffset::constant(0));
            let pointer =
                synthesize_surface_pointer(&origin, parameter_binding, state, bound_variables)?;
            if !matches!(pointer, ProgramExpression::Variable(_)) {
                return None;
            }
            Some(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(pointer),
                bytes: bytes.into(),
            })
        });
    let Some(semantic_base) = semantic_base else {
        // The pointer can come from a resource field, a call's result or an
        // earlier point while the range is viewable in the enclosing
        // proposition's memory.
        if let Some(
            base @ (SyntaxTerm::ResourceField(_)
            | SyntaxTerm::RegionResult(_)
            | SyntaxTerm::Old(_)
            | SyntaxTerm::At { .. }),
        ) =
            synthesize_surface_pointer_expression(base, parameter_binding, state, bound_variables)
        {
            return saved_range(base, element_count);
        }
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "loadability: its base pointer has no spelling".to_string()
        });
        return None;
    };
    // These counts use scalar units, regardless of the named pointer's
    // pointee (including a struct-valued proof binder). Spell those units
    // explicitly instead of relying on its historical four-byte carrier.
    let semantic_base = ProgramExpression::Cast {
        expression: Box::new(semantic_base),
        target_type: element_pointer_type,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    let surface_base = SyntaxTerm::ProgramExpression(semantic_base.clone());
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: semantic_base,
            start: ProgramExpression::value(int32(0)),
            end: native_count.clone(),
            surface: ContractSegmentSurface::Range {
                base: surface_base,
                start: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
                end: SyntaxTerm::ProgramExpression(native_count),
            },
        },
    })
}

/// `viewable(p[0..n])` with a 64-bit count, from a named pointer the range
/// starts at exactly: the count is the byte count over the pointer's
/// element width, read as written.
fn synthesize_wide_zero_based_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let named = named_range_bases(parameter_binding, Some(state), state)
        .into_iter()
        .find(|named| {
            base.shared_element_index_from_base_with_width(&named.pointer, named.width)
                .is_some_and(|start| start.operand_view().word32_constant() == Some(0))
        })?;
    let count = if named.width == 1 {
        bytes
    } else {
        match bytes.binary()? {
            (MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [left, right])
                if right.uint64_constant() == Some(u64::from(named.width)) =>
            {
                left
            }
            (MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [left, right])
                if left.uint64_constant() == Some(u64::from(named.width)) =>
            {
                right
            }
            _ => return None,
        }
    };
    let end = contract_expression_to_program_expression(&raise_written_word(
        count,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let start = ProgramExpression::value(ProgramValue::uint64_literal(0));
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.lowered,
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: named.surface,
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    })
}

fn synthesize_loaded_base_viewable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let read = base.as_loaded_value()?;
    if !read.identity.is_point_named() {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "loadability: its loaded base is not read at a named point".to_string()
        });
        return None;
    }
    let raise_pointer = |at: &ExecutionState| {
        synthesize_spelled_point_read(
            &read.point,
            &read.defining_address,
            ProgramType::Opaque.ptr(),
            parameter_binding,
            at,
            bound_variables,
        )
        .map(|(pointer, _)| pointer)
        .or_declined(|| "loadability: its loaded base's pointer read has no spelling".to_string())
    };
    let range = |base, start, end| SyntaxProposition::ResourceViewable {
        resource: ResourceSubject::SavedMemory {
            base,
            start,
            end: Some(end),
        },
    };
    let zero = || SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0)));
    let (displacement, start, end, element_pointer_type) = match read.displacement.view() {
        OffsetView::Constant(displacement) => {
            let displacement = u32::try_from(displacement).ok()?;
            let (element_count, element_pointer_type) =
                loadable_element_count(bytes, parameter_binding, state, bound_variables)?;
            (displacement, zero(), element_count, element_pointer_type)
        }
        OffsetView::Int32Scaled { index, byte_width } => {
            let start = index.operand_view();
            let scale = u32::try_from(byte_width).ok()?;
            let element_pointer_type = match scale {
                1 => ProgramType::UInt8.ptr(),
                2 => ProgramType::UInt16.ptr(),
                4 => ProgramType::Int32.ptr(),
                8 => ProgramType::UInt64.ptr(),
                _ => return None,
            };
            if let Some(byte_count) = bytes.word32_constant().filter(|count| *count != 0) {
                if !byte_count.is_multiple_of(scale) {
                    return None;
                }
                // Form the displaced base at the pointer read's point. Both
                // operands must have spellings there, including the index.
                let pointer = synthesize_at_read_origin(&read.point, state, |at| {
                    let pointer =
                        synthesize_observation_operand(raise_pointer(at)?, element_pointer_type)?;
                    let index = raise_written_word(start, parameter_binding, at, bound_variables)?;
                    Some(SyntaxTerm::Add(Box::new(pointer), Box::new(index)))
                })?;
                let count = SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(
                    byte_count / scale,
                )));
                return Some(range(pointer, zero(), count));
            }
            let end = if bytes.word32_constant() == Some(0) {
                // An empty range ends at its start, which the address retains.
                start
            } else {
                // The byte count and the address both encode the range start.
                let (count_start, end, count_width) = loadable_range_ends(bytes)?;
                if count_width != scale
                    || !crate::kernel::machine_operand_syntax_cmp(start, count_start).is_eq()
                {
                    return None;
                }
                end
            };
            let raise =
                |operand| raise_written_word(operand, parameter_binding, state, bound_variables);
            (0, raise(start)?, raise(end)?, element_pointer_type)
        }
        _ => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "loadability: its loaded base has no byte displacement spelling".to_string()
            });
            return None;
        }
    };
    let cast_base = |at: &ExecutionState| {
        let mut pointer = raise_pointer(at)?;
        if displacement != 0 {
            pointer = synthesize_byte_offset(pointer, displacement)?;
        }
        synthesize_observation_operand(pointer, element_pointer_type)
    };
    // The saved-memory spelling keeps the pointer read's selector inside
    // the range base. Form the whole load and cast at its source point so a
    // saved address cannot end up inside a cast that expects a current value.
    let base =
        synthesize_at_read_origin(&read.point, state, cast_base).or_else(|| cast_base(state))?;
    Some(range(base, start, end))
}

/// `loadable(bytes[0..n])` for one exact external byte-pointer parameter.
///
/// External argument pointers may carry a symbolic allocation offset, so the
/// general pointer synthesizer cannot treat that offset as a range index. If
/// the load starts at the exact pointer value supplied for a declared byte
/// parameter, the byte count is already the written element count. Require a
/// unique exact parameter match: an aliased parameter is not enough source
/// information to choose one spelling over another.
fn synthesize_exact_external_zero_based_byte_range(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Result<Option<SyntaxProposition>, ()> {
    if base.base != AddressBase::ExternalArgument {
        return Ok(None);
    }
    let mut matches = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter_map(|(parameter, argument)| {
            if parameter
                .interface_type()
                .pointee_type()?
                .to_kernel_type()
                .byte_width()
                != 1
            {
                return None;
            }
            let pointer = match argument {
                ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer() =>
                {
                    pointer
                }
                ProgramExpression::Variable(name) => state.locals().get(name)?.pointer()?,
                _ => return None,
            };
            (pointer.address() == base && pointer.program_type().pointee_width()? == 1)
                .then(|| crate::surface::surface_parameter_binding(parameter.binding_name()))
        });
    let Some(name) = matches.next() else {
        return Ok(None);
    };
    if matches.next().is_some() {
        return Err(());
    }
    let end = raise_written_word(bytes, parameter_binding, state, bound_variables)
        .and_then(|end| contract_expression_to_program_expression(&end))
        .ok_or(())?;
    let named = ProgramExpression::Variable(name);
    let start = ProgramExpression::value(int32(0));
    Ok(Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.clone(),
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(named),
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    }))
}

/// Recover the element endpoints and width encoded by a loadability byte count.
fn loadable_range_ends(
    bytes: MachineOperandView<'_>,
) -> Option<(MachineOperandView<'_>, MachineOperandView<'_>, u32)> {
    // scaled by the element width when that is not one byte.
    let (span, scale) = match bytes.binary() {
        Some((MachineIntegerType::Int32, MachineBinaryOp::Multiply, [left, right])) => {
            match (left.word32_constant(), right.word32_constant()) {
                (_, Some(scale)) => (left, scale),
                (Some(scale), _) => (right, scale),
                _ => return None,
            }
        }
        _ => (bytes, 1),
    };
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start])) = span.binary()
    else {
        return None;
    };
    Some((start, end, scale))
}

/// `loadable(p[a..b])`: a range of one named pointer, the form a contract
/// writes when neither end of the range is the object's own start.
///
/// A call requirement lowered from such a clause keeps the written ends: its
/// byte count is `(b - a)` scaled by the element, and its base pointer is
/// `p` displaced by `a` elements. Both survive only if the range is spelled
/// back over the same named pointer, so this reads `a` out of the pointer
/// offset rather than folding it into the base as the zero-based form does.
/// A spelling whose ends differ re-lowers to a different byte count, which
/// is exactly what the caller's round-trip check rejects.
fn synthesize_named_range_loadable_segment(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if let Some(segment) = synthesize_struct_loadable_segment(base, bytes, parameter_binding, state)
    {
        return Some(segment);
    }
    // A one-element byte range is either the producer's folded representation
    // of `bytes[index..index + 1]` or its exact constant byte count. Handle it
    // before the historical folded-range paths so the source index comes from
    // the exact external parameter displacement rather than a same-block
    // inference.
    if base.base == AddressBase::ExternalArgument
        && is_one_element_byte_count(bytes)
        && let Some(special) = synthesize_external_symbolic_element_range(
            base,
            bytes,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(special);
    }
    let named_pointer_state =
        if base.base == AddressBase::ExternalArgument && is_reduced_one_element_byte_count(bytes) {
            None
        } else {
            Some(state)
        };
    if let Some(byte_count) = bytes.word32_constant() {
        let (named, start) = named_range_bases(parameter_binding, named_pointer_state, state)
            .into_iter()
            .find_map(|named| {
                if matches!(named.pointer.offset.view(), OffsetView::Constant(0))
                    || !byte_count.is_multiple_of(named.width)
                {
                    return None;
                }
                let start =
                    base.shared_element_index_from_base_with_width(&named.pointer, named.width)?;
                (start.operand_view().word32_constant()? != 0).then_some((named, start))
            })?;
        let format = MachineIntegerType::Int32;
        let start_root = KernelTerm::retained_machine_operand(format, start.operand_view());
        let length = KernelTerm::int32_literal(byte_count / named.width);
        let operands = [start_root, length];
        let sum = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, operands.clone());
        let end =
            crate::kernel::proof::equality_rewrite::rebuild_selected_machine_node(&sum, &operands)?;
        let raise = |operand| {
            contract_expression_to_program_expression(&raise_written_word(
                operand,
                parameter_binding,
                state,
                bound_variables,
            )?)
        };
        let start = raise(start.operand_view())?;
        let end = raise(MachineOperandView::Shared(&end))?;
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: named.lowered,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: named.surface,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    let (start, end, scale) = loadable_range_ends(bytes)?;
    // The named pointer this range starts from, and the element index the
    // requirement's base pointer sits at within it.
    let named = named_range_bases(parameter_binding, named_pointer_state, state)
        .into_iter()
        .find(|named| {
            named.width == scale
                && base
                    .shared_element_index_from_base_with_width(&named.pointer, named.width)
                    .is_some_and(|index| {
                        crate::kernel::machine_operand_syntax_cmp(index.operand_view(), start)
                            .is_eq()
                    })
        })?;
    let start = raise_written_word(start, parameter_binding, state, bound_variables)?;
    let end = raise_written_word(end, parameter_binding, state, bound_variables)?;
    let (Some(native_start), Some(native_end)) = (
        contract_expression_to_program_expression(&start),
        contract_expression_to_program_expression(&end),
    ) else {
        // A bound can name a saved value even when no current C expression
        // evaluates to it. Keep that bound in the memory descriptor.
        return Some(SyntaxProposition::ResourceViewable {
            resource: ResourceSubject::SavedMemory {
                base: named.surface,
                start,
                end: Some(end),
            },
        });
    };
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.lowered,
            start: native_start,
            end: native_end,
            surface: ContractSegmentSurface::Range {
                base: named.surface,
                start,
                end,
            },
        },
    })
}

/// Recover the written range for a one-element byte load emitted by
/// `loadable(bytes[index..index + 1])`. This is deliberately narrower than
/// `Address::shared_element_index_from_base_with_width`: only a declared external
/// parameter, an exact direct displacement from that parameter's pointer, and
/// a one-byte element are authoritative enough to reconstruct the spelling.
/// The producer may retain either the exact constant `1` or the unreduced
/// `(index + 1) - index` form.
fn synthesize_external_symbolic_element_range(
    base: &Address,
    bytes: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (name, index) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let named_base = match argument {
                ProgramExpression::Value(literal_value)
                    if let Some(pointer) = literal_value.value().pointer() =>
                {
                    pointer
                }
                // Call-site arguments normally have already been evaluated
                // to values, but a retained call requirement can carry the
                // caller's exact variable expression instead. Resolve only
                // that selected name through the current state's indexed
                // local binding; do not infer a pointer from ambient facts.
                ProgramExpression::Variable(name) => state.locals().get(name)?.pointer()?,
                _ => return None,
            };
            if parameter
                .interface_type()
                .pointee_type()?
                .to_kernel_type()
                .byte_width()
                != 1
                || named_base.program_type().pointee_width()? != 1
                || named_base.address().base != AddressBase::ExternalArgument
                || base.base != AddressBase::ExternalArgument
            {
                return None;
            }
            let index = match base.offset.view() {
                OffsetView::Add(left, right) if left == &named_base.address().offset => {
                    int32_scaled_value(right, 1)?
                }
                OffsetView::Add(left, right) if right == &named_base.address().offset => {
                    int32_scaled_value(left, 1)?
                }
                // `bytes` itself can be at offset zero, in which case the
                // canonical pointer offset drops the zero-valued add.
                _ if matches!(named_base.address().offset.view(), OffsetView::Constant(0)) => {
                    int32_scaled_value(&base.offset, 1)?
                }
                _ => return None,
            };
            if bytes.written_word32_bits() != Some(1) {
                let (
                    MachineIntegerType::Int32,
                    crate::kernel::MachineBinaryOp::Subtract,
                    [end, start],
                ) = bytes.binary()?
                else {
                    return None;
                };
                if !crate::kernel::machine_operand_syntax_cmp(start, index.operand_view()).is_eq()
                    || !end.is_int32_successor_of(index.operand_view())
                {
                    return None;
                }
            }
            index.operand_view().written_word32().is_none().then_some((
                crate::surface::surface_parameter_binding(parameter.binding_name()),
                index,
            ))
        })?;
    if bytes.written_word32_bits() == Some(1) {
        // Keep the byte count constant in the re-lowered proposition by
        // moving the symbolic index into the named pointer expression and
        // spelling a zero-based one-byte range over that displaced pointer.
        let semantic_base =
            synthesize_surface_pointer(base, parameter_binding, state, bound_variables)?;
        let surface_base = SyntaxTerm::ProgramExpression(semantic_base.clone());
        let start = ProgramExpression::value(int32(0));
        let end = ProgramExpression::value(int32(1));
        return Some(SyntaxProposition::Loadable {
            segment: ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: semantic_base,
                start: start.clone(),
                end: end.clone(),
                surface: ContractSegmentSurface::Range {
                    base: surface_base,
                    start: SyntaxTerm::ProgramExpression(start),
                    end: SyntaxTerm::ProgramExpression(end),
                },
            },
        });
    }
    let start = contract_expression_to_program_expression(&raise_written_word(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let (_, _, [end, _]) = bytes.binary()?;
    let end = contract_expression_to_program_expression(&raise_written_word(
        end,
        parameter_binding,
        state,
        bound_variables,
    )?)?;
    let named = ProgramExpression::Variable(surface_local_name(name));
    Some(SyntaxProposition::Loadable {
        segment: ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: named.clone(),
            start: start.clone(),
            end: end.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(named),
                start: SyntaxTerm::ProgramExpression(start),
                end: SyntaxTerm::ProgramExpression(end),
            },
        },
    })
}

fn is_reduced_one_element_byte_count(bytes: MachineOperandView<'_>) -> bool {
    let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [end, start])) = bytes.binary()
    else {
        return false;
    };
    end.is_int32_successor_of(start)
}

fn is_one_element_byte_count(bytes: MachineOperandView<'_>) -> bool {
    bytes.written_word32_bits() == Some(1) || is_reduced_one_element_byte_count(bytes)
}

fn int32_scaled_value(
    offset: &AddressOffset,
    width: i64,
) -> Option<crate::kernel::SharedMachineIntegerTerm> {
    match offset.view() {
        OffsetView::Int32Scaled { index, byte_width } if byte_width == width => Some(index),
        _ => None,
    }
}

/// The struct a pointer parameter points at, recorded on the parameter as
/// `range_struct_owners` reads it.
fn pointer_parameter_struct(
    parameter: &crate::languages::interface::ImportedParameter,
) -> Option<&crate::languages::interface::RecordLayout> {
    parameter.struct_layout()
}

/// Every pointer this proof context can name, with the element width its
/// declared type steps by: the call's own parameters first, then the state's
/// pointer locals. The walk is over those two named lists only.
/// The pointers parameters and locals name, each with its element width: a
/// pointer itself, or a Rust slice's data pointer, `s.as_ptr()`
/// (`design/rust-slice-values.md`, step 3b).
fn named_pointer_bases<'a>(
    parameter_binding: ParameterBinding<'a>,
    state: Option<&'a ExecutionState>,
) -> impl Iterator<Item = (ProgramExpression, crate::kernel::Pointer, u32)> + 'a {
    let named = |name: crate::kernel::BindingName, base: &crate::kernel::Pointer| {
        let name = ProgramExpression::Variable(name);
        if base.is_wide() {
            let element @ crate::kernel::ProgramType::Pointer(
                interned!(crate::kernel::ProgramType::Slice(_) | crate::kernel::ProgramType::Str),
            ) = base.program_type()
            else {
                return None;
            };
            let width = element.slice_element()?.byte_width();
            return Some((
                ProgramExpression::SliceData(Box::new(name)),
                base.as_ptr(),
                width,
            ));
        }
        let width = base.program_type().pointee_width()?;
        Some((name, base.clone(), width))
    };
    // A struct pointer's range counts whole structs, as lowering counts
    // `p[a..b]`; its four-byte carrier type is not its element.
    let parameter_structs = parameter_binding
        .parameters
        .iter()
        .filter_map(|parameter| {
            parameter.interface_type().pointee_type()?;
            Some((
                parameter.binding_name(),
                pointer_parameter_struct(parameter)?.size(),
            ))
        })
        .collect::<BTreeMap<_, _>>();
    let parameter_structs = std::rc::Rc::new(parameter_structs);
    let struct_width = |size: crate::kernel::LayoutSize| match size {
        crate::kernel::LayoutSize::Bytes(size) => Some(size),
        crate::kernel::LayoutSize::Of(_) => None,
    };
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter_map(move |(parameter, argument)| {
            let base = argument.pointer_literal()?;
            let name = crate::surface::surface_parameter_binding(parameter.binding_name());
            // A reassigned parameter's name no longer spells its entry value.
            if state.is_some_and(|state| !parameter_names_its_argument(&name, argument, state)) {
                return None;
            }
            if base.is_wide() {
                return named(name, base);
            }
            let pointee = parameter.interface_type().pointee_type()?;
            let width = match pointer_parameter_struct(parameter) {
                Some(layout) => struct_width(layout.size())?,
                None => pointee.to_kernel_type().byte_width(),
            };
            Some((ProgramExpression::Variable(name), base.clone(), width))
        })
        .chain(state.into_iter().flat_map(move |state| {
            let parameter_structs = parameter_structs.clone();
            state
                .locals()
                .object_values()
                .filter_map(move |(name, value)| {
                    let (surface, base, width) = named(surface_local_name(name), value.pointer()?)?;
                    // A parameter is a local of the frame too; its declared
                    // struct comes from the signature.
                    let size = SYNTHESIS_STRUCT_OWNERS
                        .with(|slot| {
                            slot.borrow()
                                .as_ref()
                                .and_then(|owners| owners.locals.get(name))
                                .map(crate::languages::interface::RecordLayout::size)
                        })
                        .or_else(|| parameter_structs.get(name).copied());
                    let width = match size {
                        Some(size) => struct_width(size)?,
                        None => width,
                    };
                    Some((surface, base, width))
                })
        }))
}

/// Synthesize the internal equation emitted when a memory read is assigned a
/// registered load identity. The variable is not a source-level identifier;
/// spell both sides through the registered pointer, anchored at the state
/// named by the load.  Keeping this separate from ordinary bitvector
/// synthesis is important: the latter may deliberately resolve a load to a
/// current-state value, while this equation must retain its memory version.
fn synthesize_load_defining_equation(
    variable: &Variable,
    point: &crate::kernel::ProgramPoint,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let (registered_point, registered_pointer) =
        crate::kernel::registered_load_point_for_variable(variable)?;
    // The defining equation carries the canonical state that was recorded
    // with this variable. A merely equivalent load from another memory would
    // erase the epoch the equation is required to preserve.
    if registered_point != *point || registered_pointer != *pointer {
        return None;
    }

    let synthesize_at = |retained_state: &ExecutionState| {
        let load = registered_load_in_state(variable, retained_state)?;
        // Let the ordinary load spelling select a qualified source, an exact
        // local cell, a field, or the pointer/load fallback. It receives the
        // state-specific load above, so the selected source cannot drift
        // to another epoch while the defining equation is presented.
        let loaded = load.integer_operand()?;
        let left = raise_kernel_term(
            &KernelTerm::try_variable(loaded.ty().clone(), *variable)?,
            parameter_binding,
            retained_state,
            bound_variables,
        )?;
        let right = raise_kernel_term(&loaded, parameter_binding, retained_state, bound_variables)?;
        Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        })
    };

    if registered_load_in_state(variable, state).is_some() {
        return synthesize_at(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && registered_load_in_state(variable, &entry).is_some()
    {
        return synthesize_at(&entry).map(|proposition| SyntaxProposition::At {
            selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            }),
            proposition: Box::new(proposition),
        });
    }
    SYNTHESIS_REFERENCE_STATE
        .with(|slot| {
            let slot = slot.borrow();
            let (retained_state, selector) = slot.as_ref()?;
            registered_load_in_state(variable, retained_state)?;
            synthesize_at(retained_state).map(|proposition| SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(proposition),
            })
        })
        .or_else(|| {
            let read = crate::kernel::registered_load_read_for_variable(variable)?;
            let (selector, retained_state) = recorded_point_of_load(&read)?;
            synthesize_at(&retained_state).map(|proposition| SyntaxProposition::At {
                selector,
                proposition: Box::new(proposition),
            })
        })
}

/// `byte != 0` for a variable a join introduced as the byte of a `_Bool`
/// local: that local, `at(point, name)`, at the newest recorded point where
/// its storage came to hold the byte. One lookup in the recorded-cell index,
/// checked against the storage at that point.
fn synthesize_recorded_boolean_local(byte: MachineOperandView<'_>) -> Option<SyntaxTerm> {
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, state) = points.newest_point_holding_cell_integer(byte)?;
        let name = state
            .locals()
            .name_for_slot(points.newest_cell_holding(byte)?)?;
        let held = state.retained_scalar_local_value(name)?;
        if state.locals().scalar_object_type(name) != Some(ProgramType::Bool)
            || !has_surface_iterator_binding(name)
            || !crate::kernel::value_holds_operand(&held, byte)
        {
            return None;
        }
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(program_operand(ProgramExpression::Variable(
                surface_local_name(name),
            ))),
        })
    })
}

/// The canonical Boolean cell read is an unsigned byte tested against zero.
/// Use its Boolean load spelling when the read's memory identifies a Boolean
/// object. The same comparison over arbitrary bytes keeps its comparison
/// spelling, since it can be valid where a typed Boolean access is refused.
fn synthesize_boolean_cell_read(
    zero_test: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let crate::kernel::BooleanOperandView::Shared(root) = zero_test;
    let crate::kernel::KernelTermNode::BoolCompare {
        format: MachineIntegerType::UInt8,
        relation: CompareRelation::Equal,
        arguments,
    } = root.node()
    else {
        return None;
    };
    let [left, right] = arguments.each_ref().map(MachineOperandView::Shared);
    if right.written_leaf()?
        != crate::kernel::WrittenMachineLeaf::Literal(MachineIntegerType::UInt8, 0)
    {
        return None;
    }
    if left.variable().is_some() {
        return synthesize_recorded_boolean_local(left);
    }
    let (point, address, crate::kernel::LoadKind::UInt8) = left.written_read_point()? else {
        return None;
    };
    if point.read_version_id().is_some() {
        return synthesize_point_read(
            point,
            &address,
            ProgramType::Bool,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if !point.seen_memory().memory().has_boolean_cell_type(&address) {
        return None;
    }
    // A snapshot read can use a typed Boolean spelling only where lowering
    // still uses a detached view. A certified point gives the spelling its
    // own point-keyed read.
    let selects_read = |state: &ExecutionState| {
        crate::kernel::intern_memory_ref(state.memory()) == point.seen_memory()
            && !state.program_point().has_certified_read_view()
    };
    let expression = |state: &ExecutionState| {
        Some(synthesize_typed_load(
            synthesize_surface_pointer_expression(
                &address,
                parameter_binding,
                state,
                bound_variables,
            )?,
            ProgramType::Bool,
        ))
    };
    if selects_read(state) {
        return expression(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && selects_read(&entry)
    {
        return Some(SyntaxTerm::Old(Box::new(expression(&entry)?)));
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.point_reading_memory(&point.seen_memory())?;
        selects_read(recorded).then_some(())?;
        Some(SyntaxTerm::At {
            selector: selector.clone(),
            expression: Box::new(expression(recorded)?),
        })
    })
}

/// Spell a retained `Bool` word from its truth. A cast's condition that is
/// itself a `Bool` value form raises as that value.
fn synthesize_retained_bool(
    word: &crate::kernel::RetainedBool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let condition = crate::kernel::StoredConditionTerm::from_root(word.truth())?;
    let cast = matches!(
        word.operand_view(),
        MachineOperandView::Shared(root)
            if matches!(root.node(), crate::kernel::KernelTermNode::BoolCast { .. })
    );
    if cast
        && let Some(root) = condition.root()
        && condition.operand_view().is_bool_value_form()
    {
        return raise_kernel_term(root, parameter_binding, state, bound_variables);
    }
    synthesize_surface_bool(
        condition.producer_view(),
        parameter_binding,
        state,
        bound_variables,
    )
}

// Large leaf temporaries must not occupy every recursive connective frame.
#[inline(never)]
/// Spell a logical Bool by its structure, including Bool operands of calls.
fn synthesize_surface_bool(
    view: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("bool", &view),
        || synthesize_surface_bool_unaudited(view, parameter_binding, state, bound_variables),
    )
}

/// An unbound Boolean needs a name for its byte. Raising the cast itself
/// would ask for the very same Boolean. A recorded cell retries the lookup
/// with the recorded points out of scope, so it can only retry once.
fn synthesize_boolean_byte_holding(
    byte: &KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_bitvector_holding(
        MachineOperandView::Shared(byte),
        parameter_binding,
        state,
        |cell_state| synthesize_boolean_byte_holding(byte, parameter_binding, cell_state),
    )
    .flatten()
}

fn synthesize_surface_bool_unaudited(
    view: crate::kernel::BooleanOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("bool")?;
    crate::instrumentation::record_deterministic_work(1);
    if let Some(value) = view.constant() {
        return Some(bool_literal(value));
    }
    let operand = |child| synthesize_surface_bool(child, parameter_binding, state, bound_variables);
    if let Some([guard, yes, no]) = view.conditional() {
        if yes.constant() == Some(false)
            && no.constant() == Some(true)
            && let Some(read) =
                synthesize_boolean_cell_read(guard, parameter_binding, state, bound_variables)
        {
            return Some(read);
        }
        return Some(SyntaxTerm::If {
            condition: Box::new(bool_truth(operand(guard)?)),
            then_branch: Box::new(operand(yes)?),
            else_branch: Box::new(operand(no)?),
        });
    }
    if let Some([left, right]) = view.equality() {
        return noted_bool_value(SyntaxProposition::Comparison {
            left: operand(left)?,
            operator: ComparisonOperator::Equal,
            right: operand(right)?,
        })
        .ok();
    }
    if let Some(application) = view.written_call() {
        return synthesize_surface_call(
            application.name(),
            application.arguments(),
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Some(variable) = view.variable() {
        if let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
        {
            return Some(name.reference());
        }
        let byte = KernelTerm::bool_cast(
            MachineIntegerType::UInt8,
            crate::kernel::StoredConditionTerm::variable(*variable).kernel_operand(),
        )
        .expect("a logical variable");
        return synthesize_boolean_byte_holding(&byte, parameter_binding, state);
    }
    if let Some((format, operation, operands)) = view.overflow() {
        return synthesize_written_overflow_bool(
            format,
            operation,
            operands,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let crate::kernel::BooleanOperandView::Shared(root) = view
        && view.float_predicate().is_some()
    {
        return raise_kernel_term(root, parameter_binding, state, bound_variables);
    }
    noted_bool_value(synthesize_surface_atomic_proposition(
        &Proposition::condition_is(view.stored_field(), true),
        parameter_binding,
        state,
        bound_variables,
    )?)
    .ok()
}

/// A Boolean result has a byte carrier just like a local. Only the
/// contract binding gets its type from the returned value. A program
/// local also named `result` still gets its own type from the state.
fn names_bool_binding(expression: &SyntaxTerm, state: &ExecutionState) -> bool {
    match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            crate::kernel::BindingName::ContractResult,
        )) => SYNTHESIS_RESULT_VARIABLE
            .with(|slot| matches!(slot.get(), Some((_, ProgramType::Bool)))),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::Bool),
        SyntaxTerm::ProgramBinding(name) => state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::Bool),
        SyntaxTerm::At { expression, .. } => names_bool_binding(expression, state),
        _ => false,
    }
}

fn raise_narrow_literal_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    [left, right]: [MachineOperandView<'_>; 2],
    truth: bool,
) -> Option<SyntaxProposition> {
    if !matches!(format.bits(), 8 | 16) {
        return None;
    }
    let operand = |term: MachineOperandView<'_>| {
        // Narrow suffixes require a Rust sidecar. An int32 literal under
        // this explicit cast preserves the carrier in all sidecars.
        let value: i32 = term
            .written_literal()?
            .constant_at(format)?
            .to_integer()
            .try_into()
            .expect("a narrow value fits int32");
        synthesize_observation_operand(
            SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(value as u32))),
            format.program_type(),
        )
    };
    let comparison = SyntaxProposition::Comparison {
        left: operand(left)?,
        operator: relation.into(),
        right: operand(right)?,
    };
    Some(if truth {
        comparison
    } else {
        SyntaxProposition::Not(Box::new(comparison))
    })
}

/// Notes why a raise route declined, for the raise-lower audit, and passes
/// the result on: an `unraised` record then names the route and its cause
/// instead of the bare proposition kind. A cause noted beneath the route
/// takes precedence ([`note_decline`]); the reason is built only while the
/// audit raises a fact.
///
/// [`note_decline`]: crate::surface::proof::raise_lower_audit::note_decline
trait OrDeclined<T> {
    fn or_declined(self, reason: impl FnOnce() -> String) -> Option<T>;
}

impl<T> OrDeclined<T> for Option<T> {
    fn or_declined(self, reason: impl FnOnce() -> String) -> Option<T> {
        if self.is_none() {
            crate::surface::proof::raise_lower_audit::note_decline(reason);
        }
        self
    }
}

/// The recorded state at `state`'s own point `id` that holds `memory`, when
/// `state` does not. Proof steps name more cells of a point's memory, so a
/// fact stated about the state recorded there reads an earlier view of it,
/// which only that point's selector lowers back to. One keyed lookup.
fn recorded_view_of_current_point(
    state: &ExecutionState,
    memory: &SymbolicMemory,
    id: Option<&crate::kernel::program_point::ProgramPointId>,
) -> Option<(ProgramPointSelector, ExecutionState)> {
    let id = *id?;
    if state.observation_point_id() != Some(id) || state.memory() == memory {
        return None;
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let selector = points.point_name(id)?;
        let recorded = points.get_exact(selector)?;
        (recorded.memory() == memory).then(|| (selector.clone(), recorded.clone()))
    })
}

fn synthesize_surface_atomic_proposition(
    proposition: &Proposition,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if let Proposition::ConditionIs(condition, zero) = proposition
        && let Some(read) = synthesize_boolean_cell_read(
            condition.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(SyntaxProposition::Comparison {
            left: read,
            operator: ComparisonOperator::Equal,
            right: bool_literal(!*zero),
        });
    }
    if let Proposition::ConditionIs(condition, value) = proposition {
        let operand = condition.operand_view();
        let equality = if *value {
            ComparisonOperator::Equal
        } else {
            ComparisonOperator::NotEqual
        };
        if let Some((format, operation, arguments)) = operand.overflow() {
            return synthesize_overflow_proposition(
                format,
                operation,
                arguments,
                *value,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        if let crate::kernel::KernelTermNode::PointerTermEqual {
            arguments: [left, right],
        } = operand.root().node()
        {
            return Some(SyntaxProposition::Comparison {
                left: raise_kernel_term(left, parameter_binding, state, bound_variables)?,
                operator: equality,
                right: raise_kernel_term(right, parameter_binding, state, bound_variables)?,
            });
        }
        if let Some(pair) = condition.pointer_equality() {
            return synthesize_pointer_equality_proposition(
                pair,
                equality,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        if let Some([left, right]) = operand.algebraic_equality() {
            return Some(SyntaxProposition::Comparison {
                left: raise_kernel_term(&left, parameter_binding, state, bound_variables)?,
                operator: equality,
                right: raise_kernel_term(&right, parameter_binding, state, bound_variables)?,
            });
        }
        // A comparison of Bool literals must lower to the written comparison.
        if let Some([left, right]) = operand.equality()
            && let (Some(left), Some(right)) = (left.constant(), right.constant())
        {
            return Some(SyntaxProposition::Comparison {
                left: bool_literal(left),
                operator: equality,
                right: bool_literal(right),
            });
        }
        if let crate::kernel::KernelTermNode::BoolCompare {
            format,
            relation,
            arguments,
        } = operand.root().node()
            && let Some(comparison) = raise_narrow_literal_comparison(
                *format,
                *relation,
                arguments.each_ref().map(MachineOperandView::Shared),
                *value,
            )
        {
            return Some(comparison);
        }
        // An equality of two Bool values is the comparison the source
        // writes, `result == (a and b)`, not a test of its reified value.
        if let Some([left, right]) = operand.equality() {
            return Some(SyntaxProposition::Comparison {
                left: raise_kernel_term(left.root(), parameter_binding, state, bound_variables)?,
                operator: equality,
                right: raise_kernel_term(right.root(), parameter_binding, state, bound_variables)?,
            });
        }
        if operand.variable().is_some() || operand.is_bool_value_form() {
            let term =
                raise_kernel_term(operand.root(), parameter_binding, state, bound_variables)?;
            let claim = bool_truth(term);
            return Some(if *value {
                claim
            } else {
                SyntaxProposition::Not(Box::new(claim))
            });
        }
    }
    if let Proposition::ConditionIs(condition, value) = proposition
        && let Some((operator, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(
                condition.operand_view(),
            )
    {
        // An undecided Integer comparison of observations of one machine
        // format is the native comparison the source writes, which lowering
        // observes: the kernel names it, `p[0] == 3` for
        // `to_integer(p[0]) == 3`.
        if condition.root().is_some_and(|root| {
            matches!(root.node(), crate::kernel::KernelTermNode::IntegerCompare { .. })
        }) && let Some((native, truth)) =
            crate::kernel::machine_integer::comparison::structural_native_comparison_of_integer_operands(
                operator, &operands, *value,
            )
            // Over arithmetic, the Integer spelling is the written one: a
            // native comparison of C arithmetic lowers as its observations.
            && native.root().is_some_and(|root| {
                matches!(root.node(), crate::kernel::KernelTermNode::BoolCompare { arguments, .. }
                    if arguments.iter().all(|argument| !matches!(argument.node(), crate::kernel::KernelTermNode::MachineBinary { .. })))
            })
        {
            return synthesize_surface_atomic_proposition(
                &Proposition::condition_is(native, truth),
                parameter_binding,
                state,
                bound_variables,
            );
        }
        return raise_integer_comparison(
            operator,
            &operands,
            *value,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Proposition::ConditionIs(condition, polarity) = proposition
        && let Some((format, relation, operands)) = condition.producer_view().comparison()
        && let Some((observed, operator)) =
            comparison_observation_format(format, relation, operands)
    {
        let [left, right] = operands;
        return integer_observation_comparison(
            &left.observe(observed)?.into(),
            operator,
            &right.observe(observed)?.into(),
            *polarity,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if let Proposition::ConditionIs(condition, true) = proposition
        && let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [left, right],
        )) = condition.producer_view().comparison()
        && let Some(variable) = left.written_input_view().variable()
        && crate::kernel::is_load_variable(variable)
        && let Some((point, pointer, kind)) = right.written_read_parts()
        && crate::kernel::registered_load_kind_for_variable(variable) == Some(kind)
    {
        return synthesize_load_defining_equation(
            variable,
            point,
            pointer,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    // The comparison's operands as the condition retains them, read without
    // exporting either word.
    let machine_comparison = match proposition {
        Proposition::ConditionIs(condition, truth) => condition
            .producer_view()
            .comparison()
            .map(|(format, relation, operands)| (format, relation, operands, *truth)),
        _ => None,
    };
    // A `bool` local's truth, C's test `w != 0` at `uint8` of its carrier:
    // the claim on the local, `w` or `not w`, which is what a claim on it
    // lowers to. Compared with an integer, as `w != 0`, it would not lower.
    if let Some((MachineIntegerType::UInt8, CompareRelation::Equal, [left, right], value)) =
        machine_comparison
        && matches!(
            right.written_literal_bits(),
            Some((MachineIntegerType::UInt8, 0))
        )
        && let Some(word) = raise_written_word(left, parameter_binding, state, bound_variables)
        && names_bool_binding(&word, state)
    {
        let claim = crate::surface::bool_truth(word);
        return Some(if value {
            SyntaxProposition::Not(Box::new(claim))
        } else {
            claim
        });
    }
    if let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = proposition {
        let raise = |value: &crate::kernel::StoredAlgebraicTerm| match value.root() {
            Some(root) => raise_kernel_term(root, parameter_binding, state, bound_variables),
            None => synthesize_surface_algebraic(
                value.old_form(),
                parameter_binding,
                state,
                bound_variables,
            ),
        };
        return Some(SyntaxProposition::Comparison {
            left: raise(left)?,
            operator: ComparisonOperator::Equal,
            right: raise(right)?,
        });
    }
    if let Proposition::Equal(Term::Sequence(left), Term::Sequence(right)) = proposition {
        return Some(SyntaxProposition::Comparison {
            left: synthesize_surface_sequence(left, parameter_binding, state, bound_variables)?,
            operator: ComparisonOperator::Equal,
            right: synthesize_surface_sequence(right, parameter_binding, state, bound_variables)?,
        });
    }
    if let Proposition::SequenceMembership { element, sequence } = proposition {
        let element = synthesize_retained_sequence_element(
            element.retained(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(SyntaxProposition::Comparison {
            left: element,
            operator: ComparisonOperator::In,
            right: synthesize_surface_sequence(
                sequence,
                parameter_binding,
                state,
                bound_variables,
            )?,
        });
    }
    // Each predicate argument carries its own value. In particular, an
    // array argument can name the version of memory it reads.
    if let Proposition::Predicate {
        name,
        arguments: kernel_arguments,
    } = proposition
    {
        if let Some(surface) = super::program_termination::predicate_spelling(name) {
            return Some(surface);
        }
        // Type evidence about a pointer is `is_a<T>(p)`. Its class is the one
        // the predicate's name spells, which names this exact fact; the
        // pointer need not carry evidence of it, as a null pointer or one a
        // pointer equality rewrote does not.
        if crate::kernel::is_object_type_predicate_name(name) {
            let [Term::ProgramValue(argument)] = kernel_arguments.as_slice() else {
                return None
                    .or_declined(|| format!("predicate {name}: is_a takes one program value"));
            };
            let pointer = argument
                .pointer()
                .or_declined(|| format!("predicate {name}: is_a argument is not a pointer"))?;
            let class = crate::kernel::object_type_predicate_class(name)
                .or_declined(|| format!("predicate {name}: names no class is_a<T> can write"))?;
            let pointer = if pointer.is_null() && pointer.program_type().is_thin_pointer() {
                // The address of null loses the native carrier retained
                // by the type-evidence predicate's argument.
                synthesize_observation_operand(
                    SyntaxTerm::IntegerLiteral("0".into()),
                    pointer.program_type(),
                )?
            } else {
                synthesize_surface_pointer_expression(
                    pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            };
            return Some(SyntaxProposition::IsA { class, pointer });
        }
        if let Some((owner, claim)) = crate::kernel::opaque_bounds_claim(proposition) {
            return raise_opaque_bounds_claim(
                &owner,
                &claim,
                parameter_binding,
                state,
                bound_variables,
            )
            .map(|expression| SyntaxProposition::Defined { expression })
            .or_declined(|| format!("predicate {name}: no named pointer has these bounds"));
        }
        let mut call_arguments = Vec::new();
        let mut index = usize::from(matches!(
            kernel_arguments.first(),
            Some(Term::ExecutionState(_))
        ));
        while index < kernel_arguments.len() {
            match &kernel_arguments[index] {
                Term::ArrayReadPoint(point) => {
                    let Some(Term::ProgramValue(value)) = kernel_arguments.get(index + 1) else {
                        return None.or_declined(|| {
                            format!(
                                "predicate {name}: argument {index} is a read point \
                                 without a program value after it"
                            )
                        });
                    };
                    let pointer = value.pointer().or_declined(|| {
                        format!("predicate {name}: argument {index}'s value is not a pointer")
                    })?;
                    let raise_argument = |selected: &ExecutionState| {
                        raise_predicate_pointer_argument(
                            pointer,
                            parameter_binding,
                            selected,
                            bound_variables,
                        )
                    };
                    // The current state's array read can select the retained
                    // version even if the point that introduced it has no name.
                    let current = if point.is_whole_state_read() {
                        state.program_point().for_whole_state_read()
                    } else {
                        crate::kernel::predicate_array_read_point(
                            state.program_point(),
                            Some(pointer),
                        )
                    };
                    let argument = if current == *point {
                        raise_argument(state)
                    } else {
                        synthesize_at_read_origin(point, state, raise_argument)
                    };
                    call_arguments.push(argument.or_declined(|| {
                        format!(
                            "predicate {name}: argument {index}'s pointer is unspelled \
                             at its read point"
                        )
                    })?);
                    index += 2;
                }
                Term::ProgramValue(value) => {
                    let expression = if let Some(pointer) = value.pointer() {
                        let raise = if name == crate::kernel::POINTER_DISTANCE_PREDICATE_NAME {
                            raise_distance_operand
                        } else {
                            raise_predicate_pointer_argument
                        };
                        raise(pointer, parameter_binding, state, bound_variables).or_declined(
                            || format!("predicate {name}: argument {index}'s pointer is unspelled"),
                        )?
                    } else {
                        MachineIntegerType::from_program_type(value.program_type()).or_declined(
                            || {
                                format!(
                                    "predicate {name}: argument {index} is a {:?}, \
                                     not a pointer or machine integer",
                                    value.program_type()
                                )
                            },
                        )?;
                        // As a call argument: an address or a tag on one is
                        // spelled by its numeric operand.
                        if let Some(root) = value
                            .producer_root()
                            .or_else(|| value.retained().computed_address_word())
                        {
                            raise_kernel_term(&root, parameter_binding, state, bound_variables)
                                .map(|argument| typed_word_operand(argument, value.program_type()))
                                .or_declined(|| {
                                    format!(
                                        "predicate {name}: argument {index}'s value is unspelled"
                                    )
                                })?
                        } else {
                            return None.or_declined(|| {
                                format!(
                                    "predicate {name}: argument {index} has no written \
                                         machine word"
                                )
                            });
                        }
                    };
                    call_arguments.push(expression);
                    index += 1;
                }
                other => {
                    return None.or_declined(|| {
                        format!(
                            "predicate {name}: argument {index} is a {}",
                            crate::surface::proof::raise_lower_audit::term_head("term", other)
                        )
                    });
                }
            }
        }
        if name == crate::kernel::POINTER_DISTANCE_PREDICATE_NAME {
            let [left, right]: [_; 2] = call_arguments.try_into().ok()?;
            return Some(SyntaxProposition::Defined {
                expression: SyntaxTerm::Subtract(Box::new(left), Box::new(right)),
            });
        }
        let source = crate::kernel::predicate_source_name(name)
            .or_declined(|| format!("predicate {name}: no source name"))?;
        let (name, arguments) = generics::raise_call(source, call_arguments)
            .or_declined(|| format!("predicate {name}: no source type arguments"))?;
        return Some(SyntaxProposition::PredicateCall { name, arguments });
    }
    if let Proposition::ResourceViewable {
        memory, resource, ..
    } = proposition
    {
        let viewable = SyntaxProposition::ResourceViewable {
            resource: synthesize_surface_resource_subject(
                resource,
                parameter_binding,
                state,
                bound_variables,
            )?,
        };
        if state.memory() == memory {
            return Some(viewable);
        }
        let selector = if SYNTHESIS_ENTRY_STATE.with(|slot| {
            slot.borrow()
                .as_ref()
                .is_some_and(|entry| entry.memory() == memory)
        }) {
            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            })
        } else {
            SYNTHESIS_REFERENCE_STATE.with(|slot| {
                let slot = slot.borrow();
                let (retained_state, selector) = slot.as_ref()?;
                (retained_state.memory() == memory).then(|| selector.clone())
            })?
        };
        return Some(SyntaxProposition::At {
            selector,
            proposition: Box::new(viewable),
        });
    }
    if let Proposition::ResourceContains { parent, child } = proposition {
        if let (Resource::Composite { name, arguments }, Resource::Iterated(clause)) =
            (parent.as_ref(), child.as_ref())
            && name == clause.owner()
            && clause.holes().is_empty()
            && SYNTHESIS_ITERATED_PROJECTIONS.with(|slot| {
                let projections = slot.borrow();
                projections
                    .as_ref()
                    .and_then(|projections| projections.get(name))
                    .and_then(|projection| {
                        crate::kernel::program_iterated_projection(state, projection, arguments)
                    })
                    .as_ref()
                    == Some(child.as_ref())
            })
        {
            let parent = synthesize_surface_resource_subject(
                parent,
                parameter_binding,
                state,
                bound_variables,
            )?;
            let mut child = parent.clone();
            let ResourceSubject::Declared { whole_iterated, .. } = &mut child else {
                return None;
            };
            *whole_iterated = true;
            return Some(SyntaxProposition::Contains { parent, child });
        }
        // The other side of a region's footprint is spelled against that
        // region's entry, which the footprint term names.
        let footprint_entry = |side: &Resource| {
            let Resource::Footprint(footprint) = side else {
                return None;
            };
            let region = SYNTHESIS_RECORDED_POINTS
                .with(|slot| slot.borrow().as_ref()?.footprint_region(footprint))?;
            Some(ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region,
                kind: ProgramPointKind::Entry,
            }))
        };
        let parent_entry = footprint_entry(child);
        let child_entry = footprint_entry(parent);
        return Some(SyntaxProposition::Contains {
            parent: {
                let _entry = SynthesisFootprintEntryScope::enter(parent_entry);
                synthesize_surface_resource_subject(
                    parent,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            },
            child: {
                let _entry = SynthesisFootprintEntryScope::enter(child_entry);
                synthesize_surface_resource_subject(
                    child,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            },
        });
    }
    if let Proposition::ResourceSeparate { left, right } = proposition {
        return Some(SyntaxProposition::Separate {
            left: synthesize_surface_resource_subject(
                left,
                parameter_binding,
                state,
                bound_variables,
            )?,
            right: synthesize_surface_resource_subject(
                right,
                parameter_binding,
                state,
                bound_variables,
            )?,
        });
    }
    if let Proposition::MemoryReadDefined {
        at,
        memory,
        point,
        pointer,
        value_type,
        ..
    } = proposition
    {
        let matches_point = |candidate: &ExecutionState| match at {
            Some(id) => candidate.observation_point_id() == Some(*id),
            None => candidate.memory() == memory,
        };
        let recorded_here = recorded_view_of_current_point(state, memory, at.as_ref());
        let historical = if recorded_here.is_some() {
            recorded_here
        } else if matches_point(state) {
            None
        } else {
            Some(
                SYNTHESIS_ENTRY_STATE
                    .with(|slot| {
                        let slot = slot.borrow();
                        let entry = slot.as_ref().filter(|entry| matches_point(entry))?;
                        Some((
                            ProgramPointSelector::ProgramPoint(ProgramPointRef {
                                region: CodeRegionRef::Function,
                                kind: ProgramPointKind::Entry,
                            }),
                            entry.clone(),
                        ))
                    })
                    .or_else(|| {
                        SYNTHESIS_REFERENCE_STATE.with(|slot| {
                            let slot = slot.borrow();
                            let (retained, selector) = slot.as_ref()?;
                            matches_point(retained).then(|| (selector.clone(), retained.clone()))
                        })
                    })
                    .or_else(|| {
                        SYNTHESIS_RECORDED_POINTS.with(|slot| {
                            let slot = slot.borrow();
                            let points = slot.as_ref()?;
                            // An implicit read still retains its execution point.
                            let selector = points.point_name(at.or_else(|| point.id())?)?;
                            let recorded = points.get_exact(selector)?;
                            matches_point(recorded).then(|| (selector.clone(), recorded.clone()))
                        })
                    })?,
            )
        };
        let read_state = historical.as_ref().map_or(state, |(_, state)| state);
        let indexed = synthesize_parameter_indexed_load(
            pointer,
            *value_type,
            parameter_binding,
            read_state,
            bound_variables,
        );
        let expression = indexed.or_else(|| {
            let pointer = synthesize_surface_pointer_expression(
                pointer,
                parameter_binding,
                read_state,
                bound_variables,
            )?;
            Some(synthesize_typed_load(pointer, *value_type))
        })?;
        let validity = SyntaxProposition::Defined { expression };
        return Some(match historical {
            Some((selector, _)) => SyntaxProposition::At {
                selector,
                proposition: Box::new(validity),
            },
            None => validity,
        });
    }
    if let Proposition::MemoryLoadable {
        memory,
        point,
        base,
        bytes,
        wide,
    } = proposition
    {
        // A loadability fact names the point whose state it reads; its
        // memory is that point's own (`Proposition::memory_loadable`). A
        // fact at this state's point is the bare range; one at another
        // point is spelled there, `at(point, viewable(..))`, with its range
        // read in that point's state. A point with no recorded name has no
        // spelling here.
        let current_point = point.id().is_some() && point.id() == state.memory_point().id();
        let holds = |candidate: &ExecutionState| candidate.memory() == memory;
        let entry_holding = || {
            SYNTHESIS_ENTRY_STATE.with(|slot| {
                let slot = slot.borrow();
                let entry = slot.as_ref().filter(|entry| holds(entry))?;
                Some((
                    ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                    entry.clone(),
                    "function entry",
                ))
            })
        };
        let reference_holding = || {
            SYNTHESIS_REFERENCE_STATE.with(|slot| {
                let slot = slot.borrow();
                let (retained, selector) = slot.as_ref()?;
                holds(retained).then(|| (selector.clone(), retained.clone(), "its reference point"))
            })
        };
        let recorded_holding = || {
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let slot = slot.borrow();
                let (selector, recorded) = slot.as_ref()?.recorded_point_holding(point.id()?)?;
                Some((selector.clone(), recorded.clone(), "its recorded point"))
            })
        };
        let here = current_point || holds(state);
        let historical = if here {
            None
        } else {
            let found = entry_holding()
                .or_else(reference_holding)
                .or_else(recorded_holding);
            if found.is_none() {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "loadability: no recorded point holds the memory it reads".to_string()
                });
                return None;
            }
            found
        };
        let read_state = historical.as_ref().map_or(state, |(_, state, _)| state);
        let Some(loadable) = synthesize_viewable_segment(
            base,
            bytes.operand_view(),
            *wide,
            parameter_binding,
            read_state,
            bound_variables,
        ) else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                format!(
                    "loadability: its range does not raise at {}",
                    historical
                        .as_ref()
                        .map_or("this point", |(_, _, place)| place)
                )
            });
            return None;
        };
        // A saved-memory range keeps its pointer read's selector inside its
        // base and takes the memory it is viewable in from an outer
        // selector: at this point that is the state holding the fact's
        // memory, when this state does not. A state that views its point's
        // memory with more cells named, or with padding opened, quotes the
        // point's own memory, as lowering does.
        let quotes_memory_here = || {
            holds(state)
                || (current_point
                    && Proposition::memory_loadable(
                        state.memory(),
                        state.memory_point(),
                        base.clone(),
                        bytes.clone(),
                        *wide,
                    ) == *proposition)
        };
        let historical = match historical {
            None if !quotes_memory_here()
                && matches!(
                    loadable,
                    SyntaxProposition::ResourceViewable {
                        resource: ResourceSubject::SavedMemory { .. },
                    }
                ) =>
            {
                let Some(holder) = entry_holding()
                    .or_else(reference_holding)
                    .or_else(recorded_holding)
                else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        "loadability: no recorded point holds the memory its saved range reads"
                            .to_string()
                    });
                    return None;
                };
                Some(holder)
            }
            historical => historical,
        };
        return Some(match historical {
            None => loadable,
            Some((selector, _, _)) => SyntaxProposition::At {
                selector,
                proposition: Box::new(loadable),
            },
        });
    }
    if let Proposition::Not(body) = proposition {
        return Some(SyntaxProposition::Not(Box::new(
            synthesize_surface_proposition_with_bound_variables(
                body,
                parameter_binding,
                state,
                bound_variables,
            )?,
        )));
    }
    let Proposition::ConditionIs(condition, value) = proposition else {
        return None;
    };
    let raise_float = |operand: crate::kernel::FloatOperandView<'_>| {
        let crate::kernel::FloatOperandView::Shared(root) = operand;
        let raised = raise_kernel_term(root, parameter_binding, state, bound_variables)?;
        // A comparison otherwise reads a written sum as Integer arithmetic.
        if operand.binary().is_some() || operand.negate().is_some() {
            synthesize_observation_operand(raised, operand.format().program_type())
        } else {
            Some(raised)
        }
    };
    let float_predicate = if let Some([left, right]) =
        condition.operand_view().float_identity_operands()
    {
        return Some(SyntaxProposition::Comparison {
            left: raise_float(left)?,
            operator: if *value {
                ComparisonOperator::Equal
            } else {
                ComparisonOperator::NotEqual
            },
            right: raise_float(right)?,
        });
    } else if let Some((_, operator, [left, right])) = condition.operand_view().float_comparison() {
        Some(surface_float_comparison(
            operator,
            raise_float(left)?,
            raise_float(right)?,
        ))
    } else if let Some((_, classification, operand)) =
        condition.operand_view().float_classification()
    {
        Some(SyntaxProposition::FloatClassification {
            expression: raise_float(operand)?,
            classification: syntax::CFloatClassification::from_kernel(classification),
        })
    } else {
        None
    };
    if let Some(predicate) = float_predicate {
        // Opposite order operators are not equivalent under IEEE NaN semantics.
        return Some(if *value {
            predicate
        } else {
            SyntaxProposition::Not(Box::new(predicate))
        });
    }
    if let Some(condition) = condition.operand_view().constant() {
        // The `bool` literal lowers to exactly this constant condition. A
        // closed comparison such as `0 == 1` does not: lowering retains it.
        let literal = SyntaxProposition::Value(crate::surface::bool_literal(condition));
        return Some(if *value {
            literal
        } else {
            SyntaxProposition::Not(Box::new(literal))
        });
    }
    let (format, relation, operands @ [left, right], _) = machine_comparison.or_declined(|| {
        format!(
            "condition {}: no raise route",
            crate::surface::proof::raise_lower_audit::term_head(
                "node",
                condition.operand_view().root().node()
            )
        )
    })?;
    let operator = ComparisonOperator::from(relation);
    if let Some([left, right]) =
        crate::kernel::machine_integer::comparison::int32_fold_equality_operands(
            format, relation, operands,
        )
    {
        let observe = |term: crate::kernel::MachineOperandView<'_>| -> Option<crate::kernel::SharedIntegerTerm> {
            term.observe(MachineIntegerType::Int32).map(Into::into)
        };
        return integer_observation_comparison(
            &observe(left)?,
            if *value {
                ComparisonOperator::Equal
            } else {
                ComparisonOperator::NotEqual
            },
            &observe(right)?,
            true,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if format == MachineIntegerType::UInt32 && relation != CompareRelation::Equal {
        let comparison = synthesize_unsigned_comparison(
            operator,
            operands,
            parameter_binding,
            state,
            bound_variables,
        )?;
        return Some(if *value {
            comparison
        } else {
            SyntaxProposition::Not(Box::new(comparison))
        });
    }
    // Keep the narrow interpretation even when rewriting removed the last
    // symbolic operand. Observing a literal as Integer would discard its type.
    if matches!(
        format,
        MachineIntegerType::Int8
            | MachineIntegerType::UInt8
            | MachineIntegerType::Int16
            | MachineIntegerType::UInt16
    ) {
        if let Some(comparison) =
            raise_narrow_literal_comparison(format, relation, operands, *value)
        {
            return Some(comparison);
        }
        // A comparison of symbolic narrow operands is the native comparison
        // the source writes, `p[0] == 3` with `uint8 *p`: each operand at its
        // own type, and a literal as the unsuffixed number lowering types
        // at its neighbor's format.
        let operand = |term: MachineOperandView<'_>| -> Option<SyntaxTerm> {
            if let Some(literal) = term.written_literal() {
                // A narrow word's value is a fixed-size number, read
                // without a `BigInt` conversion.
                let value = literal.constant_at(format)?.to_i128()?;
                return Some(SyntaxTerm::signed_literal(value));
            }
            let expression = raise_written_word(term, parameter_binding, state, bound_variables)?;
            Some(typed_word_operand(expression, format.program_type()))
        };
        let comparison = SyntaxProposition::Comparison {
            left: operand(left)?,
            operator,
            right: operand(right)?,
        };
        return Some(if *value {
            comparison
        } else if operator == ComparisonOperator::Equal {
            let SyntaxProposition::Comparison { left, right, .. } = comparison else {
                unreachable!()
            };
            SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::NotEqual,
                right,
            }
        } else {
            SyntaxProposition::Not(Box::new(comparison))
        });
    }
    let direct_format = if relation == CompareRelation::Equal {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64
        )
    } else {
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::Int64 | MachineIntegerType::UInt64
        )
    };
    if !direct_format {
        return None.or_declined(|| {
            format!("comparison: no direct spelling of a {format:?} {relation:?}")
        });
    }
    // An `int32` order reads its operands' words as `int32`. An operand
    // spelled in `uint32` (a `uint32` local or parameter whose word a sign
    // cast compared signed) would make the spelled comparison unsigned, a
    // different fact, so it is written converted, as `u as int32 < 0`.
    let signed_word = format == MachineIntegerType::Int32;
    let signed_order = signed_word && relation != CompareRelation::Equal;
    let unsigned_word_equality =
        format == MachineIntegerType::UInt32 && relation == CompareRelation::Equal;
    // A 64-bit equality the source wrote between a 64-bit word and a 32-bit
    // one holds the narrow operand widened. Writing that widening as a cast
    // gives two operands of one format, which lower to a different
    // comparison; the narrow operand is written as the source had it and
    // lowering widens it again. Against a constant the cast stays: lowering
    // decides or narrows a widened word compared with a literal, so only the
    // one-format comparison keeps it. A match also needs its explicit
    // widening so the comparison can use both operands at one format.
    fn widened(term: MachineOperandView<'_>) -> Option<(MachineOperandView<'_>, bool)> {
        let (spelling, _, _, operand) = term.cast()?;
        let unsigned = match spelling {
            MachineCastSpelling::Int64From32 | MachineCastSpelling::UInt64FromInt32 => false,
            MachineCastSpelling::Int64FromUInt32 | MachineCastSpelling::UInt64From32 => true,
            _ => return None,
        };
        (!operand.is_match()).then_some((operand, unsigned))
    }
    let wide_constant = |term: MachineOperandView<'_>| {
        term.int64_constant().is_some() || term.uint64_constant().is_some()
    };
    // The widened operand's position, and its narrow operand.
    let narrow_operand = (format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal)
        .then(|| match (widened(left), widened(right)) {
            (Some(narrow), None) if !wide_constant(right) => Some((0, narrow)),
            (None, Some(narrow)) if !wide_constant(left) => Some((1, narrow)),
            _ => None,
        })
        .flatten();
    let widen_to_unsigned = narrow_operand.is_some_and(|(index, _)| {
        matches!(
            operands[index].cast(),
            Some((
                MachineCastSpelling::UInt64FromInt32 | MachineCastSpelling::UInt64From32,
                ..
            ))
        )
    });
    // A 64-bit equality the source wrote between `unsigned long` reads is
    // spelled unsigned throughout; see [`wide_equality_is_unsigned`].
    let wide_equality = format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && narrow_operand.is_none();
    // A variable is classified by the spelling that names it, and that same
    // spelling is the operand an unsigned equality writes.
    let named = [left, right].map(|term| {
        wide_equality
            .then(|| named_wide_variable(format, term, parameter_binding, state, bound_variables))
            .flatten()
    });
    let unsigned_equality = wide_equality
        && !compares_unsigned_operation_as_signed([left, right])
        && wide_equality_is_unsigned([0, 1].map(|index| {
            named[index].as_ref().map_or_else(
                || wide_operand_sign([left, right][index], parameter_binding, state),
                |(_, sign)| *sign,
            )
        }));
    let observed = std::cell::Cell::new(false);
    let signed_conditional_equality = signed_word
        && relation == CompareRelation::Equal
        && [left, right]
            .into_iter()
            .any(|term| term.conditional_view().is_some());
    let operand = |index: usize| {
        let term = operands[index];
        if signed_word
            && relation == CompareRelation::Equal
            && let Some(sum) = raise_low_word_sum(
                term,
                MachineIntegerType::Int32,
                SynthesisInputs::new(parameter_binding, state, bound_variables),
            )
        {
            return Some(sum);
        }
        if let Some((widening, (narrow, unsigned))) = narrow_operand
            && widening == index
        {
            let narrow = raise_operand_word(
                Some(if unsigned {
                    MachineIntegerType::UInt32
                } else {
                    MachineIntegerType::Int32
                }),
                narrow,
                parameter_binding,
                state,
                bound_variables,
            )?;
            return if unsigned {
                synthesize_uint32_operand(narrow)
            } else {
                synthesize_int32_operand(narrow)
            };
        }
        // The neighboring word supplies the widening when the narrow
        // operand is written without its cast. A neutral read must keep
        // the unsigned type that selected the retained widening.
        if widen_to_unsigned
            && term.read().is_some()
            && term.read_kind() == crate::kernel::LoadKind::of_type(ProgramType::UInt64)
            && wide_operand_sign(term, parameter_binding, state) != WideOperandSign::Signed
        {
            return synthesize_unsigned_wide_operand(
                term,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        // A `uint32` equality's constant whose word reads negative as an
        // `int32` is written as its `uint32` value: the word it compares is
        // the same either way, but `-56` beside a `uint32` value would read
        // as a claim it cannot satisfy. A smaller constant reads alike beside
        // a `uint32` expression, which gives it that type; beside another
        // literal nothing does, so it keeps its suffix: `0u32 != 4000000000u32`,
        // not `0 != 4000000000u32`.
        let sibling = operands[1 - index];
        if unsigned_word_equality
            && let Some(bits) = term.word32_constant()
            && (bits >= 1 << 31 || sibling.word32_constant().is_some())
        {
            return Some(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint32_literal(bits),
            ));
        }
        // Wide comparisons retain signedness at each read and operation.
        // Reconstruct their shared operands rather than defaulting a Bits64
        // read to int64 before an unsigned operation consumes it.
        let expression = if matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) {
            let root = term.root().clone();
            match root.node() {
                // A 64-bit equality reads both words at its own format,
                // so a call there is the call as declared: lowering
                // `x == f(..)` reads `f`'s word at the equality's format
                // itself. A narrower call would be a widening cast here,
                // not a bare call, so no width changes. Casting the call
                // to the format would lower to a cast node instead.
                crate::kernel::KernelTermNode::Call { name, arguments }
                    if relation == CompareRelation::Equal =>
                {
                    raise_call(
                        name,
                        arguments,
                        SynthesisInputs::new(parameter_binding, state, bound_variables),
                    )?
                }
                // A pthread handle keeps its declared unsigned carrier in
                // an equality, which compares both words at the same width.
                crate::kernel::KernelTermNode::ThreadHandle(_)
                    if relation == CompareRelation::Equal =>
                {
                    raise_kernel_term(
                        &root.with_machine_observation_type(MachineIntegerType::UInt64),
                        parameter_binding,
                        state,
                        bound_variables,
                    )?
                }
                // Spell the address once. Its neighbor can determine
                // the word interpretation after both operands are ready.
                crate::kernel::KernelTermNode::IntegerAddress { .. }
                    if relation == CompareRelation::Equal =>
                {
                    raise_kernel_term(
                        &root.with_machine_observation_type(MachineIntegerType::UInt64),
                        parameter_binding,
                        state,
                        bound_variables,
                    )?
                }
                // A read there is likewise the read as written, `s.value`,
                // and not a typed word read at the equality's signedness
                // (`load<int64>(&s)`), which lowers to a different read.
                crate::kernel::KernelTermNode::MemoryLoad { .. }
                    if relation == CompareRelation::Equal
                        && let Some(read) = raise_operand_word(
                            None,
                            term,
                            parameter_binding,
                            state,
                            bound_variables,
                        ) =>
                {
                    read
                }
                // A conditional there reads no sign either: its arms are
                // spelled as written, not at the equality's `int64` filing,
                // which would cast an unsigned arm and lower to a cast node.
                crate::kernel::KernelTermNode::If { arguments }
                    if relation == CompareRelation::Equal =>
                {
                    raise_conditional(
                        &root,
                        arguments,
                        true,
                        SynthesisInputs::new(parameter_binding, state, bound_variables),
                    )?
                }
                // A literal compared with such a conditional is spelled as
                // written too, beside arms that no longer read at `int64`.
                crate::kernel::KernelTermNode::MachineLiteral(literal)
                    if relation == CompareRelation::Equal
                        && matches!(
                            sibling.root().node(),
                            crate::kernel::KernelTermNode::If { .. }
                        )
                        && let Some(written) = written_wide_literal(literal) =>
                {
                    written
                }
                _ => raise_kernel_term(&root, parameter_binding, state, bound_variables)?,
            }
        } else {
            let root = term.root().clone();
            raise_kernel_term(&root, parameter_binding, state, bound_variables)?
        };
        let mut expression = expression;
        if signed_word {
            spell_signed_low_word_operand(term, &mut expression);
        }
        // The arms can give the conditional an unsigned type. Spell the
        // signed interpretation at the conditional itself and keep both
        // operands in the machine comparison.
        if signed_conditional_equality && term.conditional_view().is_some() {
            return synthesize_observation_operand(expression, ProgramType::Int32);
        }
        if unsigned_word_equality && needs_uint32_context(term, &expression) {
            synthesize_uint32_operand(expression)
        } else if !signed_conditional_equality
            && observes_computation_at(term, format)
            // A machine comparison over C arithmetic, or over a conversion,
            // at its own format lowers as an Integer comparison of
            // observations, so it raises as one: both sides become
            // `to_integer(..)` below. The kernel term decides, not its
            // spelling: arithmetic the store now holds under a variable's
            // name raises as that name, and `i <= n` would lower to an
            // Integer comparison of the names. `>` and `>=` keep their
            // spelling, whose Integer form lowers with its operands swapped.
            && !matches!(
                relation,
                CompareRelation::GreaterThan | CompareRelation::GreaterEqual
            )
            && !bitvector_spells_uint32(term, parameter_binding, state, bound_variables)
        {
            observed.set(true);
            Some(SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![expression].into(),
            })
        } else if (signed_word && is_signed_variable_arithmetic32(term, &expression))
            || (signed_order
                && (bitvector_spells_uint32(term, parameter_binding, state, bound_variables)
                    || matches!(
                        expression,
                        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
                    )))
        {
            synthesize_int32_operand(expression)
        } else {
            Some(expression)
        }
    };
    // Both operands are synthesized before either refusal is read, as
    // they were before the conversion: synthesis charges work.
    let (surface_left, surface_right) = if unsigned_equality {
        let [named_left, named_right] = named;
        let unsigned = |term, named: Option<(SyntaxTerm, WideOperandSign)>| match named {
            Some((spelled, _)) => Some(spelled),
            None => {
                synthesize_unsigned_wide_operand(term, parameter_binding, state, bound_variables)
            }
        };
        (unsigned(left, named_left), unsigned(right, named_right))
    } else {
        (operand(0), operand(1))
    };
    let (mut surface_left, mut surface_right) = (
        surface_left.or_declined(|| {
            format!("comparison {format:?} {relation:?}: left operand is unspelled")
        })?,
        surface_right.or_declined(|| {
            format!("comparison {format:?} {relation:?}: right operand is unspelled")
        })?,
    );
    if observed.get() {
        // A literal in an Integer comparison denotes its value at the
        // comparison's signedness. Keeping the machine suffix instead
        // would change how the comparison lowers.
        for (term, expression) in [(left, &mut surface_left), (right, &mut surface_right)] {
            if let Some(value) = term
                .written_literal()
                .and_then(|literal| literal.constant_at(format))
            {
                *expression = integer_literal_term(&value.to_integer());
            } else if !is_integer_observation(expression) {
                let observed = if format == MachineIntegerType::Int64 {
                    synthesize_signed_wide_operand(
                        term.root(),
                        expression.clone(),
                        parameter_binding,
                        state,
                    )?
                } else {
                    expression.clone()
                };
                *expression = SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![observed].into(),
                };
            }
        }
    }
    if wide_equality && !unsigned_equality {
        // A signed load beside address(p) would be converted to uint64.
        // Interpret the address at the read's type instead. Work from the
        // operands already raised here, including an old or recorded read.
        use crate::kernel::KernelTermNode::{IntegerAddress, MemoryLoad};
        let pair = match (left.root().node(), right.root().node()) {
            (MemoryLoad { .. }, IntegerAddress { .. }) => Some((&surface_left, &mut surface_right)),
            (IntegerAddress { .. }, MemoryLoad { .. }) => Some((&surface_right, &mut surface_left)),
            _ => None,
        };
        if let Some((read, address)) = pair {
            let ty = match read_inside_selector(read) {
                SyntaxTerm::Index(base, _) => {
                    address_equality_operand_type(base, parameter_binding, state)
                        .and_then(|ty| ty.pointee_type())
                }
                other => spelled_load_type(other),
            };
            if ty == Some(ProgramType::Int64) {
                *address = synthesize_observation_operand(address.clone(), ProgramType::Int64)?;
            }
        }
        // A signed conditional or negative literal keeps its interpretation when its neighbor's
        // declared type is unsigned. An explicit cast ties the spelling to
        // the comparison's signed operands.
        for (term, neighbor) in [(left, &mut surface_right), (right, &mut surface_left)] {
            if (term.conditional_view().is_some() || term.int64_constant().is_some_and(|n| n < 0))
                && wide_operand_sign(term, parameter_binding, state) == WideOperandSign::Signed
                && spelled_declared_type(neighbor, parameter_binding, state)
                    == Some(ProgramType::UInt64)
            {
                *neighbor = synthesize_observation_operand(neighbor.clone(), ProgramType::Int64)?;
            }
        }
    }
    if format == MachineIntegerType::Int64 && relation != CompareRelation::Equal && !observed.get()
    {
        // A 64-bit word can be named by an unsigned binding, or computed by
        // an unsigned operation, even when the retained order interprets it
        // as signed.
        for (term, expression) in [(left, &mut surface_left), (right, &mut surface_right)] {
            *expression = synthesize_signed_wide_operand(
                term.root(),
                expression.clone(),
                parameter_binding,
                state,
            )?;
        }
    }
    // A comparison with an arithmetic operand reads as exact Integer
    // arithmetic of its observations (`docs/reference/language/index.md`). A 64-bit
    // comparison raised without observation keeps its C meaning written with
    // each arithmetic operand converted to its own type: the conversion is
    // the identity, so it lowers to the same word, and its text reparses as
    // a machine comparison.
    if !observed.get()
        && narrow_operand.is_none()
        && matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        )
    {
        let own = if unsigned_equality || format == MachineIntegerType::UInt64 {
            ProgramType::UInt64
        } else {
            ProgramType::Int64
        };
        for expression in [&mut surface_left, &mut surface_right] {
            if crate::surface::parser::has_arithmetic_spine(expression) {
                *expression = synthesize_observation_operand(expression.clone(), own)?;
            }
        }
    }
    if format == MachineIntegerType::Int32 && !observed.get() {
        let unspined = |expression: &SyntaxTerm| {
            !crate::surface::parser::has_arithmetic_spine(expression)
                && unsuffixed_int32_literal(expression).is_none()
                && !matches!(expression, SyntaxTerm::IntegerLiteral(_))
        };
        if unspined(&surface_left)
            && let Some(literal) = unsuffixed_int32_literal(&surface_right)
        {
            surface_right = literal;
        } else if unspined(&surface_right)
            && let Some(literal) = unsuffixed_int32_literal(&surface_left)
        {
            surface_left = literal;
        }
    }
    let comparison = SyntaxProposition::Comparison {
        left: surface_left,
        operator,
        right: surface_right,
    };
    if *value {
        Some(comparison)
    } else if operator == ComparisonOperator::Equal {
        let SyntaxProposition::Comparison { left, right, .. } = comparison else {
            unreachable!()
        };
        Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::NotEqual,
            right,
        })
    } else {
        Some(SyntaxProposition::Not(Box::new(comparison)))
    }
}

/// Narrow the 64-bit sum or difference as a whole, as `(i + 2u64) as uint32`.
/// The 32-bit operation is retained at `int32` whatever `reading` its value has.
/// Writing its low-word input as `uint32` inside the operation lowers to another.
/// Kept out of the recursive raiser's stack frame.
#[inline(never)]
fn raise_low_word_sum(
    term: MachineOperandView<'_>,
    reading: MachineIntegerType,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    // Rewriting a list of field lengths can expose several constants
    // before the last low word. Keep the exact association and side of
    // each addend so reading back the cast recreates that same sum.
    let mut low_word = term;
    let mut addends = Vec::new();
    while let Some((
        MachineIntegerType::Int32,
        operator @ (MachineBinaryOp::Add | MachineBinaryOp::Subtract),
        [left, right],
    )) = low_word.binary()
    {
        let (constant, rest, constant_on_left) =
            match (left.word32_constant(), right.word32_constant()) {
                (Some(constant), None) if operator == MachineBinaryOp::Add => {
                    (constant, right, true)
                }
                (None, Some(constant)) => (constant, left, false),
                _ => return None,
            };
        crate::instrumentation::record_deterministic_work(1);
        let frame = SurfaceSynthesisFrame::enter("low-word sum")?;
        addends.push((operator, constant, constant_on_left, frame));
        low_word = rest;
    }
    if addends.is_empty() || reading != MachineIntegerType::Int32 && addends.len() > 1 {
        return None;
    }
    let (MachineCastSpelling::UInt32From64, MachineIntegerType::UInt64, _, word) =
        low_word.cast()?
    else {
        return None;
    };
    // One narrowing of the whole chain would combine its constant
    // offsets. Narrow the innermost sum and keep the remaining additions
    // at their actual width.
    let mut sum = raise_written_word(word, parameter_binding, state, bound_variables)?;
    for (index, (operator, constant, constant_on_left, _frame)) in
        addends.into_iter().rev().enumerate()
    {
        let constant = program_operand(ProgramExpression::value(if index == 0 {
            ProgramValue::uint64_literal(u64::from(constant))
        } else {
            int32(constant)
        }));
        let (left, right) = if constant_on_left {
            (constant, sum)
        } else {
            (sum, constant)
        };
        sum = if operator == MachineBinaryOp::Add {
            SyntaxTerm::Add(Box::new(left), Box::new(right))
        } else {
            SyntaxTerm::Subtract(Box::new(left), Box::new(right))
        };
        if index == 0 {
            sum = synthesize_observation_operand(sum, reading.program_type())?;
        }
    }
    Some(sum)
}

/// A narrowed sum read as an Integer. Kept out of the recursive raiser's stack
/// frame.
#[inline(never)]
fn raise_low_word_observation(
    operand: &KernelTerm,
    format: MachineIntegerType,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    if format.bits() != 32 {
        return None;
    }
    let sum = raise_low_word_sum(MachineOperandView::Shared(operand), format, inputs)?;
    Some(SyntaxTerm::Call {
        name: "to_integer".into(),
        arguments: vec![sum].into(),
    })
}

/// A narrowed sum converted back to 64 bits. Kept out of the recursive raiser's
/// stack frame.
#[inline(never)]
fn raise_widened_low_word(
    operand: &KernelTerm,
    source: MachineIntegerType,
    destination: MachineIntegerType,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    if source.bits() != 32 || destination.bits() != 64 {
        return None;
    }
    let sum = raise_low_word_sum(MachineOperandView::Shared(operand), source, inputs)?;
    Some(SyntaxTerm::CUnary {
        operand: Box::new(sum),
        op: CUnaryOp::Cast(CastShape::new(
            destination.program_type(),
            crate::kernel::IntegerCastMode::CConversion,
        )),
    })
}

fn observes_computation_at(term: MachineOperandView<'_>, format: MachineIntegerType) -> bool {
    matches!(
        term.binary(),
        Some((
            operand_format,
            MachineBinaryOp::Add
                | MachineBinaryOp::Subtract
                | MachineBinaryOp::Multiply
                | MachineBinaryOp::Divide,
            _,
        )) if operand_format == format
    ) || matches!(term.cast(), Some((_, _, to, _)) if to == format)
}

/// A cited machine equality over a computation can be written as an
/// equality of Integer observations. Use the same typed operands and
/// observation format for the rewrite as for that spelling. In particular,
/// rewriting inside Integer arithmetic can differ from replacing a word.
pub(super) fn observed_rewrite_equality(equality: &Proposition) -> Option<Proposition> {
    let Proposition::ConditionIs(condition, true) = equality else {
        return None;
    };
    let (format, CompareRelation::Equal, operands) = condition.producer_view().comparison()? else {
        return None;
    };
    let observed = comparison_observation_format(format, CompareRelation::Equal, operands)
        .map(|(ty, _)| ty)
        .or_else(|| {
            (matches!(format.bits(), 32 | 64)
                && operands
                    .into_iter()
                    .any(|term| observes_computation_at(term, format)))
            .then_some(format)
        })?;
    let [left, right] = operands;
    Some(Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.written(
            left.observe(observed)?.into(),
            right.observe(observed)?.into(),
        ),
        true,
    ))
}

/// When an equality is printed as a directed rewrite, a bare sum can
/// become Integer arithmetic and a complement can take the signed type
/// of the other operand's literal.
fn needs_uint32_context(term: MachineOperandView<'_>, expression: &SyntaxTerm) -> bool {
    match expression {
        SyntaxTerm::BitwiseNot(_) => true,
        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..) => matches!(
            term.binary(),
            Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply,
                _,
            ))
        ),
        _ => false,
    }
}

fn is_signed_variable_arithmetic32(term: MachineOperandView<'_>, expression: &SyntaxTerm) -> bool {
    matches!(
        term.binary(),
        Some((
            MachineIntegerType::Int32,
            MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply,
            [left, right],
        )) if left.variable().is_some() && right.variable().is_some()
    ) && matches!(
        expression,
        SyntaxTerm::Add(..) | SyntaxTerm::Subtract(..) | SyntaxTerm::Multiply(..)
    )
}

/// Surface Integer observations can lower to a raw machine comparison. The
/// conditional arms or the packed address operands supply its unsigned width.
fn comparison_observation_format(
    format: MachineIntegerType,
    relation: CompareRelation,
    operands: [MachineOperandView<'_>; 2],
) -> Option<(MachineIntegerType, ComparisonOperator)> {
    if !matches!(format.bits(), 32 | 64) {
        return None;
    }
    let operator = match relation {
        CompareRelation::LessThan => ComparisonOperator::LessThan,
        CompareRelation::LessEqual => ComparisonOperator::LessEqual,
        CompareRelation::Equal => ComparisonOperator::Equal,
        _ => return None,
    };
    if format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && compares_unsigned_bits_to_address(operands)
    {
        return Some((MachineIntegerType::UInt64, operator));
    }
    let conditional = |term: MachineOperandView<'_>, observed| {
        term.conditional_view().is_some_and(|(_, arms)| {
            arms.into_iter()
                .any(|arm| arm.integer_conversion_destination() == Some(observed))
        })
    };
    let observed = if format == MachineIntegerType::Int64
        && relation == CompareRelation::Equal
        && operands
            .into_iter()
            .any(|term| conditional(term, MachineIntegerType::UInt64))
    {
        MachineIntegerType::UInt64
    } else {
        format
    };
    (operands.into_iter().any(|term| conditional(term, observed))
        && operands.into_iter().all(|term| {
            conditional(term, observed)
                || term.integer_conversion_destination() == Some(observed)
                || term.variable().is_some()
                || term
                    .direct_literal()
                    .is_some_and(|word| word.constant_at(observed).is_some())
        }))
    .then_some((observed, operator))
}

/// The low-word node carries no destination signedness. Retarget its cast
/// in a signed comparison or its immediate conditional arms.
fn spell_signed_low_word_operand(term: MachineOperandView<'_>, expression: &mut SyntaxTerm) {
    let low_word = |term: MachineOperandView<'_>, expression: &mut SyntaxTerm| {
        if matches!(term.cast(), Some((MachineCastSpelling::UInt32From64, ..)))
            && let SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(CastShape { target_type, .. }),
                ..
            } = expression
            && *target_type == ProgramType::UInt32
        {
            *target_type = ProgramType::Int32;
        }
    };
    if let (
        Some((_, [then_term, else_term])),
        SyntaxTerm::If {
            then_branch,
            else_branch,
            ..
        },
    ) = (term.conditional_view(), &mut *expression)
    {
        low_word(then_term, then_branch);
        low_word(else_term, else_branch);
    } else {
        low_word(term, expression);
    }
}

/// Preserve the Integer context without introducing a lexical binding.
pub(super) fn integer_typed_expression(value: SyntaxTerm) -> SyntaxTerm {
    SyntaxTerm::IntegerContext(Box::new(value))
}

/// Spell compound word comparisons as Integer observations in an arm label.
/// Written arithmetic can otherwise be elaborated as mathematical arithmetic
/// before the comparison sees its native operand type.
pub(super) fn spell_conjunct_observations(goal: &Proposition, surface: &mut SyntaxProposition) {
    match (goal, surface) {
        (Proposition::And(a, b), SyntaxProposition::And(left, right))
        | (Proposition::Or(a, b), SyntaxProposition::Or(left, right))
        | (Proposition::Implies(a, b), SyntaxProposition::Implies(left, right)) => {
            spell_conjunct_observations(a, left);
            spell_conjunct_observations(b, right);
        }
        (Proposition::Not(body), SyntaxProposition::Not(surface_body))
        | (
            Proposition::ForAll { body, .. },
            SyntaxProposition::ForAll {
                body: surface_body, ..
            },
        )
        | (
            Proposition::Exists { body, .. },
            SyntaxProposition::Exists {
                body: surface_body, ..
            },
        ) => {
            spell_conjunct_observations(body, surface_body);
        }
        (goal @ Proposition::ConditionIs(..), SyntaxProposition::Not(surface_body)) => {
            spell_conjunct_observations(goal, surface_body);
        }
        (goal, SyntaxProposition::Comparison { left, right, .. }) => {
            if let Proposition::ConditionIs(condition, _) = goal
                && let Some((format, _, operands)) = condition.operand_view().comparison()
                && matches!(
                    format,
                    MachineIntegerType::Int32 | MachineIntegerType::Int64
                )
                && operands.iter().any(|operand| {
                    matches!(
                        operand.binary(),
                        Some((
                            _,
                            MachineBinaryOp::Add
                                | MachineBinaryOp::Subtract
                                | MachineBinaryOp::Multiply,
                            _
                        ))
                    )
                })
            {
                // A side the comparison raiser already spelled as an
                // Integer observation keeps it: observing it again lowers
                // to the same fact but reads as a second conversion.
                for expression in [left, right] {
                    if !is_integer_observation(expression) {
                        *expression = SyntaxTerm::Call {
                            name: "to_integer".into(),
                            arguments: vec![expression.clone()].into(),
                        };
                    }
                }
            }
        }
        _ => {}
    }
}

fn integer_literal_term(value: &num_bigint::BigInt) -> SyntaxTerm {
    if value.sign() == num_bigint::Sign::Minus {
        SyntaxTerm::Negate(Box::new(SyntaxTerm::IntegerLiteral((-value).to_string())))
    } else {
        SyntaxTerm::IntegerLiteral(value.to_string())
    }
}

/// An operand already spelled as the Integer observation `to_integer(e)`.
fn is_integer_observation(expression: &SyntaxTerm) -> bool {
    matches!(expression, SyntaxTerm::Call { name, arguments } if name == "to_integer" && arguments.len() == 1)
}

/// A packed unsigned word compared with the numeric address of a pointer.
fn compares_unsigned_bits_to_address(operands: [MachineOperandView<'_>; 2]) -> bool {
    operands.iter().any(|word| word.integer_address().is_some())
        && operands.iter().any(|word| {
            matches!(
                word.binary(),
                Some((
                    MachineIntegerType::UInt64,
                    MachineBinaryOp::BitwiseAnd
                        | MachineBinaryOp::BitwiseOr
                        | MachineBinaryOp::BitwiseXor,
                    _
                ))
            )
        })
}

fn raise_integer_comparison(
    operator: crate::kernel::IntegerComparisonOperator,
    operands: &[crate::kernel::SharedIntegerTerm; 2],
    value: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    integer_observation_comparison(
        &operands[0],
        operator.into(),
        &operands[1],
        value,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// An Integer comparison of two Integer terms, printed by
/// `print_comparison`: an Integer marking appears only when neither raised
/// operand spells an Integer, such as `3 == n` after a rewrite removed the
/// last observation.
#[allow(clippy::too_many_arguments)]
fn integer_observation_comparison(
    left: &crate::kernel::SharedIntegerTerm,
    operator: ComparisonOperator,
    right: &crate::kernel::SharedIntegerTerm,
    value: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    let integer_calls = integer_call_names([left, right]);
    let left_term = synthesize_surface_integer(left, parameter_binding, state, bound_variables)?;
    let right_term = synthesize_surface_integer(right, parameter_binding, state, bound_variables)?;
    // An Integer variable spelled by its name types the comparison as
    // Integer by itself, so it needs no `(_ : Integer)` context.
    let names_integer_variable = |term: &crate::kernel::SharedIntegerTerm, spelled: &SyntaxTerm| {
        let term = crate::kernel::KernelTermImport::default().integer(term);
        matches!(term.node(), crate::kernel::KernelTermNode::Variable(_))
            && term.ty() == &crate::kernel::KernelType::Integer
            && matches!(spelled, SyntaxTerm::Binding(_))
    };
    let comparison =
        if names_integer_variable(left, &left_term) || names_integer_variable(right, &right_term) {
            SyntaxProposition::Comparison {
                left: left_term,
                operator,
                right: right_term,
            }
        } else {
            crate::surface::print_comparison(
                crate::surface::ComparisonKind::Integer,
                left_term,
                operator,
                right_term,
                &|name| integer_calls.contains(name),
            )
        };
    Some(if value {
        comparison
    } else {
        SyntaxProposition::Not(Box::new(comparison))
    })
}

/// The names of the Integer-valued calls on the arithmetic spine of these
/// Integer terms: the calls their raised Syntax can show where
/// `spells_integer` looks. A call is Integer by its declaration, which the
/// kernel call node's type records. One visit per spine node.
fn integer_call_names<'t>(
    terms: impl IntoIterator<Item = &'t crate::kernel::SharedIntegerTerm>,
) -> BTreeSet<String> {
    use crate::kernel::KernelTermNode as N;
    let mut import = crate::kernel::KernelTermImport::default();
    let mut pending = terms
        .into_iter()
        .map(|term| import.integer(term))
        .collect::<Vec<_>>();
    let mut names = BTreeSet::new();
    while let Some(root) = pending.pop() {
        match root.node() {
            N::Call { name, .. } if matches!(root.ty(), crate::kernel::KernelType::Integer) => {
                names.insert(name.to_string());
            }
            N::IntegerOperation { arguments, .. } => pending.extend(arguments.iter().cloned()),
            _ => {}
        }
    }
    names
}

fn synthesize_surface_integer(
    term: &crate::kernel::SharedIntegerTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("integer", &term),
        || synthesize_surface_integer_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_integer_unaudited(
    term: &crate::kernel::SharedIntegerTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // Keep the carrier's bridge identity: a native clone and re-intern here
    // discards the caller's shared handoff before reaching the common renderer.
    let term = crate::kernel::KernelTermImport::default().integer(term);
    raise_kernel_term(&term, parameter_binding, state, bound_variables)
}

/// Bare machine syntax and explicit Integer observations can lower to
/// different comparisons of the same read. Choose the source form for the
/// stored guard before embedding it in the machine conditional.
fn raise_machine_comparison_guard(
    guard: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxProposition> {
    let view = crate::kernel::BooleanOperandView::Shared(guard);
    if let Some((operator, operands)) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)
    {
        return raise_integer_comparison(
            operator,
            &operands,
            true,
            inputs.parameter_binding,
            inputs.state,
            inputs.bound_variables,
        );
    }
    None
}

// The comparison renderer spells a proposition used as a Bool via
// `if guard { true } else { false }`. An Integer or algebraic `if` expects a
// proposition directly, so recover the comparison instead of wrapping it.
fn raise_value_if_guard(
    guard: &crate::kernel::KernelTerm,
    expression: SyntaxTerm,
) -> SyntaxProposition {
    use crate::kernel::KernelTermNode as Node;
    match (guard.node(), expression) {
        (Node::BoolLiteral(_), literal) => SyntaxProposition::Value(literal),
        (
            Node::BoolCompare { .. } | Node::IntegerCompare { .. },
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            },
        ) if bool_literal_value(&then_branch) == Some(true)
            && bool_literal_value(&else_branch) == Some(false) =>
        {
            *condition
        }
        (_, expression) => bool_truth(expression),
    }
}

// Keep this construction outside the recursive general dispatch frame.
// Complete pointer call arguments use their exact proof-local source name,
// just as native arguments do. General pointer-expression synthesis can pick
// an address spelling with different producer metadata; it is not this
// argument boundary's policy.
fn raise_call_argument(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    // A literal argument is the unsuffixed number the parameter's type
    // reads, as source writes it.
    let argument = raise_call_argument_value(term, inputs)?;
    let argument = unsuffixed_int32_literal(&argument).unwrap_or(argument);
    Some(match term.ty() {
        crate::kernel::KernelType::Program(ty) => typed_word_operand(argument, *ty),
        // A raised call bypasses the parser's parameter contexts. Keep
        // the exact domain of a calculation such as first<Integer>(1 + 2, 0).
        crate::kernel::KernelType::Integer
            if !integer_inference::is_bare_numeral(&argument)
                && integer_inference::contextual(&argument) =>
        {
            integer_typed_expression(argument)
        }
        _ => argument,
    })
}

/// Raised arguments and narrow comparison operands bypass the parser's
/// type contexts. Restore the reading of the selected slot after rewriting.
fn typed_word_operand(argument: SyntaxTerm, ty: ProgramType) -> SyntaxTerm {
    // A 32-bit comparison can store the replacement as a signed word.
    // Its negative spelling cannot supply a uint32 argument.
    if ty == ProgramType::UInt32
        && let Some(bits) = argument
            .machine_word(MachineIntegerType::Int32)
            .and_then(|word| word.written_word32())
        && bits > i32::MAX as u32
    {
        return SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint32_literal(
            bits,
        ));
    }
    // A shift is printed with the same operator as a promoted C shift.
    // Its count may have a wider type than the selected left operand.
    if let Some(format) = MachineIntegerType::from_program_type(ty)
        && format.bits() < 32
        && (crate::surface::parser::has_narrow_arithmetic_spine(&argument)
            || (!format.is_signed()
                && matches!(
                    argument,
                    SyntaxTerm::RustShiftLeft(..) | SyntaxTerm::RustShiftRight(..)
                )))
    {
        typed_narrow_operation(argument, format)
    } else {
        argument
    }
}

fn raise_call_argument_value(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    match term.node() {
        Node::ObservedPointer(value) => raise_call_argument(value.source(), inputs),
        // A pointer a proof name holds is spelled by that name; any other
        // pointer argument is spelled as the pointer itself.
        Node::Pointer(value)
        | Node::PointerRead { value, .. }
        | Node::PointerArithmetic { value, .. }
        | Node::PointerCall { value, .. }
            if let Some(name) = pointer_names::shared_name(value) =>
        {
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                source_parameter_name(name.into()),
            )))
        }
        // A null pointer argument is the literal `0` the parameter's type
        // reads, as source writes it; an `int32` zero would not fit it.
        Node::Pointer(_) | Node::PointerRead { .. } | Node::PointerArithmetic { .. }
            if matches!(
                term.old_pointer_value(),
                Some(ProgramValue::Pointer(pointer)) if pointer.address() == &Address::null()
            ) =>
        {
            Some(SyntaxTerm::IntegerLiteral("0".into()))
        }
        _ => inputs.term(term),
    }
}

/// Retain the read when a typed expression uses a value loaded as `Pointer`.
/// A historical operand is bound first so the cast reads a current name.
fn synthesize_raw_pointer_view(
    expression: SyntaxTerm,
    pointer_type: ProgramType,
) -> Option<SyntaxTerm> {
    if crate::surface::parser::cast_operand_reads_another_point(&expression) {
        let name = "saved_pointer";
        let cast = synthesize_observation_operand(SyntaxTerm::Binding(name.into()), pointer_type)?;
        Some(SyntaxTerm::Let {
            name: name.into(),
            click_type: Some(ClickType::Program(InterfaceType::Opaque.ptr())),
            value: Box::new(expression),
            body: Box::new(cast),
        })
    } else {
        synthesize_observation_operand(expression, pointer_type)
    }
}

/// A typed pure function parameter remembers the array's element type.
/// If the pointer is spelled as a raw load, give the array that type while
/// leaving the load itself at its original decoding and point.
fn raise_array_argument_pointer(
    expression: SyntaxTerm,
    element_type: ProgramType,
) -> Option<SyntaxTerm> {
    if is_raw_pointer_load_spelling(&expression) {
        return synthesize_raw_pointer_view(expression, element_type.ptr());
    }
    Some(expression)
}

fn is_raw_pointer_load_spelling(mut value: &SyntaxTerm) -> bool {
    while let SyntaxTerm::At { expression, .. }
    | SyntaxTerm::Old(expression)
    | SyntaxTerm::Exact(expression) = value
    {
        value = expression;
    }
    matches!(
        value,
        SyntaxTerm::MemoryLoad {
            value_type: ProgramType::Pointer(interned!(ProgramType::Opaque)),
            ..
        } | SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad {
            value_type: ProgramType::Pointer(interned!(ProgramType::Opaque)),
            ..
        })
    ) || matches!(value, SyntaxTerm::CUnary { op: CUnaryOp::TypedLoad(shape), .. }
        if shape.value_type == ProgramType::Opaque.ptr())
}

fn raise_call(
    name: &str,
    arguments: &[crate::kernel::KernelTerm],
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let raise = |selected: &ExecutionState| {
        raise_call_at_state(
            name,
            arguments,
            SynthesisInputs {
                state: selected,
                ..inputs
            },
        )
    };
    // A call reads its slices at the state the call itself is written at,
    // so that state is spelled around the call, not around an argument.
    let slices = || arguments.iter().filter_map(slice_argument_point);
    let read_at = |selected: &ExecutionState| {
        slices().all(|(point, pointer)| array_reference_names_version(point, pointer, selected))
    };
    let Some((point, _)) = slices().next() else {
        return raise(inputs.state);
    };
    if read_at(inputs.state) {
        raise(inputs.state)
    } else if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && read_at(&entry)
    {
        Some(SyntaxTerm::Old(Box::new(raise(&entry)?)))
    } else {
        synthesize_at_read_origin(point, inputs.state, raise)
    }
}

/// The recorded point and the wide pointer of a slice argument that a
/// memory-reading function was applied to.
fn slice_argument_point(
    argument: &crate::kernel::KernelTerm,
) -> Option<(&crate::kernel::ProgramPoint, &crate::kernel::KernelTerm)> {
    let crate::kernel::KernelTermNode::ArrayReference {
        point: Some(point),
        pointer,
    } = argument.node()
    else {
        return None;
    };
    argument
        .ty()
        .array_reference_element()?
        .ptr()
        .is_slice_pointer()
        .then_some((point, pointer))
}

/// Whether `selected` reads the block `pointer` addresses at the version
/// `point` records.
fn array_reference_names_version(
    point: &crate::kernel::ProgramPoint,
    pointer: &crate::kernel::KernelTerm,
    selected: &ExecutionState,
) -> bool {
    pointer.pointer_payload().is_some_and(|value| {
        crate::kernel::array_ref_read_point(&selected.program_point(), value.node().address.atom())
            == *point
    })
}

fn raise_call_at_state(
    name: &str,
    arguments: &[crate::kernel::KernelTerm],
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let values = arguments
        .iter()
        .map(|argument| raise_call_argument(argument, inputs))
        .collect::<Option<Vec<_>>>()?;
    raised_call(name, values)
}

// Construct the result after raising all the children. Temporary SyntaxTerms
// for a word operator must not occupy each recursive call's stack frame.
fn raised_call(name: &str, values: Vec<SyntaxTerm>) -> Option<SyntaxTerm> {
    use crate::kernel::machine_integer::uintn::Operator as U;
    if let Some((op, parameter)) = U::from_name(name) {
        let mut values = values.into_iter();
        let expression = match op {
            U::Observe => {
                return Some(SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![values.next()?].into(),
                });
            }
            U::Literal => values.next()?,
            U::Bits | U::Modulus | U::Max | U::Exact | U::Wrap => {
                let name = integer_conversions::unsigned_primitive_name(op)
                    .expect("each format query and conversion has a library name");
                return Some(SyntaxTerm::Call {
                    name: name.to_string(),
                    arguments: CallArguments::typed(
                        // This call is already inside the symbolic proof.
                        // A free declaration parameter would select a native
                        // comparison when both operands are conversions.
                        Box::new([crate::surface::machine_context::rigid_type(
                            InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(
                                parameter,
                            )),
                        )]),
                        values.collect(),
                    ),
                });
            }
            U::Add => SyntaxTerm::Add(Box::new(values.next()?), Box::new(values.next()?)),
            U::Subtract => SyntaxTerm::Subtract(Box::new(values.next()?), Box::new(values.next()?)),
            U::Multiply => SyntaxTerm::Multiply(Box::new(values.next()?), Box::new(values.next()?)),
            U::And => SyntaxTerm::BitwiseAnd(Box::new(values.next()?), Box::new(values.next()?)),
            U::Or => SyntaxTerm::BitwiseOr(Box::new(values.next()?), Box::new(values.next()?)),
            U::Xor => SyntaxTerm::BitwiseXor(Box::new(values.next()?), Box::new(values.next()?)),
            U::ShiftLeft => {
                SyntaxTerm::ShiftLeft(Box::new(values.next()?), Box::new(values.next()?))
            }
            U::ShiftRight => {
                SyntaxTerm::ShiftRight(Box::new(values.next()?), Box::new(values.next()?))
            }
            U::Divide => SyntaxTerm::Divide(Box::new(values.next()?), Box::new(values.next()?)),
            U::Remainder => {
                SyntaxTerm::Remainder(Box::new(values.next()?), Box::new(values.next()?))
            }
            U::Complement => SyntaxTerm::BitwiseNot(Box::new(values.next()?)),
        };
        return Some(SyntaxTerm::MachineContext(
            InterfaceType::Parameter(crate::kernel::TypeParameterName::intern(parameter)),
            Box::new(expression),
        ));
    }
    let (name, arguments) = generics::raise_call(name, values)?;
    Some(SyntaxTerm::Call { name, arguments })
}

/// A parameter is named as source writes it, by its plain name; its local
/// declaration identity is what lowering resolves that name to.
fn source_parameter_name(name: crate::kernel::BindingName) -> crate::kernel::BindingName {
    if name
        .local_id()
        .is_some_and(crate::kernel::LocalBindingId::is_parameter)
    {
        crate::surface::surface_parameter_binding(&name)
    } else {
        name
    }
}

fn surface_float_comparison(
    operator: crate::kernel::ComparisonOperator,
    left: SyntaxTerm,
    right: SyntaxTerm,
) -> SyntaxProposition {
    use crate::kernel::ComparisonOperator as C;
    if matches!(operator, C::Equal | C::NotEqual) {
        let equal = SyntaxProposition::PredicateCall {
            name: "ieee_eq".into(),
            arguments: vec![left, right].into(),
        };
        return if operator == C::Equal {
            equal
        } else {
            // A negated proposition flips the truth of the equality. The
            // Boolean conditional instead lowers to the inequality term.
            bool_truth(SyntaxTerm::If {
                condition: Box::new(equal),
                then_branch: Box::new(crate::surface::bool_literal(false)),
                else_branch: Box::new(crate::surface::bool_literal(true)),
            })
        };
    }
    SyntaxProposition::Comparison {
        left,
        operator: surface_float_comparison_operator(operator),
        right,
    }
}

fn surface_float_comparison_operator(
    operator: crate::kernel::ComparisonOperator,
) -> ComparisonOperator {
    use crate::kernel::ComparisonOperator as C;
    match operator {
        C::Equal => ComparisonOperator::Equal,
        C::NotEqual => ComparisonOperator::NotEqual,
        C::LessThan => ComparisonOperator::LessThan,
        C::LessEqual => ComparisonOperator::LessEqual,
        C::GreaterThan => ComparisonOperator::GreaterThan,
        C::GreaterEqual => ComparisonOperator::GreaterEqual,
    }
}

// Keep float-only temporaries out of the recursive shared renderer's frame.
fn raise_float_expression(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let recurse = |term| inputs.term(term);
    Some(match term.node() {
        Node::FloatConvert {
            destination,
            operand,
            ..
        } => synthesize_observation_operand(recurse(operand)?, *destination)?,
        Node::FloatNegate { operand } => SyntaxTerm::Negate(Box::new(recurse(operand)?)),
        Node::FloatBinary {
            operator,
            arguments,
        } => {
            let left = Box::new(recurse(&arguments[0])?);
            let right = Box::new(recurse(&arguments[1])?);
            match operator {
                crate::kernel::FloatBinaryOperator::Add => SyntaxTerm::Add(left, right),
                crate::kernel::FloatBinaryOperator::Subtract => SyntaxTerm::Subtract(left, right),
                crate::kernel::FloatBinaryOperator::Multiply => SyntaxTerm::Multiply(left, right),
                crate::kernel::FloatBinaryOperator::Divide => SyntaxTerm::Divide(left, right),
            }
        }
        Node::FloatCall(call) => raise_call(&call.name, &call.arguments, inputs)?,
        Node::FloatCompare {
            operator,
            arguments,
            ..
        } => noted_bool_value(surface_float_comparison(
            *operator,
            recurse(&arguments[0])?,
            recurse(&arguments[1])?,
        ))
        .ok()?,
        Node::FloatIdentity { arguments, .. } => noted_bool_value(SyntaxProposition::Comparison {
            left: recurse(&arguments[0])?,
            operator: ComparisonOperator::Equal,
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::FloatClassify {
            classification,
            operand,
            ..
        } => noted_bool_value(SyntaxProposition::FloatClassification {
            expression: recurse(operand)?,
            classification: syntax::CFloatClassification::from_kernel(*classification),
        })
        .ok()?,
        _ => unreachable!("float expression dispatch"),
    })
}

#[derive(Clone, Copy)]
struct SynthesisInputs<'a> {
    parameter_binding: ParameterBinding<'a>,
    state: &'a ExecutionState,
    bound_variables: &'a BTreeMap<Variable, SurfaceBinder>,
}

impl<'a> SynthesisInputs<'a> {
    fn new(
        parameter_binding: ParameterBinding<'a>,
        state: &'a ExecutionState,
        bound_variables: &'a BTreeMap<Variable, SurfaceBinder>,
    ) -> Self {
        Self {
            parameter_binding,
            state,
            bound_variables,
        }
    }

    fn term(self, term: &KernelTerm) -> Option<SyntaxTerm> {
        crate::surface::proof::raise_lower_audit::spelling(
            || crate::surface::proof::raise_lower_audit::term_head("term", &term.node()),
            || raise_kernel_term_unaudited(term, self),
        )
    }
}

/// The shared term-to-surface boundary. Arithmetic and calls have common
/// children; the legacy leaf dispatch is temporary and never projects away
/// part of a value. Fold bodies retain their typed lexical scope.
pub(super) fn raise_kernel_term(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    SynthesisInputs::new(parameter_binding, state, bound_variables).term(term)
}

fn raise_kernel_term_unaudited(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    use crate::kernel::{KernelTermNode as Node, KernelType};
    // A program parameter changes the argument carrier, not its spelling.
    // Peel that envelope without another recursive renderer frame.
    let term = match term.node() {
        Node::ProgramParameter { operand } => operand,
        _ => term,
    };
    if let Some(result) = synthesis_result_term(term) {
        return Some(result);
    }
    let category = if term.ty() == &KernelType::Integer {
        "integer"
    } else {
        "function-call"
    };
    let _frame = SurfaceSynthesisFrame::enter(category)?;
    if let Node::If {
        arguments: [zero_test, if_true, if_false],
    } = term.node()
        && matches!(if_true.node(), Node::BoolLiteral(false))
        && matches!(if_false.node(), Node::BoolLiteral(true))
        && let Some(read) = synthesize_boolean_cell_read(
            crate::kernel::BooleanOperandView::Shared(zero_test),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(read);
    }
    // The general renderer has large temporaries for unrelated Surface forms.
    // Keep them out of each recursive integer-operation frame, so the existing
    // depth budget can refuse a shared DAG before the thread stack runs out.
    if let Node::IntegerOperation {
        operator,
        arguments,
    } = term.node()
    {
        return raise_integer_operation(*operator, arguments, inputs);
    }
    if (matches!(
        term.node(),
        Node::MachineBinary { .. }
            | Node::MachineUnary { .. }
            | Node::MachineCast { .. }
            | Node::WrittenMachine(_)
            | Node::MachineObservationInput { .. }
            | Node::MemoryLoad { .. }
    ) || (matches!(term.node(), Node::If { .. })
        && matches!(term.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())))
        && let Some(named) = raise_named_machine_value(term, state)
    {
        return named;
    }
    if let Node::MachineBinary {
        format,
        operator,
        arguments,
    } = term.node()
    {
        if (*format, *operator) == (MachineIntegerType::Int64, MachineBinaryOp::Subtract)
            && let Some(difference) = parameter_pointer_difference(
                arguments.each_ref().map(MachineOperandView::Shared),
                parameter_binding,
                state,
                bound_variables,
            )
        {
            return Some(difference);
        }
        // Narrowing `n - 1u64` to `uint32` retains a 32-bit difference at the
        // low word's format. `n as uint32 - 1` is another operation.
        if *format == MachineIntegerType::Int32
            && term.ty() == &KernelType::Program(ProgramType::UInt32)
            && let Some(sum) = raise_low_word_sum(
                MachineOperandView::Shared(term),
                MachineIntegerType::UInt32,
                inputs,
            )
        {
            return Some(sum);
        }
        return raise_machine_binary(*format, *operator, arguments, |child| {
            let mut expression = inputs.term(child)?;
            // The low-word cast decides the C type of the whole operation. A
            // 32-bit operation can wrap as `uint32` under this same format, so
            // its own type says which one was written.
            if *format == MachineIntegerType::Int32
                && term.ty() == &KernelType::Program(ProgramType::Int32)
            {
                spell_signed_low_word_operand(MachineOperandView::Shared(child), &mut expression);
            }
            // A shift count keeps its own type; every other operand of a signed
            // operation is read signed, whatever format produced its word.
            let shift_count = matches!(
                operator,
                MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight
            ) && std::ptr::eq(child, &arguments[1]);
            if *format == MachineIntegerType::Int64 && !shift_count {
                synthesize_signed_wide_operand(child, expression, parameter_binding, state)
            } else {
                Some(expression)
            }
        });
    }
    raise_kernel_term_dispatch(term, inputs)
}

/// The naming prologue every machine-integer operation and leaf passes
/// through before its own route. `Some(raised)` means a name was selected,
/// and `raised` is then final: `None` inside it is a refusal, never a cue to
/// try a later route. `None` means no name applies, and the term's own
/// provenance selects its route in `raise_kernel_term_dispatch`.
///
/// The order is fixed and is not a fallback chain. Each step is one keyed
/// lookup of the current state, never a trial among candidate spellings:
///
/// 1. A local holding the value, from the fingerprint-indexed local table.
///    A C name that holds the value now is how the source refers to it.
/// 2. A call step of the running statement whose result is the value, from
///    the fingerprint-indexed step results. Such a value names as
///    `<call>.result`. A value in that index that cannot be spelled that way
///    is a defect and is refused here, not handed to a later route.
/// 3. Otherwise the leaf's own provenance selects its kind in the dispatch:
///    a bound variable, a parameter (at function entry if reassigned), a
///    recorded read event's region result, or the retained producer itself
///    (a pure application raises as `f(args)`, which lowers back to it).
fn raise_named_machine_value(
    term: &crate::kernel::KernelTerm,
    state: &ExecutionState,
) -> Option<Option<SyntaxTerm>> {
    if let Some(named) =
        synthesize_named_integer_local(state, state.locals().names_holding_kernel_integer(term))
    {
        return Some(Some(named));
    }
    let step = state
        .step_results
        .as_ref()?
        .step_holding_kernel_integer(term)?;
    Some(call_step_result(step))
}

/// The value a parameter was passed, by the parameter's name. No local holds
/// it now, or a holding would have named it, so if that parameter is a local
/// of this state it has been reassigned, and its bare name means the new
/// value; the passed value is the parameter read at function entry.
fn parameter_value_spelling(name: String, state: &ExecutionState) -> SyntaxTerm {
    let bare = if crate::surface::is_click_value_name(&name) {
        SyntaxTerm::ProgramBinding(name.clone())
    } else {
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone().into()))
    };
    if state.locals().get(&name).is_some() {
        SyntaxTerm::At {
            selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            }),
            expression: Box::new(bare),
        }
    } else {
        bare
    }
}

/// A program variable no binder or live local names, raised by what minted
/// it. The order is fixed and each step is one keyed lookup:
///
/// 1. a proof binder bound to this variable (with its shadow check);
/// 2. a passed parameter whose value it is. A parameter's value is minted
///    at function entry; a later read event can return that same variable
///    (a volatile read of an unchanged parameter) without minting it, so
///    the parameter comes first;
/// 3. the running statement's read event or call step whose result it is;
/// 4. the one route its minting provenance selects, each a lookup keyed by
///    the variable: a recorded call's result, a population entry count, a
///    registered load, a model field, a slice's element count, or a binder
///    origin (not yet raised). Each is a
///    membership test that selects; once selected, a route that cannot
///    spell the variable refuses it and no later kind is consulted. The
///    keyed kinds come before the slice count and the binder origin because
///    a population entry count is minted kernel-fresh, not ordinary, and a
///    slice's element count can be the result a recorded call returned;
///    both are named by those keyed kinds today;
/// 5. only for an ordinary variable with no minting provenance, a holding,
///    each found through a keyed index: a local aggregate field (at the
///    cell a recorded point says held it), a reference-state local, a recorded
///    local, the newest recorded cell, or (in smart search) a
///    memory-resident local. This step is selected by the absence of
///    provenance, so it is a dispatch, not a fallback from a route that
///    failed.
fn raise_machine_variable(
    term: &crate::kernel::KernelTerm,
    variable: Variable,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let view = MachineOperandView::Shared(term);
    if let Some(name) = proof_binder_name(variable) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )));
    }
    if let Some(name) =
        crate::surface::diagnostics::describe_parameter_machine_operand(view, parameter_binding)
    {
        return Some(parameter_value_spelling(name, state));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_scalar(view))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    if let Some(results) = &state.step_results
        && let Some(result) = state_call_result(results.keyed_by_variable(variable), |_| true)
    {
        return result;
    }
    if let Some(result) =
        SYNTHESIS_RECORDED_POINTS.with(|slot| slot.borrow().as_ref()?.call_scalar_expression(view))
    {
        return Some(result);
    }
    if state.population_entry_count(variable).is_some()
        || state.population_with_entry_count(variable).is_some()
    {
        return synthesize_population_entry_count(variable, parameter_binding, state);
    }
    if let Some((_, pointer)) = crate::kernel::registered_load_for_variable(&variable) {
        return raise_load_minted_variable(
            variable,
            &pointer,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    if model_field_origin_on_path(variable, state).is_some() {
        return synthesize_scalar_model_field(variable, state);
    }
    if variable.counted_slice().is_some() {
        return slices::raise_slice_count(view, parameter_binding, state, bound_variables);
    }
    if !variable.is_ordinary() {
        return None.or_declined(|| format!("{variable:?}: no raise for its binder origin"));
    }
    synthesize_local_aggregate_field(view, state)
        .or_else(|| synthesize_state_local(view))
        .or_else(|| synthesize_recorded_local(view))
        .or_else(|| {
            synthesize_recorded_cell_value_with(view, |cell_state| {
                raise_kernel_term(term, parameter_binding, cell_state, bound_variables)
            })
        })
        .or_else(|| smart_memory_local_holding(variable, state))
        .or_declined(|| format!("{variable:?}: no minting provenance and no holding"))
}

/// A memory-resident scalar local holding exactly this variable reads as its
/// own name. Looking for aliases is a bounded smart search; a simple
/// certificate never scans unrelated slots.
fn smart_memory_local_holding(variable: Variable, state: &ExecutionState) -> Option<SyntaxTerm> {
    if !crate::instrumentation::smart_tactic_active()
        || STRUCTURAL_GOAL_SYNTHESIS.with(|slot| slot.get())
    {
        return None;
    }
    let name = state.local_name_holding_bitvector_variable(variable)?;
    Some(program_operand(ProgramExpression::Variable(
        surface_local_name(name),
    )))
}

/// A variable a registered load minted: the local holding it at that load,
/// then (in smart search) a memory-resident local, then the read itself in
/// this state, at function entry, or at the recorded point that holds it.
fn raise_load_minted_variable(
    variable: Variable,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if let Some(name) = state.local_name_holding_bitvector_variable_at(variable, pointer) {
        return Some(program_operand(ProgramExpression::Variable(
            surface_local_name(name),
        )));
    }
    if let Some(named) = smart_memory_local_holding(variable, state) {
        return Some(named);
    }
    if let Some(load) = registered_load_in_state(&variable, state) {
        return raise_kernel_term(
            &load.integer_operand()?,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    SYNTHESIS_ENTRY_STATE
        .with(|slot| {
            let slot = slot.borrow();
            let entry = slot.as_ref()?;
            let load = registered_load_in_state(&variable, entry)?;
            Some(SyntaxTerm::Old(Box::new(raise_kernel_term(
                &load.integer_operand()?,
                parameter_binding,
                entry,
                bound_variables,
            )?)))
        })
        .or_else(|| {
            synthesize_load_at_recorded_point(&variable, parameter_binding, bound_variables)
        })
}

/// `<call>.result` for a selected call step, or a refusal: a step result has
/// no other name.
fn call_step_result(step: u32) -> Option<SyntaxTerm> {
    crate::surface::diagnostics::step_result_expression(step)
        .or_declined(|| format!("call step {step} result: no `.result` spelling"))
}

// Pointer-value equality can name full pointers even when their addresses
// coincide. Address and offset comparisons retain their own operand types.
fn synthesize_pointer_equality_proposition(
    pair: crate::kernel::PointerEquality<'_>,
    operator: ComparisonOperator,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    use crate::kernel::PointerEquality;

    fn operands<T>(
        [left, right]: &[T; 2],
        raise: impl Fn(&T) -> Option<SyntaxTerm>,
    ) -> Option<[SyntaxTerm; 2]> {
        Some([raise(left)?, raise(right)?])
    }

    let [left, right] = match pair {
        PointerEquality::Address(pair) => {
            let raised = operands(pair, |address| {
                if let Some(result) = function_result_pointer_name(|pointer| {
                    pointer.address().shared().syntax_equal(address)
                }) {
                    return Some(result);
                }
                // A null test or reflexive address comparison can use the
                // stored word even when no source name holds the pointer.
                if let Some(word) = address.integer_address_root()
                    && (pair.contains(Address::null().shared()) || pair[0].syntax_equal(&pair[1]))
                {
                    return raise_integer_address_pointer(
                        word,
                        parameter_binding,
                        state,
                        bound_variables,
                    );
                }
                let address = address.export().ok()?;
                if let Some(member) = synthesize_member_array_element_address(
                    &address,
                    parameter_binding,
                    state,
                    bound_variables,
                ) {
                    return Some(member);
                }
                synthesize_surface_pointer_expression(
                    &address,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })?;
            let mut raised = raised.map(pointer_sum_operand);
            // A heterogeneous address comparison can use the character
            // view already supplied by one of its operands.
            if let [Some(left), Some(right)] = raised
                .each_ref()
                .map(|term| address_equality_operand_type(term, parameter_binding, state))
                && left != right
            {
                if left.is_character_pointer() && right.pointee_type().is_some() {
                    raised[1] = synthesize_character_view(raised[1].clone(), right, left)?;
                } else if right.is_character_pointer() && left.pointee_type().is_some() {
                    raised[0] = synthesize_character_view(raised[0].clone(), left, right)?;
                }
            }
            Some(raised)
        }
        PointerEquality::Offset(pair) => {
            // Each scaled offset raises as its index, so the comparison of the
            // indices is the offsets' equality only at one common stride.
            let stride = |offset| match AddressOffset::try_from_ref(offset).ok()?.view() {
                OffsetView::Int32Scaled { byte_width, .. }
                | OffsetView::Int64Scaled { byte_width, .. } => Some(byte_width),
                _ => None,
            };
            if let [Some(left), Some(right)] = pair.each_ref().map(stride)
                && left != right
            {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    format!(
                        "offset equality: its indices have strides {left} and {right}, so \
                         their comparison is not the offsets' equality"
                    )
                });
                return None;
            }
            operands(pair, |offset| {
                synthesize_surface_pointer_offset(
                    AddressOffset::try_from_ref(offset).ok()?,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })
        }
        PointerEquality::Pointer(pair) => {
            let [left, right] = pair;
            let allow_saved_address = can_bind_saved_pointer_address(left, right);
            operands(pair, |pointer| {
                synthesize_pointer_equality_operand(
                    &pointer.export().ok()?,
                    parameter_binding,
                    state,
                    bound_variables,
                    allow_saved_address,
                )
                .map(pointer_sum_operand)
            })
        }
    }?;
    Some(SyntaxProposition::Comparison {
        left,
        operator,
        right,
    })
}

/// A pointer sum or difference as an operand of a comparison. The comparison
/// printer gives C arithmetic a machine cast, which would truncate a pointer.
pub(super) fn pointer_sum_operand(operand: SyntaxTerm) -> SyntaxTerm {
    match operand {
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(base, index)) => SyntaxTerm::Add(
            Box::new(SyntaxTerm::ProgramExpression(*base)),
            Box::new(SyntaxTerm::ProgramExpression(*index)),
        ),
        SyntaxTerm::ProgramExpression(ProgramExpression::Subtract(base, index)) => {
            SyntaxTerm::Subtract(
                Box::new(SyntaxTerm::ProgramExpression(*base)),
                Box::new(SyntaxTerm::ProgramExpression(*index)),
            )
        }
        operand => operand,
    }
}

fn address_equality_operand_type(
    term: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    match term {
        SyntaxTerm::Add(base, _) => address_equality_operand_type(base, parameter_binding, state),
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(base, _)) => {
            address_equality_operand_type(
                &program_operand(base.as_ref().clone()),
                parameter_binding,
                state,
            )
        }
        SyntaxTerm::Old(expression)
        | SyntaxTerm::At { expression, .. }
        // A byte displacement keeps the type of the pointer it displaces.
        | SyntaxTerm::CUnary {
            operand: expression,
            op: CUnaryOp::PointerOffsetBytes(_),
        } => address_equality_operand_type(expression, parameter_binding, state),
        SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
            pointer, ..
        }) => address_equality_operand_type(
            &program_operand(pointer.as_ref().clone()),
            parameter_binding,
            state,
        ),
        SyntaxTerm::CUnary {
            op: CUnaryOp::Cast(shape),
            ..
        } => Some(shape.target_type),
        SyntaxTerm::ProgramExpression(ProgramExpression::Cast { target_type, .. }) => {
            Some(*target_type)
        }
        // A storage literal spells its byte view as an explicit cast.
        // A character parameter on the other side must use that view too.
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value.program_type().is_character_pointer() =>
        {
            Some(value.program_type())
        }
        term => spelled_declared_type(term, parameter_binding, state),
    }
}

/// Whether a rewrite put a parameter's address on a pointer that a memory read
/// supplied: the parameter's name alone is another pointer.
fn parameter_address_in_loaded_domain(value: &crate::kernel::SharedPointer) -> bool {
    let value = value.node();
    value.address != value.provenance
        && value.address.export().is_ok_and(|address| {
            matches!(
                address.base,
                AddressBase::ExternalArgument | AddressBase::ExternalObject(_)
            )
        })
        && value
            .provenance
            .export()
            .is_ok_and(|origin| matches!(origin.base, AddressBase::Load(_)))
}

fn raise_pointer_comparison(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let pair = match term.node() {
        Node::PointerEqual(pair) => {
            let [left, right] = pair.arguments();
            let same_address = left.node().address == right.node().address;
            let shared_address = same_address && !left.same_source_payload(right);
            let allow_saved_address = can_bind_saved_pointer_address(left, right);
            let operand = |value: &crate::kernel::SharedPointer| {
                if let Some(name) = pointer_names::shared_name(value) {
                    return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        name.into(),
                    )));
                }
                if shared_address
                    || value.node().address.integer_address_root().is_some()
                    || parameter_address_in_loaded_domain(value)
                {
                    return synthesize_pointer_equality_operand(
                        &value.export().ok()?,
                        inputs.parameter_binding,
                        inputs.state,
                        inputs.bound_variables,
                        allow_saved_address,
                    );
                }
                let address = value.node().address.export().ok()?;
                if let Some(member) = synthesize_bounded_member_pointer(
                    value,
                    &address,
                    inputs.parameter_binding,
                    inputs.state,
                    inputs.bound_variables,
                ) {
                    return Some(member);
                }
                if value.node().program_type.is_character_pointer()
                    && value.node().array.bounds().is_some()
                    && let Some(member) = raise_member_byte_view(
                        &value.export().ok()?,
                        value.node().program_type,
                        inputs.parameter_binding,
                        inputs.state,
                        inputs.bound_variables,
                    )
                {
                    return Some(member);
                }
                let expression = synthesize_pointer_equality_address(
                    &address,
                    value.node().program_type,
                    inputs.parameter_binding,
                    inputs.state,
                    inputs.bound_variables,
                )?;
                let expression = spelled_with_kept_bounds(
                    expression,
                    value.node().program_type,
                    &value.node().array,
                    inputs.parameter_binding,
                    inputs.state,
                )?;
                spelled_with_checked_root_bounds(
                    expression,
                    &address,
                    value.node().program_type,
                    value.node().array.is_known() && value.node().array.bounds().is_none(),
                )
            };
            let left = pointer_sum_operand(operand(left)?);
            let right = pointer_sum_operand(operand(right)?);
            if shared_address && left == right {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "pointer equality: its operands share an address but have no distinct names"
                        .to_string()
                });
                return None;
            }
            return noted_bool_value(SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            })
            .ok();
        }
        Node::AddressEqual { arguments, .. } => crate::kernel::PointerEquality::Address(arguments),
        Node::AddressOffsetEqual { arguments } => crate::kernel::PointerEquality::Offset(arguments),
        _ => return None,
    };
    noted_bool_value(synthesize_pointer_equality_proposition(
        pair,
        ComparisonOperator::Equal,
        inputs.parameter_binding,
        inputs.state,
        inputs.bound_variables,
    )?)
    .ok()
}

/// A single word-to-pointer conversion can bind the saved address of its
/// load. Comparing two conversions can observe separate read origins, even
/// when they decode the same numeric address.
fn can_bind_saved_pointer_address(
    left: &crate::kernel::SharedPointer,
    right: &crate::kernel::SharedPointer,
) -> bool {
    let left = &left.node().address;
    let right = &right.node().address;
    left != right && left.integer_address_root().is_some() != right.integer_address_root().is_some()
}

// Definedness names the written operation, even when a local holds its
// result. Keep its children shared and preserve the supported overflow profile.
fn synthesize_overflow_proposition(
    format: MachineIntegerType,
    operation: OverflowOperation,
    arguments: [crate::kernel::MachineOperandView<'_>; 2],
    overflowed: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    if !matches!(
        format,
        MachineIntegerType::Int32 | MachineIntegerType::Int64
    ) {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!("overflow: no spelling for an overflow fact at {format:?}")
        });
        return None;
    }
    let operation = match operation {
        OverflowOperation::Add => SyntaxTerm::Add,
        OverflowOperation::Subtract => SyntaxTerm::Subtract,
        OverflowOperation::Multiply => SyntaxTerm::Multiply,
        other => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                format!("overflow: no spelling for an overflow fact of {other:?}")
            });
            return None;
        }
    };
    let raise = |operand| raise_written_word(operand, parameter_binding, state, bound_variables);
    let [left, right] = arguments;
    let left = Box::new(raise(left)?);
    let right = Box::new(raise(right)?);
    let defined = SyntaxProposition::Defined {
        expression: operation(left, right),
    };
    Some(if overflowed {
        SyntaxProposition::Not(Box::new(defined))
    } else {
        defined
    })
}

// Keep the temporary proposition out of unrelated recursive term frames.
#[inline(never)]
fn synthesize_written_overflow_bool(
    format: MachineIntegerType,
    operation: OverflowOperation,
    operands: [crate::kernel::MachineOperandView<'_>; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::MachineOperandView;
    noted_bool_value(synthesize_overflow_proposition(
        format,
        operation,
        operands.map(MachineOperandView::written_input_view),
        true,
        parameter_binding,
        state,
        bound_variables,
    )?)
    .ok()
}

#[inline(never)]
fn raise_shared_overflow(
    format: MachineIntegerType,
    operation: OverflowOperation,
    arguments: &[crate::kernel::KernelTerm; 2],
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let proposition = synthesize_overflow_proposition(
        format,
        operation,
        arguments
            .each_ref()
            .map(crate::kernel::MachineOperandView::Shared),
        true,
        inputs.parameter_binding,
        inputs.state,
        inputs.bound_variables,
    )?;
    noted_bool_value(proposition).ok()
}

// Read spelling keeps the native boundary's selection order and state
// equality, but compares the common address without exporting its index DAG.
fn raise_algebraic_read(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{AlgebraicTermNode, KernelTermNode, KernelType};
    let (KernelType::Algebraic(ty), KernelTermNode::AlgebraicRead(read)) = (term.ty(), term.node())
    else {
        return None;
    };
    let (point, address) = read.parts();
    if point.read_version_id().is_some() {
        return synthesize_point_algebraic_read(
            ty,
            point,
            &address.export().ok()?,
            inputs.parameter_binding,
            inputs.state,
            inputs.bound_variables,
        );
    }
    let memory = point.seen_memory();
    let same_address = |pointer: &Address| address.syntax_equal(pointer.shared());
    if let Some((parameter, _)) = inputs
        .parameter_binding
        .parameters
        .iter()
        .zip(inputs.parameter_binding.arguments)
        .find(|(_, argument)| {
            argument
                .pointer_literal()
                .is_some_and(|value| same_address(value.address()))
        })
    {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Load(
            Box::new(ProgramExpression::Variable(
                crate::surface::surface_parameter_binding(parameter.binding_name()),
            )),
        )));
    }
    let held_at = |state: &ExecutionState| {
        let (name, _, _) = state.locals().held_value_locals().find(|(_, _, slot)| {
            crate::instrumentation::record_deterministic_work(1);
            same_address(slot)
        })?;
        let Some(ProgramValue::Parameter(held)) = state.held_local_value(name) else {
            return None;
        };
        let AlgebraicTermNode::MemoryLoad {
            point: held_memory,
            pointer,
        } = &held.node
        else {
            return None;
        };
        (ty == &held.algebraic_type && memory == held_memory.seen_memory() && same_address(pointer))
            .then(|| SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone())))
    };
    held_at(inputs.state).or_else(|| {
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let slot = slot.borrow();
            let points = slot.as_ref()?;
            let (selector, recorded) = if point.id().is_some() {
                points.point_naming_read(point)
            } else {
                points
                    .point_reading_memory(&memory)
                    .or_else(|| points.point_naming_read(point))
            }?;
            Some(SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(held_at(recorded)?),
            })
        })
    })
}

// Constructor fields retain their existing spelling policy independently of
// call arguments: pointer fields can need a root-view cast, and non-int32
// scalar fields currently require a named variable.
fn raise_constructor_field(
    term: &crate::kernel::KernelTerm,
    field_type: Option<&crate::kernel::AlgebraicValueType>,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    use crate::kernel::{KernelTermNode as Node, KernelType};
    let term = match term.node() {
        Node::ProgramParameter { operand } => operand,
        _ => term,
    };
    if matches!(term.node(), Node::MachineLiteral(_))
        || term.ty() == &KernelType::Bool
            && matches!(term.node(), Node::Variable(_) | Node::BoolLiteral(_))
    {
        return inputs.term(term);
    }
    if matches!(term.ty(), KernelType::Algebraic(_)) {
        return inputs.term(term);
    }
    if let Some(ProgramValue::Pointer(pointer)) = term.old_pointer_value() {
        if pointer.is_wide() {
            return slices::raise_slice(pointer, parameter_binding, state, bound_variables);
        }
        // A null pointer field is the literal `0` the field's pointer type
        // reads, as source writes it and as a null call argument raises; an
        // `int32` zero value does not fit the field.
        if pointer.address() == &Address::null() {
            return Some(SyntaxTerm::IntegerLiteral("0".into()));
        }
        let expression = raise_constructor_pointer(pointer, inputs)?;
        // A byte pointer field can hold a plain char pointer converted
        // from a signed-char target. Its source address alone loses the
        // byte view when the constructor is read back.
        if matches!(
            field_type,
            Some(crate::kernel::AlgebraicValueType::Program(
                ProgramType::Pointer(interned!(ProgramType::UInt8))
            ))
        ) {
            return synthesize_observation_operand(expression, ProgramType::UInt8.ptr());
        }
        // raise_whole_pointer recovers a parameter's nominal cast from
        // its pointee. A class guarantee need not change its expression.
        return Some(expression);
    }
    if term.ty() == &KernelType::Integer {
        // A field declared Integer types its argument; only a generic
        // field needs the ascription.
        if field_type == Some(&crate::kernel::AlgebraicValueType::Integer) {
            return inputs.term(term);
        }
        return inputs.term(term).map(integer_typed_expression);
    }
    // A machine integer field of any format raises as its own term: a byte
    // read, a widening cast or a variable alike.
    if let KernelType::Program(ty) = term.ty()
        && MachineIntegerType::from_program_type(*ty).is_some()
    {
        return inputs.term(term);
    }
    let ProgramValue::Bool(word) = term.old_boolean_value()? else {
        return None;
    };
    word.written_variable()?;
    raise_written_word(
        word.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )
}

/// A pointer at a proof binder's address, such as a match arm's payload,
/// classified by its retained provenance.
enum BinderAddressed {
    /// The binder's own value: its address with the binder as provenance.
    /// It is spelled by the binder, ahead of any C local holding a pointer
    /// into the binder's block, which can share the address while carrying
    /// the provenance of the read that produced it.
    Own(ProgramExpression),
    /// Another value at the binder's address, such as a read the binder's
    /// address was recovered for. The binder's name would lower to the
    /// binder's own pointer, so it is spelled from its retained form or not
    /// at all.
    Foreign,
    /// An algebraic binder's own value with no live name, such as a binder
    /// whose only binding now holds a read at its address. No other name's
    /// address route spells it, since that name can carry another
    /// provenance.
    UnnamedOwn,
}

fn binder_addressed_pointer(
    pointer: &crate::kernel::Pointer,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<BinderAddressed> {
    binder_addressed_pointer_at_address(
        pointer.address(),
        || pointer.provenance() == pointer.address(),
        bound_variables,
    )
}

fn binder_addressed_pointer_at_address(
    address: &Address,
    address_is_provenance: impl FnOnce() -> bool,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<BinderAddressed> {
    let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&address.base, address.offset.view())
    else {
        return None;
    };
    let name = folds::binder_name(false, *variable)
        .or_else(|| bound_variables.get(variable).cloned())
        .or_else(|| proof_binder_name(*variable));
    let own = address_is_provenance();
    Some(match name {
        Some(name) if own => BinderAddressed::Own(ProgramExpression::Variable(name.into())),
        Some(_) => BinderAddressed::Foreign,
        None if own && variable.algebraic_binder_index().is_some() => BinderAddressed::UnnamedOwn,
        None => return None,
    })
}

/// An operand of `defined(left - right)`. The subtraction counts elements of
/// the operand's own type, so an address spelled from a base declared at
/// another type names the local that holds the converted pointer, or carries
/// the conversion.
fn raise_distance_operand(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let expression =
        raise_predicate_pointer_argument(pointer, parameter_binding, state, bound_variables)?;
    let mut base = &expression;
    while let SyntaxTerm::Add(left, _) = base {
        base = left;
    }
    let mut base = base.clone();
    while let SyntaxTerm::ProgramExpression(ProgramExpression::Add(left, _)) = base {
        base = SyntaxTerm::ProgramExpression(*left);
    }
    if declared_pointee_of_named_pointer(&base, parameter_binding, state)
        .is_none_or(|pointee| Some(pointee) == pointer.program_type().pointee())
    {
        return Some(expression);
    }
    match exact_pointer_holder(pointer, state) {
        Some(holder) => Some(program_operand(holder)),
        None => synthesize_observation_operand(expression, pointer.program_type()),
    }
}

/// A whole pointer: a binder's own value by the binder, another value at a
/// binder's address from its retained form, and any other pointer through
/// the address routes.
/// A predicate's pointer argument, at the view the kernel passed.
/// The address whose `defined(...)` states a claim about opaque bounds. The
/// bounds' own identity selects the pointer that keeps them; an equal address
/// with other bounds states another claim.
fn raise_opaque_bounds_claim(
    bounds: &Address,
    claim: &crate::kernel::OpaqueBoundsClaim,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (start, width) = match claim {
        crate::kernel::OpaqueBoundsClaim::Covers { start, width } => (start, *width),
        crate::kernel::OpaqueBoundsClaim::BlockContains([from, to]) => {
            return raise_block_position(from, to, parameter_binding, state, bound_variables);
        }
        crate::kernel::OpaqueBoundsClaim::Contains(position) => {
            named_pointer_bases(parameter_binding, Some(state)).find(|(_, pointer, _)| {
                crate::kernel::pointer_keeps_opaque_bounds(pointer, bounds)
            })?;
            return synthesize_surface_pointer_expression(
                position,
                parameter_binding,
                state,
                bound_variables,
            );
        }
    };
    let owner = range_struct_owners(parameter_binding, state)
        .into_iter()
        .find(|owner| crate::kernel::pointer_keeps_opaque_bounds(&owner.pointer, bounds))?;
    let offset = start
        .shared_element_index_from_base_with_width(&owner.pointer, 1)?
        .operand_view()
        .word32_constant()?;
    let (name, field) = owner
        .layout
        .fields_from_byte_offset(offset)
        .take_while(|(_, field)| field.offset().bytes() == Some(offset))
        .find(|(_, field)| field.byte_width() == width)?;
    let ty = field.interface_type().to_kernel_type();
    // `defined(p->a)` of an array member: the array's own place.
    if ty.array_element_type().is_some() {
        let (_, mut place) = scalar_array_member_place(&owner.base, name, field, offset.into());
        if let SyntaxTerm::Field { field_type, .. } = &mut place
            && field.struct_name().is_some()
        {
            // The parser records no value type for an array of structs.
            *field_type = None;
        }
        return Some(place);
    }
    let member = field.struct_name().map_or(ty, ProgramType::struct_type);
    synthesize_member_address_in(start, width, member.ptr(), || [owner])
}

/// `(from as (uint8*)) + i`, or through the pointer type of the index's own
/// stride: a view of the whole block, displaced to `to`.
fn raise_block_position(
    from: &Address,
    to: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let base =
        synthesize_surface_pointer_expression(from, parameter_binding, state, bound_variables)?;
    let bytes = synthesize_observation_operand(base, ProgramType::UInt8.ptr())?;
    let displacement = to.offset_from_base(from)?;
    let raise = |index: MachineOperandView<'_>| {
        raise_written_word(index, parameter_binding, state, bound_variables)
    };
    let (index, stride) = match displacement.view() {
        OffsetView::Constant(bytes) => {
            let bytes = KernelTerm::int32_literal(i32::try_from(bytes).ok()? as u32);
            (raise(MachineOperandView::Shared(&bytes))?, 1)
        }
        OffsetView::Int32Scaled { index, byte_width }
        | OffsetView::Int64Scaled {
            index, byte_width, ..
        } => (raise(index.operand_view())?, byte_width),
        OffsetView::Add(..) | OffsetView::Variable(_) => return None,
    };
    let view = match stride {
        1 => bytes,
        2 => synthesize_observation_operand(bytes, ProgramType::Int16.ptr())?,
        4 => synthesize_observation_operand(bytes, ProgramType::Int32.ptr())?,
        8 => synthesize_observation_operand(bytes, ProgramType::Int64.ptr())?,
        _ => return None,
    };
    Some(SyntaxTerm::Add(Box::new(view), Box::new(index)))
}

fn raise_predicate_pointer_argument(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // A pointer cast from an integer is that cast, at the pointer's type.
    if let Some(word) = pointer.address().shared().integer_address_root() {
        return synthesize_observation_operand(
            raise_integer_address_pointer(word, parameter_binding, state, bound_variables)?,
            pointer.program_type(),
        );
    }
    if let Some(member) = raise_member_byte_view(
        pointer,
        pointer.program_type(),
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(member);
    }
    // A predicate over an aggregate local needs its declared pointee view.
    // The exact slot names the aggregate before the generic address routes
    // spell its byte storage.
    if let Some(name) = pointer
        .program_type()
        .pointee()
        .and_then(ProgramType::struct_name)
        && let Some(binding) = state.locals().name_for_slot(pointer.address())
        && binding.struct_name() == Some(name)
        && let Some(layout) = state.locals().aggregate_layout(binding)
    {
        let address = ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable(
            surface_local_name(binding),
        )));
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
            expression: Box::new(address),
            target_type: pointer.program_type(),
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct_size: layout.size().bytes(),
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        }));
    }
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?;
    // Storage no name in scope reaches, such as a local before its
    // declaration, is spelled by its block. The address route types that block
    // by the byte; the predicate reads it at the argument's own type.
    let expression = match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
            if value.pointer().is_some_and(|storage| {
                storage.address() == pointer.address()
                    && storage.program_type() != pointer.program_type()
            }) =>
        {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(ProgramValue::typed_pointer(
                pointer.address().clone(),
                pointer.program_type(),
            )))
        }
        expression => expression,
    };
    let expression = spelled_through_parameter_cast(expression, pointer, parameter_binding);
    if pointer.program_type().is_character_pointer()
        && matches!(
            pointer.shared().node().array,
            crate::kernel::KernelArrayObject::Allocation
        )
        && let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = &expression
        && let Some((parameter, argument)) = parameter_binding
            .naming
            .and_then(|index| index.pointer_source(pointer.address()))
        && crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
        && let Some(argument) = argument.pointer_literal()
        && argument.provenance() == pointer.provenance()
        && !matches!(
            argument.shared().node().array,
            crate::kernel::KernelArrayObject::Allocation
        )
    {
        return synthesize_allocation_byte_view(expression, pointer.program_type());
    }
    let expression = spelled_at_character_view(expression, pointer, state, pointer.program_type())?;
    spelled_with_kept_bounds(
        expression,
        pointer.program_type(),
        &pointer.shared().node().array,
        parameter_binding,
        state,
    )
}

/// `pointer`, of type `from`, at the character pointer type `view`. A cast of a
/// pointer to pointers is no byte view, so that one converts through Click's
/// untyped pointer.
fn synthesize_character_view(
    pointer: SyntaxTerm,
    from: ProgramType,
    view: ProgramType,
) -> Option<SyntaxTerm> {
    let pointer = if from.pointee_type().is_some_and(ProgramType::is_pointer) {
        synthesize_observation_operand(pointer, ProgramType::Opaque.ptr())?
    } else {
        pointer
    };
    synthesize_observation_operand(pointer, view)
}

/// Converting between character pointer types preserves their existing
/// bounds. The intermediate conversion ensures the final conversion forms
/// the byte view across the allocation, even for an already byte-typed base.
fn synthesize_allocation_byte_view(
    pointer: SyntaxTerm,
    character_type: ProgramType,
) -> Option<SyntaxTerm> {
    synthesize_observation_operand(
        synthesize_observation_operand(pointer, ProgramType::Void.ptr())?,
        character_type,
    )
}

/// `expression`, an address route's spelling, at the pointer type `view`.
/// The address routes name an allocation by its region (or an automatic local
/// by `&name`), which lowers at the declared pointer type; a character view of
/// it, such as C's `(unsigned char *)(void *)p` or `((&obj) as (uint8 *))`,
/// must carry that view cast so pointer comparisons retain matching types.
fn spelled_at_character_view(
    expression: SyntaxTerm,
    pointer: &Address,
    state: &ExecutionState,
    view: ProgramType,
) -> Option<SyntaxTerm> {
    if !view.is_character_pointer() {
        return Some(expression);
    }
    match &expression {
        SyntaxTerm::RegionAllocation(region) => {
            let recorded = SYNTHESIS_RECORDED_POINTS.with(|points| {
                Some(
                    points
                        .borrow()
                        .as_ref()?
                        .region_allocation(region)
                        .ok()?
                        .program_type(),
                )
            })?;
            if recorded == view {
                return Some(expression);
            }
            synthesize_observation_operand(
                synthesize_observation_operand(expression, ProgramType::Void.ptr())?,
                view,
            )
        }
        SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::PointerOffsetBytes(_),
        } if matches!(operand.as_ref(), SyntaxTerm::RegionAllocation(_)) => {
            synthesize_observation_operand(expression, view)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(target))
            if matches!(target.as_ref(), ProgramExpression::Variable(_)) =>
        {
            let needs_cast = match &pointer.base {
                AddressBase::AutomaticLocal { binding, .. } => {
                    binding.struct_name().is_some() || binding.program_type() != view.pointee_type()
                }
                _ => state
                    .locals()
                    .name_for_slot(&pointer.with_offset(AddressOffset::constant(0)))
                    .is_some_and(|name| {
                        state.locals().aggregate_layout(name).is_some()
                            || state
                                .locals()
                                .scalar_object_type(name)
                                .is_some_and(|ty| Some(ty) != view.pointee_type())
                    }),
            };
            if needs_cast {
                synthesize_observation_operand(expression, view)
            } else {
                Some(expression)
            }
        }
        _ => Some(expression),
    }
}

fn raise_whole_pointer(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match binder_addressed_pointer(pointer, bound_variables) {
        Some(BinderAddressed::Own(binder)) => Some(SyntaxTerm::ProgramExpression(binder)),
        Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => {
            synthesize_pointer_equality_operand(
                pointer,
                parameter_binding,
                state,
                bound_variables,
                false,
            )
        }
        None => exact_pointer_holder(pointer, state)
            .map(SyntaxTerm::ProgramExpression)
            .or_else(|| synthesize_open_witness(pointer.address(), Some(pointer), state))
            .or_else(|| synthesize_pointer_model_field(pointer.address(), Some(pointer), state))
            .or_else(|| {
                // A constructor or call argument retains the whole converted
                // pointer. Its word and declared cast type give it a spelling
                // even when the address alone has no pointer expression.
                pointer.shared().node().address.integer_address_root()?;
                synthesize_pointer_equality_operand(
                    pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                    true,
                )
            })
            .or_else(|| {
                let bounds = pointer.shared().node().array.bounds()?;
                if pointer.program_type() != ProgramType::Void.ptr()
                    || bounds.start != pointer.shared().node().address
                {
                    return None;
                }
                synthesize_member_subobject_address(
                    pointer.address(),
                    bounds.written_width().word32_constant()?,
                    pointer.program_type(),
                    parameter_binding,
                    state,
                )
            })
            .or_else(|| {
                let expression = synthesize_surface_pointer_expression(
                    pointer.address(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?;
                spell_parameter_struct_allocation_view(expression, pointer, parameter_binding)
            }),
    }
}

/// An opened resource keeps the witness that selected its body. Name that
/// value through the resource, even when the unfold had no witness binding.
fn synthesize_open_witness(
    address: &Address,
    value: Option<&crate::kernel::Pointer>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    state
        .resources()
        .open_witness_fields(address)
        .find_map(|(identity, field)| {
            let ProgramValue::Pointer(held) =
                state.resource_witness(identity.into(), &[], field)?
            else {
                return None;
            };
            if held.address() != address
                || value.is_some_and(|value| !held.shared().same_source_payload(value.shared()))
            {
                return None;
            }
            let owner = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let points = points.as_ref()?;
                if let Some(name) = points.scope_names().name_of(identity) {
                    Some(name.to_owned())
                } else {
                    points
                        .unnamed_entry_resource_calls
                        .as_ref()?
                        .get(&identity)
                        .cloned()
                }
            })?;
            let resource = state.opened_resource_at_path(identity, &[])?;
            Some(SyntaxTerm::ResourceField(ResourceFieldAccess {
                owner,
                resource_name: resource.name().to_owned(),
                identity: identity.into(),
                children: Vec::new(),
                field: field.to_owned(),
                field_index: crate::kernel::ResourceFieldProjection::WITNESS,
                click_type: Some(ClickType::Program(InterfaceType::from(held.program_type()))),
                point_scope: crate::surface::PointScope::Lexical,
            }))
        })
}

/// A bare struct parameter can name the address without naming the whole
/// allocation view retained by a call argument. Keep that view and the
/// nominal struct type through the written character-pointer conversion.
fn spell_parameter_struct_allocation_view(
    expression: SyntaxTerm,
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::{KernelArrayObject, effective_type::CAccessClass};
    if let Some(name) = pointer
        .program_type()
        .pointee()
        .and_then(ProgramType::struct_name)
        && matches!(pointer.shared().node().array, KernelArrayObject::Allocation)
        && let Some(CAccessClass::Struct(record)) = pointer.object_class()
        && name == record.tag()
        && let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = &expression
        && let Some((parameter, argument)) = parameter_binding
            .naming
            .and_then(|index| index.pointer_source(pointer.address()))
        && crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
        && let Some(argument) = argument.pointer_literal()
        && argument.provenance() == pointer.provenance()
        && !matches!(
            argument.shared().node().array,
            KernelArrayObject::Allocation
        )
    {
        let byte_view = synthesize_observation_operand(expression, ProgramType::UInt8.ptr())?;
        let shape = CastShape::new(
            pointer.program_type(),
            crate::kernel::IntegerCastMode::Standard,
        );
        return Some(SyntaxTerm::CUnary {
            operand: Box::new(byte_view),
            op: CUnaryOp::Cast(shape),
        });
    }
    // Naming an address may select a parameter declared with a
    // different pointee, e.g. a void * passed to a struct * parameter.
    // Restore the constructor's declared view at that same address.
    if let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = &expression
        && let Some((parameter, _)) = parameter_binding
            .naming
            .and_then(|index| index.pointer_source(pointer.address()))
        && crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
        && pointer
            .program_type()
            .pointee()
            .is_some_and(|target| matches!(target, ProgramType::Struct(_) | ProgramType::Union(_)))
        && parameter.interface_type().to_kernel_type() != pointer.program_type()
    {
        return synthesize_observation_operand(expression, pointer.program_type());
    }
    Some(expression)
}

/// Only a source binding can name a pointer directly. A return place or
/// compiler temporary can hold it during cleanup, but the proof names the
/// value by its recorded expression (for example, `statement(0).result`).
fn can_name_pointer_local(name: &crate::kernel::BindingName) -> bool {
    !name
        .local_id()
        .is_some_and(|id| id.is_temporary() || id.is_return_place())
        && has_surface_iterator_binding(name)
}

/// A C local that holds exactly this pointer names it. Several locals can
/// hold pointers at one address, such as `rb` and a `container_of` result
/// converted to another struct type with other bounds. The address routes
/// name a pointer by its address alone, so they could pick a local whose
/// name lowers to that other pointer. One probe of the held-address index.
fn exact_pointer_holder(
    value: &crate::kernel::Pointer,
    state: &ExecutionState,
) -> Option<ProgramExpression> {
    state
        .locals()
        .pointer_objects_at(value.address())
        .find_map(|(name, held)| {
            crate::instrumentation::record_deterministic_work(1);
            (held == value
                && held.program_type() == value.program_type()
                && can_name_pointer_local(name))
            .then(|| ProgramExpression::Variable(surface_local_name(name)))
        })
}

fn raise_constructor_pointer(
    pointer: &crate::kernel::Pointer,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    raise_whole_pointer(
        pointer,
        inputs.parameter_binding,
        inputs.state,
        inputs.bound_variables,
    )
    .or_else(|| synthesize_loaded_pointer_value(pointer, inputs.parameter_binding, inputs.state))
    .and_then(|expression| {
        // Keep the historical decoding and restore the saved pointer
        // type before passing it to the constructor.
        if pointer.program_type() != ProgramType::Opaque.ptr()
            && is_raw_pointer_load_spelling(&expression)
        {
            return synthesize_raw_pointer_view(expression, pointer.program_type());
        }
        // Constructors implicitly retag object pointers
        // without widening their views. A checked root view
        // is the byte view a character conversion forms
        // (C11 6.3.2.3p7), retagged to `void *`; adding it to
        // a saved narrow view would change the value.
        if pointer.program_type() == ProgramType::Void.ptr()
            && pointer.bounds_are_known()
            && pointer.bounds().is_none()
        {
            let cast = |operand: SyntaxTerm, target_type| SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(CastShape::new(
                    target_type,
                    crate::kernel::IntegerCastMode::Standard,
                )),
                operand: Box::new(operand),
            };
            Some(cast(
                cast(expression, ProgramType::UInt8.ptr()),
                ProgramType::Void.ptr(),
            ))
        } else {
            Some(expression)
        }
    })
}

// Keep recursive machine arithmetic out of the general Surface renderer’s
// stack frame. The caller applies the same depth budget to each child.
fn raise_machine_binary(
    format: MachineIntegerType,
    operator: MachineBinaryOp,
    [left, right]: &[crate::kernel::KernelTerm; 2],
    raise: impl Fn(&crate::kernel::KernelTerm) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let left = Box::new(raise(left)?);
    let right = raise(right)?;
    let right = Box::new(
        if format == MachineIntegerType::UInt32
            && matches!(
                operator,
                MachineBinaryOp::Divide | MachineBinaryOp::Remainder
            )
        {
            synthesize_uint32_operand(right)?
        } else {
            right
        },
    );
    Some(match operator {
        MachineBinaryOp::Add => SyntaxTerm::Add(left, right),
        MachineBinaryOp::Subtract => SyntaxTerm::Subtract(left, right),
        MachineBinaryOp::Multiply => SyntaxTerm::Multiply(left, right),
        MachineBinaryOp::Divide => SyntaxTerm::Divide(left, right),
        MachineBinaryOp::Remainder => SyntaxTerm::Remainder(left, right),
        MachineBinaryOp::ShiftLeft | MachineBinaryOp::ShiftRight => {
            raise_machine_shift(format, operator, left, right)
        }
        MachineBinaryOp::BitwiseAnd => SyntaxTerm::BitwiseAnd(left, right),
        MachineBinaryOp::BitwiseOr => SyntaxTerm::BitwiseOr(left, right),
        MachineBinaryOp::BitwiseXor => SyntaxTerm::BitwiseXor(left, right),
    })
}

/// Spell a machine shift from its own format. C promotes an operand narrower
/// than 32 bits before shifting, so only Rust's `<<`/`>>`, which keep the
/// left operand's width, produce an 8- or 16-bit shift; it raises to the Rust
/// shift, which lowers back to that node. Wider shifts lower identically from
/// either spelling and keep the C one.
fn raise_machine_shift(
    format: MachineIntegerType,
    operator: MachineBinaryOp,
    left: Box<SyntaxTerm>,
    right: Box<SyntaxTerm>,
) -> SyntaxTerm {
    let narrow = format.bits() < 32;
    match (operator, narrow) {
        (MachineBinaryOp::ShiftLeft, true) => SyntaxTerm::RustShiftLeft(left, right),
        (MachineBinaryOp::ShiftRight, true) => SyntaxTerm::RustShiftRight(left, right),
        (MachineBinaryOp::ShiftLeft, false) => SyntaxTerm::ShiftLeft(left, right),
        _ => SyntaxTerm::ShiftRight(left, right),
    }
}

fn raise_integer_operation(
    operator: crate::kernel::KernelIntegerOperator,
    arguments: &[crate::kernel::KernelTerm],
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelIntegerOperator as Op;
    let recurse = |term| inputs.term(term);
    let mut arguments = arguments
        .iter()
        .map(recurse)
        .collect::<Option<Vec<_>>>()?
        .into_iter();
    let left = arguments.next()?;
    Some(match operator {
        Op::Negate => SyntaxTerm::Negate(Box::new(integer_typed_expression(left))),
        Op::Add => SyntaxTerm::Add(Box::new(left), Box::new(arguments.next()?)),
        Op::Subtract => SyntaxTerm::Subtract(Box::new(left), Box::new(arguments.next()?)),
        Op::Multiply => SyntaxTerm::Multiply(Box::new(left), Box::new(arguments.next()?)),
        Op::TruncatingQuotient | Op::TruncatingRemainder => SyntaxTerm::Call {
            name: if operator == Op::TruncatingQuotient {
                "truncating_quotient"
            } else {
                "truncating_remainder"
            }
            .into(),
            arguments: vec![left, arguments.next()?].into(),
        },
    })
}

// A printed comparison operand or conditional arm can reparse arithmetic as
// Integer. Keep the machine context of the bounded operation there.
fn spell_bounded_arithmetic_operand(
    term: &crate::kernel::KernelTerm,
    expression: SyntaxTerm,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    if let Node::MachineBinary {
        format:
            format @ (MachineIntegerType::Int32
            | MachineIntegerType::UInt32
            | MachineIntegerType::Int64
            | MachineIntegerType::UInt64),
        operator,
        arguments,
    } = term.node()
        && match operator {
            MachineBinaryOp::Add | MachineBinaryOp::Subtract | MachineBinaryOp::Multiply => {
                matches!(
                    arguments.each_ref().map(|child| child.node()),
                    [
                        Node::Variable(_),
                        Node::Variable(_) | Node::MachineLiteral(_)
                    ] | [Node::MachineLiteral(_), Node::Variable(_)]
                ) && (!format.is_signed()
                    || arguments
                        .iter()
                        .all(|child| matches!(child.node(), Node::Variable(_))))
            }
            MachineBinaryOp::Divide | MachineBinaryOp::Remainder => {
                *format == MachineIntegerType::UInt64
                    && matches!(arguments[0].node(), Node::Variable(_))
                    && (matches!(arguments[1].node(), Node::Variable(_))
                        || crate::kernel::MachineOperandView::Shared(&arguments[1])
                            .uint64_constant()
                            .is_some_and(|divisor| divisor != 0))
            }
            _ => false,
        }
        && matches!(
            expression,
            SyntaxTerm::Add(..)
                | SyntaxTerm::Subtract(..)
                | SyntaxTerm::Multiply(..)
                | SyntaxTerm::Divide(..)
                | SyntaxTerm::Remainder(..)
        )
    {
        // A cast of the result alone can leave the inner operation
        // signed. Give a literal its type where the operands are joined.
        let mut expression = expression;
        if *format == MachineIntegerType::UInt32
            && let SyntaxTerm::Add(a, b) | SyntaxTerm::Subtract(a, b) | SyntaxTerm::Multiply(a, b) =
                &mut expression
            && let Some(index) = arguments
                .iter()
                .position(|child| matches!(child.node(), Node::MachineLiteral(_)))
        {
            let spelling = if index == 0 { a } else { b };
            **spelling = synthesize_uint32_operand((**spelling).clone())?;
            return Some(expression);
        }
        synthesize_observation_operand(expression, format.program_type())
    } else {
        Some(expression)
    }
}

fn raise_machine_word_call(
    call: crate::kernel::MachineOperandView<'_>,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    use crate::kernel::MachineOperandView;
    let (name, words) = call.word_call()?;
    if crate::kernel::layout_term_spelling(name, words.len()).is_some() {
        // A layout query lowers to this exact nullary UInt64 program value.
        let format = MachineIntegerType::UInt64;
        let root = match call {
            MachineOperandView::Shared(root) => root.with_machine_observation_type(format),
        };
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            crate::kernel::ExecutionValue::Shared(root),
        )));
    }
    raise_machine_word_arguments(name, words, inputs)
}

fn raise_machine_word_arguments(
    name: &str,
    words: crate::kernel::MachineCallWords<'_>,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    use crate::kernel::MachineOperandView;
    let arguments = (0..words.len())
        .map(|index| {
            if let Some((nested, children)) = words.retained_untyped_call(index)
                && crate::kernel::layout_term_spelling(nested, children.len()).is_none()
            {
                let _frame = SurfaceSynthesisFrame::enter("function-call")?;
                return raise_machine_word_arguments(nested, children, inputs);
            }
            if let Some(mixed) = words.retained_untyped_mixed_call(index) {
                return synthesize_surface_call_with_inputs(
                    mixed.name(),
                    0..mixed.arity(),
                    |import, index| mixed.argument(index, import),
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            match words.get(index)? {
                MachineOperandView::Shared(root) => inputs.term(root),
            }
        })
        .collect::<Option<Vec<_>>>()?
        .into();
    Some(SyntaxTerm::Call {
        name: name.into(),
        arguments,
    })
}

/// A Boolean or machine conditional. With `sign_agnostic`, the conditional
/// is an operand of a 64-bit equality, which files its operands at `int64`
/// but reads no sign: each arm is spelled at its own type, as written, so
/// the spelling lowers back to the same conditional.
/// A 64-bit literal spelled at the type it was written at, `3u64`, as the
/// parser reads it; `None` for any other width.
fn written_wide_literal(literal: &crate::kernel::KernelMachineLiteral) -> Option<SyntaxTerm> {
    let expression = match literal.written_bits() {
        (MachineIntegerType::UInt64, bits) => {
            crate::kernel::program_expression::uint64_literal(bits as u64)
        }
        (MachineIntegerType::Int64, bits) => {
            crate::kernel::program_expression::int64_literal(bits as u64 as i64)
        }
        _ => return None,
    };
    Some(SyntaxTerm::ProgramExpression(expression))
}

fn raise_conditional(
    term: &crate::kernel::KernelTerm,
    arguments: &[crate::kernel::KernelTerm],
    sign_agnostic: bool,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    use crate::kernel::{KernelTermNode as Node, KernelType};
    let recurse = |term| inputs.term(term);
    // Integer literals need their mathematical type on re-entry. Pointers
    // and algebraic values keep the branch spellings of their own types.
    if matches!(term.ty(), KernelType::Integer | KernelType::Algebraic(_))
        || matches!(term.ty(), KernelType::Program(ty) if ty.is_pointer())
    {
        let arm = |i: usize| {
            let value = recurse(&arguments[i])?;
            Some(if term.ty() == &KernelType::Integer {
                integer_typed_expression(value)
            } else {
                value
            })
        };
        return Some(SyntaxTerm::If {
            condition: Box::new(raise_value_if_guard(&arguments[0], recurse(&arguments[0])?)),
            then_branch: Box::new(arm(1)?),
            else_branch: Box::new(arm(2)?),
        });
    }
    let signed_reading_of_unsigned_variable = |term: &crate::kernel::KernelTerm| {
        let Node::Variable(variable) = term.node() else {
            return false;
        };
        term.ty() == &KernelType::Program(ProgramType::Int64)
            && !bound_variables.contains_key(variable)
            && folds::binder_name(false, *variable).is_none()
            && variable_spells_uint64(term, parameter_binding, state)
    };
    // Whether an arm of a sign-agnostic conditional is spelled signed: a
    // literal written `int64`, a conditional with such an arm, or another
    // `int64` term other than a variable naming an unsigned value or a call,
    // whose word lowering reads at the format it is joined at.
    fn spells_int64_with(
        term: &crate::kernel::KernelTerm,
        unsigned_variable: &dyn Fn(&crate::kernel::KernelTerm) -> bool,
    ) -> bool {
        let int64 = KernelType::Program(ProgramType::Int64);
        match term.node() {
            Node::MachineLiteral(_) => {
                term.machine_literal_at_written_type()
                    .as_ref()
                    .map_or(term.ty(), crate::kernel::KernelTerm::ty)
                    == &int64
            }
            Node::If { arguments } => arguments[1..]
                .iter()
                .any(|arm| spells_int64_with(arm, unsigned_variable)),
            Node::Call { .. } => false,
            // An operation is spelled at its own format, `y as uint64` or
            // `y & 1u64`, whatever format the equality files it at.
            Node::MachineBinary { format, .. }
            | Node::MachineUnary { format, .. }
            | Node::MachineCast {
                destination: format,
                ..
            } => *format == MachineIntegerType::Int64,
            _ => term.ty() == &int64 && !unsigned_variable(term),
        }
    }
    let spells_int64 = |term: &crate::kernel::KernelTerm| {
        spells_int64_with(term, &signed_reading_of_unsigned_variable)
    };
    let arm = |index: usize| {
        let term = &arguments[index];
        // Lowering joins the two arms at one format. A literal arm
        // filed at a format its sibling arm's spelling does not lower
        // at is spelled at that format, so the arms join again. A
        // machine operation's spelling lowers at its own format,
        // whatever format the conditional files it at.
        let sibling = &arguments[3 - index];
        let sibling_format = match sibling.node() {
            Node::MachineBinary { format, .. } => Some(*format),
            _ => match sibling.ty() {
                KernelType::Program(sibling_type) => {
                    MachineIntegerType::from_program_type(*sibling_type)
                }
                _ => None,
            },
        };
        if let Node::MachineLiteral(literal) = term.node()
            && let Some(format) = sibling_format
            && term.ty() != &KernelType::Program(format.program_type())
        {
            // Exact 64-bit storage refuses a wider literal, even if the
            // low bits would fit the sibling's format.
            let (written, _) = literal.written_bits();
            if format.bits() == 64 && written.bits() > 64 {
                return None;
            }
            return Some(raise_literal_at(term, format));
        }
        // An arm of a sign-agnostic 64-bit equality operand is spelled
        // at its own type, as the conditional was written; so is a
        // conditional nested in it.
        if sign_agnostic && let Node::If { arguments } = term.node() {
            return raise_conditional(term, arguments, true, inputs);
        }
        // A literal arm filed at `int64` keeps the type it was written at,
        // `3u64`: at the filing it would be an `int64` value.
        if sign_agnostic
            && let Node::MachineLiteral(literal) = term.node()
            && let Some(written) = written_wide_literal(literal)
        {
            return Some(written);
        }
        // A call arm is the call as declared, as a call operand of the
        // equality itself is: lowering reads its word at the joined format.
        if let Node::Call { name, arguments } = term.node()
            && (sign_agnostic
                || term.declared_result().get() == Some(&KernelType::Program(ProgramType::UInt64))
                    && (matches!(sibling.node(), Node::MachineLiteral(literal)
                        if literal.written_bits().0 == MachineIntegerType::UInt64)
                        || matches!(sibling.node(), Node::Call { .. })
                            && sibling.declared_result().get() == term.declared_result().get()))
        {
            return raise_call(name, arguments, inputs);
        }
        let expression = spell_bounded_arithmetic_operand(term, recurse(term)?)?;
        // The signed 64-bit reading of an unsigned variable retains
        // the word, so its name needs the arm's type on the surface. Under
        // a sign-agnostic equality it needs it only to join a sibling arm
        // that is not spelled unsigned too.
        if (!sign_agnostic || spells_int64(sibling)) && signed_reading_of_unsigned_variable(term) {
            synthesize_observation_operand(expression, ProgramType::Int64)
        } else {
            Some(expression)
        }
    };
    let condition = if matches!(term.ty(), KernelType::Program(_))
        && let Some(condition) = raise_machine_comparison_guard(&arguments[0], inputs)
    {
        condition
    } else if matches!(arguments[0].node(), Node::BoolLiteral(_)) {
        // A literal guard stays a retained comparison, `true == true`:
        // bare `true` would lower to its selected arm alone.
        bool_truth(recurse(&arguments[0])?)
    } else {
        raise_value_if_guard(&arguments[0], recurse(&arguments[0])?)
    };
    Some(SyntaxTerm::If {
        condition: Box::new(condition),
        then_branch: Box::new(arm(1)?),
        else_branch: Box::new(arm(2)?),
    })
}

fn raise_kernel_term_dispatch(
    term: &crate::kernel::KernelTerm,
    inputs: SynthesisInputs<'_>,
) -> Option<SyntaxTerm> {
    let SynthesisInputs {
        parameter_binding,
        state,
        bound_variables,
    } = inputs;
    use crate::kernel::{KernelTermNode as Node, KernelType};
    let recurse = |term| inputs.term(term);
    Some(match term.node() {
        Node::ApplicationCount(count) => slices::raise_application_count(
            &count.application,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::Fold(fold) => folds::raise_fold(fold, parameter_binding, state, bound_variables)?,
        Node::Match(matched) => {
            matches::raise_match(matched, parameter_binding, state, bound_variables)?
        }
        Node::Package { operation, operand } => {
            use crate::kernel::PackageOperation;
            use crate::surface::PackageForm;
            match operation {
                PackageOperation::Pack(option) => {
                    let [key] = option.arguments() else {
                        return None;
                    };
                    // pack has no expected operand type. Restore the
                    // ascription a field would get from its constructor,
                    // including the pointer view of a raw address or null.
                    use crate::kernel::AlgebraicValueType as Ty;
                    let field_type = (key != &Ty::Integer).then_some(key);
                    let mut value = raise_constructor_field(operand, field_type, inputs)?;
                    if let Ty::Program(ty) = key
                        && ty.is_thin_pointer()
                    {
                        if matches!(&value, SyntaxTerm::IntegerLiteral(lit) if lit == "0") {
                            // The byte-view cast of a machine int32 is
                            // illegal. Spell the address at pointer width.
                            value = SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                ProgramValue::uint64_literal(0),
                            ));
                        }
                        value = synthesize_observation_operand(value, *ty)?;
                    }
                    if let Ty::Program(ty) = key
                        && MachineIntegerType::from_program_type(*ty).is_some()
                        && (integer_inference::contextual(&value)
                            || matches!(
                                value,
                                SyntaxTerm::ProgramExpression(ProgramExpression::Value(_))
                            ))
                    {
                        // A field has a declared type, but pack must carry the
                        // machine domain even when a literal prints without a suffix.
                        value = SyntaxTerm::MachineContext((*ty).into(), Box::new(value));
                    }
                    PackageForm::Pack.apply(value)
                }
                PackageOperation::Tag => PackageForm::Tag.apply(recurse(operand)?),
                PackageOperation::Project => {
                    let KernelType::Algebraic(option) = term.ty() else {
                        return None;
                    };
                    let [target] = option.arguments() else {
                        return None;
                    };
                    PackageForm::Project(Box::new(
                        crate::surface::generics::click_type_from_algebraic_value_type(target),
                    ))
                    .apply(recurse(operand)?)
                }
            }
        }
        Node::TypeValue(key) => quoted_type(key),
        Node::Constructor(_) if let Some(field) = raise_held_algebraic_field(term, state) => field,
        Node::Constructor(constructor) => {
            let schema = constructor.algebraic_type.variant(&constructor.variant);
            SyntaxTerm::AlgebraicConstructor {
                algebraic_type: surface_algebraic_type(&constructor.algebraic_type),
                variant: constructor.variant.clone(),
                arguments: constructor
                    .fields
                    .iter()
                    .enumerate()
                    .map(|(index, field)| {
                        let field_type = schema.and_then(|variant| variant.fields.get(index));
                        raise_constructor_field(field, field_type, inputs)
                    })
                    .collect::<Option<Vec<_>>>()?,
            }
        }
        Node::AlgebraicRead(_) => raise_algebraic_read(term, inputs)?,
        Node::Variable(_) if matches!(term.ty(), KernelType::Algebraic(_)) => {
            // Variable naming uses a bounded typed descriptor, not a tree export.
            synthesize_surface_algebraic(
                term.algebraic_native_term()?,
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::IntegerLiteral(value) => integer_literal_term(value),
        Node::Variable(variable) if term.ty() == &KernelType::Integer => {
            match folds::binder_name(true, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
                .or_else(|| proof_binder_name(*variable))
                // A name the loop phase gives a variable it binds, such as
                // the head's pass count `iterations`.
                .or_else(|| {
                    SYNTHESIS_BINDER_NAMES.with(|slot| {
                        slot.borrow()
                            .as_ref()
                            .and_then(|names| names.get(variable).cloned())
                    })
                }) {
                Some(name) => name.reference(),
                // An unnamed Integer variable is spelled by the record that
                // introduced it: a model field's mint, or a loop's pass count.
                None => match model_field_origin_on_path(*variable, state) {
                    Some(origin) => synthesize_integer_model_field(*variable, &origin, state)?,
                    // A loop's pass count past the loop.
                    None => SyntaxTerm::Binding(crate::surface::loop_iterations_spelling(
                        SYNTHESIS_RECORDED_POINTS.with(|slot| {
                            slot.borrow().as_ref()?.loop_naming_iterations(*variable)
                        })?,
                    )),
                },
            }
        }
        Node::IntegerOperation { .. } => unreachable!("integer operation dispatch"),
        Node::AlgebraicCall(call) => raise_call(&call.name, &call.arguments, inputs)?,
        Node::MachineWordCall { .. } => {
            raise_machine_word_call(crate::kernel::MachineOperandView::Shared(term), inputs)?
        }
        Node::Call { name, arguments } => {
            let call = raise_call(name, arguments, inputs)?;
            // The call node keeps its callee's declared result type. A root
            // that reads the call at that type is the call as written; one
            // that reads its word at the other signedness is a cast of it.
            // Native 128-bit calls refuse even identity casts, so their
            // unchanged declaration remains the supported spelling.
            if let KernelType::Program(ty) = term.ty()
                && MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|format| format.bits() <= 64)
            {
                let Some(declared) = term.declared_result().get() else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!("machine call `{name}`: no declared result type is retained")
                    });
                    return None;
                };
                if declared == term.ty() {
                    call
                } else {
                    synthesize_observation_operand(call, *ty)?
                }
            } else {
                call
            }
        }
        Node::BoolLiteral(value) => bool_literal(*value),
        Node::If { arguments } => raise_conditional(term, arguments, false, inputs)?,
        Node::BoolEqual { arguments } => noted_bool_value(SyntaxProposition::Comparison {
            left: recurse(&arguments[0])?,
            operator: ComparisonOperator::Equal,
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::IntegerCompare {
            operator,
            arguments,
        } => noted_bool_value(SyntaxProposition::Comparison {
            left: integer_typed_expression(recurse(&arguments[0])?),
            operator: (*operator).into(),
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::BoolCompare {
            format,
            relation,
            arguments,
        } => {
            // Wide equality reads unsigned literals as the same words. Keep
            // their payloads even beside a variable: signed casts change literals.
            use crate::kernel::MachineOperandView as V;
            let wide_equality = *relation == CompareRelation::Equal && format.bits() == 64;
            let unsigned_literal = wide_equality && arguments.iter().any(unsigned_literal_term);
            let unsigned_cast = |operand: V<'_>| {
                operand.cast().is_some_and(|(spelling, _, _, child)| {
                    matches!(
                        spelling,
                        MachineCastSpelling::UInt64FromInt32 | MachineCastSpelling::UInt64From32
                    ) && (child.variable().is_some() || child.direct_literal().is_some())
                        || (spelling == MachineCastSpelling::UInt64FromInt64
                            && child.variable().is_some())
                })
            };
            let operands = arguments.each_ref().map(V::Shared);
            // Equality compares bits. Casting to the Int64 filing type
            // would change or erase the unsigned cast.
            let unsigned_word = wide_equality
                && operands.iter().copied().any(unsigned_cast)
                && operands
                    .iter()
                    .copied()
                    .all(|operand| unsigned_cast(operand) || operand.variable().is_some());
            // A `uint32` equality spells its literal operands as `uint32`
            // literals, as the condition raiser does: a high word, or one
            // beside another literal, is `4294967295u32`, not a cast of
            // its `int32` spelling.
            let unsigned_word_equality =
                *relation == CompareRelation::Equal && *format == MachineIntegerType::UInt32;
            let words = arguments
                .each_ref()
                .map(|term| V::Shared(term).written_word32());
            let literals = [0, 1].map(|index| {
                let bits = words[index].filter(|_| unsigned_word_equality)?;
                (bits >= 1 << 31 || words[1 - index].is_some()).then(|| {
                    SyntaxTerm::ProgramExpression(
                        crate::kernel::program_expression::uint32_literal(bits),
                    )
                })
            });
            let operand = |term| {
                let mut expression = spell_bounded_arithmetic_operand(term, recurse(term)?)?;
                if *format == MachineIntegerType::Int32 {
                    spell_signed_low_word_operand(V::Shared(term), &mut expression);
                }
                if unsigned_literal || (unsigned_word && unsigned_cast(V::Shared(term))) {
                    Some(expression)
                } else {
                    let ty = if unsigned_word {
                        ProgramType::UInt64
                    } else {
                        format.program_type()
                    };
                    synthesize_observation_operand(expression, ty)
                }
            };
            // As in the condition raiser: an equality between `unsigned long`
            // reads or calls and operands that read alike at either signedness is
            // spelled unsigned, decided before spelling
            // ([`wide_equality_is_unsigned`]).
            let signed_by_source = |term: &crate::kernel::KernelTerm| {
                is_descriptor_read(term) || matches!(term.node(), Node::Call { .. })
            };
            let unsigned_equality = wide_equality
                && arguments
                    .iter()
                    .all(|term| signed_by_source(term) || unsigned_literal_term(term))
                && wide_equality_is_unsigned(arguments.each_ref().map(|term| {
                    if signed_by_source(term) {
                        wide_operand_sign(V::Shared(term), parameter_binding, state)
                    } else {
                        WideOperandSign::Either
                    }
                }));
            if unsigned_equality {
                let [left, right] = arguments.each_ref().map(|term| {
                    if signed_by_source(term) {
                        synthesize_unsigned_wide_operand(
                            V::Shared(term),
                            parameter_binding,
                            state,
                            bound_variables,
                        )
                    } else {
                        inputs.term(term)
                    }
                });
                return noted_bool_value(SyntaxProposition::Comparison {
                    left: left?,
                    operator: ComparisonOperator::Equal,
                    right: right?,
                })
                .ok();
            }
            let [left_literal, right_literal] = literals;
            noted_bool_value(SyntaxProposition::Comparison {
                left: match left_literal {
                    Some(literal) => literal,
                    None => operand(&arguments[0])?,
                },
                operator: (*relation).into(),
                right: match right_literal {
                    Some(literal) => literal,
                    None => operand(&arguments[1])?,
                },
            })
            .ok()?
        }
        // Offset spelling still uses its existing address context at the
        // explicit Surface boundary; no new standalone offset syntax.
        Node::AlgebraicEqual { arguments } => noted_bool_value(SyntaxProposition::Comparison {
            left: recurse(&arguments[0])?,
            operator: ComparisonOperator::Equal,
            right: recurse(&arguments[1])?,
        })
        .ok()?,
        Node::BoolOverflow {
            format,
            operation,
            arguments,
        } => raise_shared_overflow(*format, *operation, arguments, inputs)?,
        Node::PointerTermEqual {
            arguments: [left, right],
        } => noted_bool_value(SyntaxProposition::Comparison {
            left: recurse(left)?,
            operator: ComparisonOperator::Equal,
            right: recurse(right)?,
        })
        .ok()?,
        Node::PointerEqual(_) | Node::AddressEqual { .. } | Node::AddressOffsetEqual { .. } => {
            raise_pointer_comparison(term, inputs)?
        }
        Node::Variable(_) if term.ty() == &KernelType::Bool => synthesize_surface_bool(
            crate::kernel::BooleanOperandView::Shared(term),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::BoolCast {
            destination,
            operand,
        } => synthesize_observation_operand(recurse(operand)?, destination.program_type())?,
        Node::IntegerToMachine {
            destination,
            operand,
        } => {
            if let Some(named) = synthesize_named_integer_local(
                state,
                state.locals().names_holding_kernel_integer(term),
            ) {
                named
            } else if matches!(
                destination,
                MachineIntegerType::Int128 | MachineIntegerType::UInt128
            ) && let Node::IntegerOperation {
                operator:
                    operator @ (crate::kernel::KernelIntegerOperator::TruncatingQuotient
                    | crate::kernel::KernelIntegerOperator::TruncatingRemainder),
                arguments,
            } = operand.node()
                && let [left, right] = arguments.as_slice()
                && let (
                    Node::MachineObservation {
                        format: left_format,
                        operand: left_operand,
                    },
                    Node::MachineObservation {
                        format: right_format,
                        operand: right_operand,
                    },
                ) = (left.node(), right.node())
                && *left_format == *destination
                && *right_format == *destination
            {
                let left = recurse(left_operand)?;
                let right = recurse(right_operand)?;
                let left = if left_operand.ty() == &KernelType::Program(destination.program_type())
                {
                    left
                } else {
                    synthesize_observation_operand(left, destination.program_type())?
                };
                let right =
                    if right_operand.ty() == &KernelType::Program(destination.program_type()) {
                        right
                    } else {
                        synthesize_observation_operand(right, destination.program_type())?
                    };
                match operator {
                    crate::kernel::KernelIntegerOperator::TruncatingQuotient => {
                        SyntaxTerm::Divide(Box::new(left), Box::new(right))
                    }
                    crate::kernel::KernelIntegerOperator::TruncatingRemainder => {
                        SyntaxTerm::Remainder(Box::new(left), Box::new(right))
                    }
                    _ => unreachable!(),
                }
            } else {
                SyntaxTerm::Call {
                    name: integer_conversion_name(*destination).into(),
                    arguments: vec![recurse(operand)?].into(),
                }
            }
        }
        Node::MachineObservation { format, operand } => {
            if let Some(observed) = raise_low_word_observation(operand, *format, inputs) {
                return Some(observed);
            }
            let mut expression = recurse(operand)?;
            // Observe a low word directly at its signed type. Going through
            // uint32 first introduces a second conversion on replay.
            if *format == MachineIntegerType::Int32 {
                spell_signed_low_word_operand(MachineOperandView::Shared(operand), &mut expression);
            }
            // A signed address distance can retain an operand declared as
            // uint64. Cast the operand before arithmetic selects its format.
            if *format == MachineIntegerType::Int64
                && matches!(
                    operand.node(),
                    Node::MachineBinary {
                        format: MachineIntegerType::Int64,
                        operator: MachineBinaryOp::Add | MachineBinaryOp::Subtract,
                        ..
                    }
                )
                && let SyntaxTerm::Add(left, right) | SyntaxTerm::Subtract(left, right) =
                    &mut expression
            {
                for word in [left, right] {
                    if spelled_declared_type(word, parameter_binding, state)
                        == Some(ProgramType::UInt64)
                    {
                        **word = synthesize_observation_operand(
                            word.as_ref().clone(),
                            ProgramType::Int64,
                        )?;
                    }
                }
            }
            // A narrow arithmetic expression reparses with C's integer
            // promotions unless an annotation supplies its result type.
            let expression = if matches!(
                operand.node(),
                Node::MachineBinary { .. } | Node::MachineUnary { .. }
            ) {
                typed_narrow_operation(expression, *format)
            } else {
                expression
            };
            SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![match format {
                    // Narrow loads and conversions already spell their
                    // extended carrier. Adding a narrowing or promotion
                    // cast changes scoped observation nodes.
                    crate::kernel::MachineIntegerType::Int8
                    | crate::kernel::MachineIntegerType::UInt8
                    | crate::kernel::MachineIntegerType::Int16
                    | crate::kernel::MachineIntegerType::UInt16 => expression,
                    // A name declared at the observed type already reads
                    // at it; the cast would only restate its declaration.
                    _ if spelled_declared_type(&expression, parameter_binding, state)
                        == Some(format.program_type()) =>
                    {
                        expression
                    }
                    // So does a call declared to return the observed type.
                    _ if matches!(operand.node(), Node::Call { .. })
                        && matches!(expression, SyntaxTerm::Call { .. })
                        && operand.ty() == &KernelType::Program(format.program_type()) =>
                    {
                        expression
                    }
                    _ => synthesize_observation_operand(expression, format.program_type())?,
                }]
                .into(),
            }
        }
        Node::ProgramParameter { .. } => unreachable!("parameter envelope was peeled"),
        Node::PointerCall { call, .. } => recurse(call)?,
        // An array argument is its pointer, spelled as any pointer argument
        // is (a proof name, or `0` for null), read at the view's state.
        // A null array is formed at no state; it is the literal `0`.
        Node::ArrayReference { pointer, .. }
            if matches!(
                pointer.old_pointer_value(),
                Some(ProgramValue::Pointer(value)) if value.address() == &Address::null()
            ) =>
        {
            SyntaxTerm::IntegerLiteral("0".into())
        }
        // The call that takes a slice spells the state it is read at.
        Node::ArrayReference { pointer, .. }
            if term
                .ty()
                .array_reference_element()
                .is_some_and(|element| element.ptr().is_slice_pointer()) =>
        {
            let ProgramValue::Pointer(slice) = pointer.old_pointer_value()? else {
                return None;
            };
            slices::raise_slice(slice, parameter_binding, state, bound_variables)?
        }
        Node::ArrayReference { point, pointer } => {
            let raise = |selected: &ExecutionState| {
                if let Some(element) = term.ty().array_reference_element()
                    && let Some(ProgramValue::Pointer(value)) = pointer.old_pointer_value()
                    && let Some(member) = raise_member_byte_view(
                        value,
                        element.ptr(),
                        parameter_binding,
                        selected,
                        bound_variables,
                    )
                {
                    return Some(member);
                }
                let expression = match raise_call_argument(
                    pointer,
                    SynthesisInputs {
                        state: selected,
                        ..inputs
                    },
                )? {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            source_parameter_name(name),
                        ))
                    }
                    expression => expression,
                };
                // A containing record can share its first member's
                // address. The array argument needs the member's type.
                let element = term.ty().array_reference_element()?;
                // An opaque local has no conflicting declared element type.
                // Raw loads still need the explicit view handled below.
                // `byte_offset(s, 4)` and `s + 1` keep the type of `s`.
                let spelled = spelled_pointer_type(&expression, parameter_binding, selected);
                if spelled.ty.is_some_and(|ty| {
                    ty.is_thin_pointer() && ty != ProgramType::Opaque.ptr() && ty != element.ptr()
                }) {
                    let expression = synthesize_observation_operand(expression, element.ptr())?;
                    return match pointer.pointer_payload() {
                        Some(value) => spelled_with_kept_bounds(
                            expression,
                            element.ptr(),
                            &value.node().array,
                            parameter_binding,
                            selected,
                        ),
                        None => Some(expression),
                    };
                }
                // An allocation's name has the type its call returned, which
                // is not the byte type of an argument over its bytes.
                let expression = match pointer.old_pointer_value() {
                    Some(ProgramValue::Pointer(value)) => {
                        spelled_at_character_view(expression, value, selected, element.ptr())?
                    }
                    _ => expression,
                };
                raise_array_argument_pointer(expression, element)
            };
            match point {
                Some(point) => {
                    // The view at a named state can select the same indexed
                    // version as the write that introduced the array contents.
                    let names_version = |selected: &ExecutionState| {
                        array_reference_names_version(point, pointer, selected)
                    };
                    let here = if names_version(state) {
                        Some(raise(state)?)
                    } else {
                        None
                    };
                    // A pointer this state no longer names is written with
                    // its own `old` or `at`, which would select the array's
                    // version too.
                    if let Some(here) = here
                        && !matches!(here, SyntaxTerm::Old(_) | SyntaxTerm::At { .. })
                    {
                        here
                    } else if let Some(entry) =
                        SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
                        && names_version(&entry)
                    {
                        SyntaxTerm::Old(Box::new(raise(&entry)?))
                    } else {
                        synthesize_at_first_point(point, state, raise)?
                    }
                }
                // An array read at no state is an argument of a function
                // that reads no memory, which lowers its plain pointer
                // argument to no state.
                None => raise(state)?,
            }
        }

        Node::PointerRead { value, .. }
        | Node::PointerArithmetic { value, .. }
        | Node::Pointer(value) => {
            if let Some(name) = pointer_names::shared_name(value) {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into()))
            } else {
                synthesize_surface_value_in_scope(
                    term.old_pointer_value()?,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
        }
        node if node.written_word_slots().is_some()
            && matches!(term.ty(), KernelType::Program(ty)
                if *ty != ProgramType::Bool && MachineIntegerType::from_program_type(*ty)
                    .is_some_and(|format| format.bits() >= 32)) =>
        {
            raise_machine_word_call(crate::kernel::MachineOperandView::Shared(term), inputs)?
        }
        Node::WrittenMachine(_) | Node::MemoryLoad { .. }
            if let KernelType::Program(value_type @ (ProgramType::Int64 | ProgramType::UInt64)) =
                term.ty()
                && let Some((point, cell, crate::kernel::LoadKind::Bits64)) =
                    MachineOperandView::Shared(term).written_read_point() =>
        {
            synthesize_typed_word_read(
                point,
                &cell,
                *value_type,
                parameter_binding,
                state,
                bound_variables,
            )?
        }
        Node::WrittenMachine(input) => {
            // A retained call keeps its arguments even when its result is a byte.
            if input.format().bits() < 32 && term.node().written_word_mixed_call().is_none() {
                if let Some((destination, guard)) = term.node().written_word_boolean_cast() {
                    synthesize_observation_operand(
                        recurse(guard.root()?)?,
                        destination.program_type(),
                    )?
                } else {
                    // A narrow retained read (a `char` of a string literal is a
                    // `UInt8` read, #6094) raises as the read it is, at its
                    // version point.
                    let &KernelType::Program(value_type) = term.ty() else {
                        return None;
                    };
                    let (point, cell, kind) =
                        MachineOperandView::Shared(term).written_read_point()?;
                    if crate::kernel::LoadKind::of_type(value_type) != Some(kind) {
                        return None;
                    }
                    synthesize_typed_word_read(
                        point,
                        &cell,
                        value_type,
                        parameter_binding,
                        state,
                        bound_variables,
                    )?
                }
            } else if let Some(address) = input.written_address() {
                raise_integer_address(address, parameter_binding, state, bound_variables)?
            } else if (term.node().written_word_mixed_call().is_some()
                || term.node().written_word_boolean_cast().is_some()
                || MachineOperandView::Shared(term)
                    .written_read_point()
                    .is_some_and(|(point, _, _)| point.read_version_id().is_some()))
                && let Some(held) = synthesize_bitvector_holding(
                    MachineOperandView::Shared(term),
                    parameter_binding,
                    state,
                    |cell_state| {
                        raise_kernel_term(term, parameter_binding, cell_state, bound_variables)
                    },
                )
            {
                // A holding names the value first, as it does for any word.
                held?
            } else if let Some(call) = term.node().written_word_mixed_call() {
                // A retained library call raises as that call, as an
                // observation's retained call does.
                synthesize_surface_call_with_inputs(
                    call.name(),
                    0..call.arity(),
                    |import, index| call.argument(index, import),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if let Some((point, cell, kind)) =
                MachineOperandView::Shared(term).written_read_point()
                && point.read_version_id().is_some()
            {
                // A retained read raises as the read it is, at its version
                // point, typed by its load.
                synthesize_point_read(
                    point,
                    &cell,
                    versioned_read_type(&cell, kind)?,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if let Some((destination, guard)) = term.node().written_word_boolean_cast() {
                // A widened Boolean raises as the cast of its guard.
                let cast =
                    crate::kernel::KernelTerm::bool_cast(destination, guard.kernel_operand())
                        .ok()?;
                recurse(&cast)?
            } else {
                let opened = term.opened_written_machine()?;
                if let Some(leaf) =
                    raise_word_leaf(MachineOperandView::Shared(&opened), bound_variables)
                {
                    leaf
                } else if let Some(held) = synthesize_bitvector_holding(
                    MachineOperandView::Shared(term).written_producer(),
                    parameter_binding,
                    state,
                    |cell_state| {
                        raise_kernel_term(term, parameter_binding, cell_state, bound_variables)
                    },
                ) {
                    held?
                } else if matches!(opened.node(), Node::WrittenMachine(_)) {
                    // An opaque slot has no further Surface spelling.
                    return None;
                } else {
                    recurse(&opened)?
                }
            }
        }
        Node::MachineObservationInput {
            format,
            observation,
            ..
        } => {
            // A captured library call raises as that call at any width: its
            // result type is the observation's format.
            if let Some(application) = observation.captured_machine_application() {
                synthesize_surface_call_with_inputs(
                    application.name(),
                    0..application.arity(),
                    |import, index| {
                        application
                            .retained_compound_machine_argument(index)
                            .cloned()
                            .unwrap_or_else(|| import.argument(application.argument(index)))
                    },
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if let Some(call) = observation.written_mixed_call() {
                // A retained library call raises as that call at any width,
                // as a captured application does: its result type is the
                // observation's format.
                synthesize_surface_call_with_inputs(
                    call.name(),
                    0..call.arity(),
                    |import, index| call.argument(index, import),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if format.bits() < 32 {
                return None.or_declined(|| {
                    format!("observation {format:?}: narrow and not a retained call")
                });
            } else if observation.written_call_parts().is_some() {
                raise_machine_word_call(MachineOperandView::Shared(term), inputs)?
            } else if let Some(address) = observation.written_address() {
                raise_integer_address(&address, parameter_binding, state, bound_variables)?
            } else if matches!(observation.producer().node(), Node::BoolCast { .. }) {
                recurse(observation.producer())?
            } else if let Some((destination, guard)) =
                observation.producer().node().written_word_boolean_cast()
            {
                synthesize_observation_operand(recurse(guard.root()?)?, destination.program_type())?
            } else {
                return None.or_declined(|| {
                    format!("observation {format:?}: not a retained call or address")
                });
            }
        }
        Node::ImportedScalar(_) => {
            // The slot's carrier need not be the signature of the supplied call.
            let word = MachineOperandView::Shared(term).written_producer();
            let MachineOperandView::Shared(producer) = word;
            let mixed = producer.node().written_word_mixed_call();
            let retained_call = matches!(
                producer.node(),
                Node::Call { .. } | Node::FloatCall(_) | Node::FloatConvert { .. }
            );
            if (mixed.is_some() || retained_call || word.word_call().is_some())
                && let Some(held) =
                    synthesize_bitvector_holding(word, parameter_binding, state, |cell_state| {
                        raise_kernel_term(term, parameter_binding, cell_state, bound_variables)
                    })
            {
                held?
            } else if let Some(call) = mixed {
                synthesize_surface_call_with_inputs(
                    call.name(),
                    0..call.arity(),
                    |import, index| call.argument(index, import),
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else if retained_call {
                recurse(producer)?
            } else if word.word_call().is_some() {
                raise_machine_word_call(word, inputs)?
            } else if term.ty() == &KernelType::Program(ProgramType::Int32)
                && let Some((point, cell, crate::kernel::LoadKind::Int32)) =
                    word.written_read_parts()
            {
                synthesize_typed_word_read(
                    point,
                    cell,
                    ProgramType::Int32,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            } else {
                return None.or_declined(|| {
                    format!("imported {:?} scalar: no kernel spelling", term.ty())
                });
            }
        }
        Node::ObservedPointer(value) => recurse(value.source())?,
        Node::CallArgument(argument) => synthesize_legacy_call_argument(
            argument.value(),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::NativeDescriptor(_) | Node::ObservedArgument(_) => synthesize_legacy_call_argument(
            term.written_argument()?,
            parameter_binding,
            state,
            bound_variables,
        )?,
        Node::FloatIdentity { .. }
        | Node::FloatCompare { .. }
        | Node::FloatClassify { .. }
        | Node::FloatConvert { .. }
        | Node::FloatNegate { .. }
        | Node::FloatBinary { .. }
        | Node::FloatCall(_) => raise_float_expression(term, inputs)?,
        Node::FloatRead(read) => {
            let KernelType::Program(value_type) = term.ty() else {
                unreachable!("float read type");
            };
            raise_float_read(read, *value_type, parameter_binding, state, bound_variables)?
        }
        // A literal is spelled at the carrier it was written at, which it
        // retains: `0` written at `int32` and observed at `uint32` beside a
        // `uint32` operand is `0`, as written, not `0u32`.
        Node::MachineLiteral(literal)
            if let (
                written @ (MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int64
                | MachineIntegerType::UInt64),
                _,
            ) = literal.written_bits() =>
        {
            raise_literal_at(term, written)
        }
        Node::FloatLiteral { .. } | Node::MachineLiteral(_) => SyntaxTerm::ProgramExpression(
            ProgramExpression::value(crate::kernel::ExecutionValue::Shared(term.clone())),
        ),
        Node::MachineBinary { .. } => unreachable!("machine binary operation dispatch"),
        Node::MachineUnary { operand, .. } => SyntaxTerm::BitwiseNot(Box::new(recurse(operand)?)),
        Node::IntegerAddress { .. } | Node::ThreadHandle(_) => {
            let live = matches!(term.node(), Node::ThreadHandle(_))
                .then(|| {
                    synthesize_named_integer_local(
                        state,
                        state.locals().names_holding_kernel_integer(term),
                    )
                })
                .flatten();
            let expression = live.or_else(|| match term.node() {
                Node::IntegerAddress { address, .. } => raise_integer_address(
                    &address.export().ok()?,
                    parameter_binding,
                    state,
                    bound_variables,
                ),
                _ => synthesize_bitvector_holding(
                    MachineOperandView::Shared(term),
                    parameter_binding,
                    state,
                    |cell_state| {
                        raise_kernel_term(term, parameter_binding, cell_state, bound_variables)
                    },
                )
                .flatten(),
            })?;
            if term.ty() == &crate::kernel::KernelType::Program(ProgramType::Int64) {
                synthesize_observation_operand(expression, ProgramType::Int64)?
            } else {
                expression
            }
        }
        Node::MemoryLoad { kind, .. }
            if let Some(value_type) = kind.scalar_read_type()
                && let Some((point, address, _)) = term.written_read_descriptor()
                && point.read_version_id().is_some() =>
        {
            if kind.is_word32()
                && let Some(held) =
                    synthesize_recorded_scalar_read(MachineOperandView::Shared(term))
            {
                held
            } else {
                synthesize_point_read(
                    point,
                    &address,
                    value_type,
                    parameter_binding,
                    state,
                    bound_variables,
                )?
            }
        }
        Node::MemoryLoad { .. } => {
            return None.or_declined(|| "memory load: no read version point".to_string());
        }
        Node::Variable(variable)
            if let KernelType::Program(ty @ (ProgramType::Float32 | ProgramType::Float64)) =
                term.ty() =>
        {
            if let Some(name) = folds::binder_name(false, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
                .or_else(|| proof_binder_name(*variable))
            {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else {
                let Some((parameter, argument)) = parameter_binding
                    .naming
                    .and_then(|naming| naming.float_source(*ty, *variable))
                else {
                    // Any other float variable is a recorded call's result.
                    return SYNTHESIS_RECORDED_POINTS.with(|points| {
                        let region = points
                            .borrow()
                            .as_ref()?
                            .call_result_naming_float(*ty, *variable)?;
                        Some(SyntaxTerm::RegionResult(region))
                    });
                };
                let name = crate::surface::surface_parameter_binding(parameter.binding_name());
                let expression = program_operand(ProgramExpression::Variable(name.clone()));
                if parameter_names_its_argument(&name, argument, state) {
                    expression
                } else {
                    SyntaxTerm::Old(Box::new(expression))
                }
            }
        }
        Node::Variable(variable) => {
            if let Some(result) = synthesis_result_variable(*variable) {
                result
            } else if let Some(name) = folds::binder_name(false, *variable)
                .or_else(|| bound_variables.get(variable).cloned())
            {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else if let Some(named) = synthesize_named_integer_local(
                state,
                state.locals().names_holding_kernel_integer(term),
            ) {
                named
            } else {
                raise_machine_variable(term, *variable, parameter_binding, state, bound_variables)?
            }
        }
        Node::MachineCast { .. } => return raise_machine_cast(term, inputs),
    })
}

/// A machine conversion. Kept out of the recursive raiser's stack frame.
#[inline(never)]
fn raise_machine_cast(term: &KernelTerm, inputs: SynthesisInputs<'_>) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let SynthesisInputs {
        parameter_binding,
        state,
        ..
    } = inputs;
    let Node::MachineCast {
        encoding,
        source,
        destination,
        operand,
    } = term.node()
    else {
        return None;
    };
    let recurse = |term| inputs.term(term);
    Some({
        if let Some(named) =
            synthesize_named_integer_local(state, state.locals().names_holding_kernel_integer(term))
        {
            return Some(named);
        }
        if let Some(widened) = raise_widened_low_word(operand, *source, *destination, inputs) {
            return Some(widened);
        }
        let mut expression = recurse(operand)?;
        if *encoding == MachineCastSpelling::UInt64FromInt64
            && (spelled_declared_type(&expression, parameter_binding, state)
                == Some(ProgramType::UInt64)
                || unsigned_pointer_difference(MachineOperandView::Shared(operand)))
        {
            expression = synthesize_observation_operand(expression, ProgramType::Int64)?;
        }
        // Widen the retained narrow operation, not its C promotion.
        if matches!(
            operand.node(),
            Node::MachineBinary { .. } | Node::MachineUnary { .. }
        ) {
            expression = typed_narrow_operation(expression, *source);
        }
        if *encoding == MachineCastSpelling::Generic
            && crate::kernel::is_narrow_widening32(*source, *destination)
        {
            if *destination == MachineIntegerType::UInt32 {
                synthesize_uint32_operand(expression)?
            } else {
                synthesize_int32_operand(expression)?
            }
        } else {
            if matches!(
                encoding,
                MachineCastSpelling::Int64From32
                    | MachineCastSpelling::Int64FromUInt32
                    | MachineCastSpelling::UInt64From32
                    | MachineCastSpelling::UInt64FromInt32
            ) {
                expression = if matches!(
                    encoding,
                    MachineCastSpelling::Int64FromUInt32 | MachineCastSpelling::UInt64From32
                ) {
                    synthesize_uint32_operand(expression)?
                } else {
                    // Sign-extend the low word directly. Casting through
                    // uint32 first inserts a separate signedness change.
                    spell_signed_low_word_operand(
                        MachineOperandView::Shared(operand),
                        &mut expression,
                    );
                    synthesize_int32_operand(expression)?
                };
            }
            SyntaxTerm::CUnary {
                operand: Box::new(expression),
                op: CUnaryOp::Cast(CastShape::new(
                    destination.program_type(),
                    if *encoding == MachineCastSpelling::UInt32From64 {
                        crate::kernel::IntegerCastMode::Standard
                    } else {
                        crate::kernel::IntegerCastMode::CConversion
                    },
                )),
            }
        }
    })
}

fn integer_conversion_name(format: crate::kernel::MachineIntegerType) -> &'static str {
    use crate::kernel::MachineIntegerType::*;
    match format {
        Int8 => "to_int8",
        UInt8 => "to_uint8",
        Int16 => "to_int16",
        UInt16 => "to_uint16",
        Int32 => "to_int32",
        UInt32 => "to_uint32",
        Int64 => "to_int64",
        UInt64 => "to_uint64",
        Int128 => "to_int128",
        UInt128 => "to_uint128",
    }
}

/// The type the source declares for the scalar cell at `pointer`: a named
/// storage scalar, a field of an owned local aggregate, or a field of a
/// struct a parameter or local points to. Read from the declarations the
/// place routes of [`synthesize_cell_place`] use, in their order, without
/// spelling anything. None when no declaration covers the cell.
fn declared_cell_type(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    if let Some(ty) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .storage_scalars
            .get(pointer)
            .map(|(_, ty)| *ty)
    }) {
        return Some(ty);
    }
    if let Some(ty) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .storage_fields
            .get(pointer)
            .map(|field| field.ty)
    }) {
        return Some(ty);
    }
    // A scalar local's read retains its declaration on the address.
    if let AddressBase::AutomaticLocal { binding, .. } = &pointer.base
        && pointer.offset == crate::kernel::AddressOffset::constant(0)
        && binding.struct_name().is_none()
        && let Some(ty) = binding.program_type()
        && ty.array_length().is_none()
    {
        return Some(ty);
    }
    let owned_name: Option<crate::kernel::BindingName> = match &pointer.base {
        AddressBase::AutomaticLocal { binding, .. } => Some(binding.clone().into()),
        AddressBase::Concrete(block) => block
            .strip_prefix("local:")
            .and_then(|block| block.rsplit(':').next())
            .map(Into::into),
        _ => None,
    };
    if let Some(name) = owned_name
        && let (Some(slot), Some(layout)) = (
            state.locals().aggregate_object_pointer(&name),
            state.locals().aggregate_layout(&name),
        )
        && let Some(field) = layout
            .fields()
            .iter()
            .find(|field| slot.offset_by_layout(field.offset()) == *pointer)
    {
        return Some(field.program_type());
    }
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some(layout), Some(base)) = (parameter.struct_layout(), argument.pointer_literal())
        else {
            continue;
        };
        let Some(offset_bytes) = pointer
            .shared_element_index_from_base_with_width(base, 1)
            .and_then(|offset| offset.operand_view().word32_constant())
        else {
            continue;
        };
        if let Some((_, field)) = layout
            .fields()
            .iter()
            .find(|(_, field)| field.offset().bytes() == Some(offset_bytes))
        {
            if field.struct_name().is_some()
                && let Some((_, _, nested_type, _)) =
                    layout.scalar_field_at_byte_offset(offset_bytes)
            {
                return Some(nested_type.to_kernel_type());
            }
            return Some(field.interface_type().to_kernel_type());
        }
        if let Some((_, _, nested_type, _)) = layout.scalar_field_at_byte_offset(offset_bytes) {
            return Some(nested_type.to_kernel_type());
        }
    }
    struct_owners(parameter_binding, state)
        .into_iter()
        .find_map(|owner| {
            owner
                .layout
                .fields()
                .iter()
                .find_map(|(_, field)| {
                    let field_pointer = owner.pointer.offset_by_layout(field.offset());
                    (field_pointer.base == pointer.base
                        && crate::kernel::offsets_have_same_canonical_form(
                            &field_pointer.offset,
                            &pointer.offset,
                        ))
                    .then(|| {
                        if field.struct_name().is_some()
                            && let Some(offset) = field.offset().bytes()
                            && let Some((_, _, nested_type, _)) =
                                owner.layout.scalar_field_at_byte_offset(offset)
                        {
                            nested_type.to_kernel_type()
                        } else {
                            field.interface_type().to_kernel_type()
                        }
                    })
                })
                .or_else(|| {
                    let offset_bytes = pointer
                        .shared_element_index_from_base_with_width(&owner.pointer, 1)?
                        .operand_view()
                        .word32_constant()?;
                    owner
                        .layout
                        .scalar_field_at_byte_offset(offset_bytes)
                        .map(|(_, _, ty, _)| ty.to_kernel_type())
                })
        })
}

/// How an operand of a 64-bit equality bears on the equality's signedness,
/// decided from what the kernel term retains before anything is spelled.
#[derive(Clone, Copy, PartialEq, Eq)]
enum WideOperandSign {
    /// An operand whose source form records `uint64`.
    Unsigned,
    /// The same word at either signedness: an address, an untyped constant, a call
    /// (lowering reads its word at the equality's own format), or a read
    /// no scalar declaration covers.
    Either,
    /// Anything else, spelled as today at the kernel's signed format.
    Signed,
}

/// A pointer difference retains its unsigned address subtraction underneath
/// the signed `ptrdiff_t` observation.
fn unsigned_pointer_difference(operand: MachineOperandView<'_>) -> bool {
    matches!(
        operand.binary(),
        Some((MachineIntegerType::UInt64, MachineBinaryOp::Subtract, parts))
            if parts.into_iter().all(|part| part.integer_address().is_some())
    )
}

fn wide_operand_sign(
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> WideOperandSign {
    match term {
        term if slices::is_slice_count(term) => WideOperandSign::Unsigned,
        term if let Some((point, pointer, kind)) = term.written_read_parts()
            && point.read_version_id().is_some()
            && kind.scalar_read_type() == Some(ProgramType::Int64) =>
        {
            match declared_cell_type(pointer, parameter_binding, state) {
                Some(ProgramType::UInt64) => WideOperandSign::Unsigned,
                None => WideOperandSign::Either,
                Some(_) => WideOperandSign::Signed,
            }
        }
        term if term.integer_address().is_some() => WideOperandSign::Either,
        term if let Some((MachineCastSpelling::UInt64FromInt64, _, _, difference)) =
            term.cast()
            && unsigned_pointer_difference(difference) =>
        {
            WideOperandSign::Unsigned
        }
        // An operation the source wrote at `uint64` (`word | 1u64`,
        // `address(p) + tag`): its spelling is that unsigned operation.
        term if matches!(term.binary(), Some((MachineIntegerType::UInt64, ..))) => {
            WideOperandSign::Unsigned
        }
        term if let Some((MachineIntegerType::UInt64, _)) = term.written_literal_bits() => {
            WideOperandSign::Unsigned
        }
        term if term.int64_constant().is_some_and(|n| n < 0) => WideOperandSign::Signed,
        term if term.int64_constant().is_some() => WideOperandSign::Either,
        term if call_result_type(term, state) == Some(ProgramType::UInt64) => {
            WideOperandSign::Unsigned
        }
        term => {
            let root = term.root().clone();
            match root.node() {
                crate::kernel::KernelTermNode::Call { .. }
                | crate::kernel::KernelTermNode::If { .. } => {
                    wide_kernel_term_sign(&root, parameter_binding, state)
                }
                _ => WideOperandSign::Signed,
            }
        }
    }
}

/// The signedness of a 64-bit `KernelTerm` whose arms or callee declare its
/// type, used when a 64-bit equality files both operands at `int64`.
fn wide_kernel_term_sign(
    term: &crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> WideOperandSign {
    use crate::kernel::{KernelTermNode as Node, KernelType};
    match term.node() {
        _ if slices::is_slice_count(MachineOperandView::Shared(term)) => WideOperandSign::Unsigned,
        Node::Call { .. } => {
            if term.declared_result().get() == Some(&KernelType::Program(ProgramType::UInt64)) {
                WideOperandSign::Unsigned
            } else {
                WideOperandSign::Either
            }
        }
        Node::MachineBinary {
            format: MachineIntegerType::UInt64,
            ..
        }
        | Node::MachineUnary {
            format: MachineIntegerType::UInt64,
            ..
        }
        | Node::MachineCast {
            destination: MachineIntegerType::UInt64,
            ..
        } => WideOperandSign::Unsigned,
        Node::MachineLiteral(literal) => match literal.written_bits().0 {
            MachineIntegerType::UInt64 => WideOperandSign::Unsigned,
            MachineIntegerType::Int64 => WideOperandSign::Signed,
            _ => WideOperandSign::Either,
        },
        Node::MemoryLoad { kind, .. }
            if kind.scalar_read_type() == Some(ProgramType::Int64)
                && let Some((point, address, _)) = term.written_read_descriptor()
                && point.read_version_id().is_some() =>
        {
            match declared_cell_type(&address, parameter_binding, state) {
                Some(ProgramType::UInt64) => WideOperandSign::Unsigned,
                None => WideOperandSign::Either,
                Some(_) => WideOperandSign::Signed,
            }
        }
        Node::Variable(_) if variable_spells_uint64(term, parameter_binding, state) => {
            WideOperandSign::Unsigned
        }
        Node::If { arguments } => {
            let mut saw_unsigned = false;
            for arm in &arguments[1..] {
                match wide_kernel_term_sign(arm, parameter_binding, state) {
                    WideOperandSign::Signed => return WideOperandSign::Signed,
                    WideOperandSign::Unsigned => saw_unsigned = true,
                    WideOperandSign::Either => {}
                }
            }
            if saw_unsigned {
                WideOperandSign::Unsigned
            } else {
                WideOperandSign::Either
            }
        }
        _ if term.ty() == &KernelType::Program(ProgramType::UInt64) => WideOperandSign::Unsigned,
        _ => WideOperandSign::Signed,
    }
}

/// The type a call declared for the result `term` names: one of the
/// running statement's call steps, or a call result the path recorded. The
/// returned value retains its callee's declared type, so `result` of an
/// `unsigned long` function is unsigned wherever it is compared. Only a
/// call's own result variable names it: an expression a callee's contract
/// fixed its result to is spelled from the expression, not the call.
fn call_result_type(term: MachineOperandView<'_>, state: &ExecutionState) -> Option<ProgramType> {
    term.variable()?;
    let step = state.step_results.as_ref().and_then(|results| match term {
        MachineOperandView::Shared(root) => results
            .step_holding_kernel_integer(root)
            .and_then(|step| results.get(&step)),
    });
    if let Some(value) = step {
        return Some(value.program_type());
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .call_result_type_naming_integer(term)
    })
}

/// A variable that `wide_operand_sign` cannot classify, spelled by the
/// ordinary routes, with the sign of the declared type that spelling names:
/// a resource field's declared type, or the local or parameter a name
/// resolves to, as lowering resolves it. A logical binder is classified
/// from its scoped declaration, independent of any same-named local.
fn named_wide_variable(
    format: MachineIntegerType,
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, WideOperandSign)> {
    let variable = term.variable()?;
    if let Some(name) = folds::binder_name(false, *variable) {
        return (folds::program_binder_type(*variable) == Some(ProgramType::UInt64)).then(|| {
            (
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into())),
                WideOperandSign::Unsigned,
            )
        });
    }
    if bound_variables.contains_key(variable)
        || wide_operand_sign(term, parameter_binding, state) != WideOperandSign::Signed
    {
        return None;
    }
    let spelled = raise_operand_word(
        Some(format),
        term,
        parameter_binding,
        state,
        bound_variables,
    )?;
    let sign = match spelled_declared_type(&spelled, parameter_binding, state)? {
        ProgramType::UInt64 => WideOperandSign::Unsigned,
        _ => WideOperandSign::Signed,
    };
    Some((spelled, sign))
}

/// Whether `name` is one identifier, as a contract writes a binder.
pub(in crate::surface) fn is_plain_name(name: &str) -> bool {
    name.starts_with(|first: char| first.is_ascii_alphabetic() || first == '_')
        && name
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

/// The declared type of the value a raised scalar spelling names.
fn spelled_declared_type(
    spelled: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    let named = |name: crate::kernel::BindingName| {
        let locals = state.locals();
        locals
            .scalar_object_type(name.clone())
            // A local kept in memory holds its one value in an object.
            .or_else(|| locals.held_value_local(name.clone()).map(|(ty, _)| ty))
            .or_else(|| {
                let name = name.source_spelling()?;
                let parameter = match parameter_binding.index {
                    Some(index) => parameter_binding.parameters.get(index.position(name)?),
                    None => parameter_binding
                        .parameters
                        .iter()
                        .find(|parameter| parameter.name() == name),
                }?;
                Some(parameter.interface_type().to_kernel_type())
            })
    };
    match spelled {
        SyntaxTerm::ResourceField(access) => match &access.click_type {
            Some(ClickType::Program(interface_type)) => Some(interface_type.to_kernel_type()),
            _ => None,
        },
        // A field of an instance a call's region names, as lowering types it.
        SyntaxTerm::Field { .. } => {
            let field = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                crate::surface::lowering::resolve_region_instance_read(
                    slot.borrow().as_ref(),
                    spelled,
                )
            })?;
            match field.ok()?.click_type? {
                ClickType::Program(interface_type) => Some(interface_type.to_kernel_type()),
                _ => None,
            }
        }
        SyntaxTerm::Old(expression) | SyntaxTerm::At { expression, .. } => {
            spelled_declared_type(expression, parameter_binding, state)
        }
        SyntaxTerm::ProgramBinding(name) => named(name.as_str().into()),
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => {
            let lexical_type = PROOF_BINDER_VALUES.with(|slot| {
                let slot = slot.borrow();
                let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) =
                    slot.get(name)?
                else {
                    return None;
                };
                Some(value.program_type())
            });
            lexical_type.or_else(|| named(name.clone()))
        }
        _ => None,
    }
}

/// Retain the signed interpretation of a word named by an unsigned binding or
/// computed by an unsigned operation.
fn synthesize_signed_wide_operand(
    term: &crate::kernel::KernelTerm,
    expression: SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    use crate::kernel::KernelTermNode as Node;
    let unsigned_operation = matches!(
        term.node(),
        Node::MachineBinary {
            format: MachineIntegerType::UInt64,
            ..
        } | Node::MachineUnary {
            format: MachineIntegerType::UInt64,
            ..
        } | Node::MachineCast {
            destination: MachineIntegerType::UInt64,
            ..
        }
    );
    if unsigned_operation
        || spelled_declared_type(&expression, parameter_binding, state) == Some(ProgramType::UInt64)
    {
        synthesize_observation_operand(expression, ProgramType::Int64)
    } else {
        Some(expression)
    }
}

/// Whether a 64-bit equality is the unsigned comparison the source wrote:
/// some operand reads an `unsigned long` cell and every other operand reads
/// the same at either signedness. Decided once for both operands, so they
/// are spelled at one signedness and C converts neither.
fn wide_equality_is_unsigned(signs: [WideOperandSign; 2]) -> bool {
    signs.contains(&WideOperandSign::Unsigned) && !signs.contains(&WideOperandSign::Signed)
}

/// Whether an equality compares an unsigned operation with an `int64`
/// literal, as `(a - b) as int64 == 1i64` and the distance `e - p` of two
/// pointers do. The source wrote a signed comparison: an unsigned one keeps
/// a `uint64` literal.
fn compares_unsigned_operation_as_signed(operands: [MachineOperandView<'_>; 2]) -> bool {
    let operation = |term: MachineOperandView<'_>| {
        matches!(term.binary(), Some((MachineIntegerType::UInt64, ..)))
    };
    let signed_literal = |term: MachineOperandView<'_>| {
        matches!(
            term.written_literal_bits(),
            Some((MachineIntegerType::Int64, _))
        )
    };
    let [left, right] = operands;
    (operation(left) && signed_literal(right)) || (signed_literal(left) && operation(right))
}

/// An operand of an unsigned 64-bit equality, spelled unsigned: a read as
/// its `uint64` place (or `load<uint64>` where no place names it), an
/// address as `p as uint64`, a constant as its `uint64` literal, a call as
/// declared.
fn synthesize_unsigned_wide_operand(
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match term {
        term if slices::is_slice_count(term) => {
            slices::raise_slice_count(term, parameter_binding, state, bound_variables)
        }
        // The read is raised by the ordinary routes, in their order: a local
        // or recorded name that holds its value names it as before. Only
        // where the read itself is spelled is it decoded at `uint64`.
        term if let Some((_, pointer, _)) = term.written_read_parts() => {
            let _unsigned = UnsignedWideReadScope::enter(pointer);
            raise_operand_word(
                Some(MachineIntegerType::UInt64),
                term,
                parameter_binding,
                state,
                bound_variables,
            )
        }
        // An address is spelled at its own `uint64` format.
        term if term.integer_address().is_some() => raise_operand_word(
            Some(MachineIntegerType::UInt64),
            term,
            parameter_binding,
            state,
            bound_variables,
        ),
        term if let Some((MachineCastSpelling::UInt64FromInt64, _, _, difference)) =
            term.cast()
            && unsigned_pointer_difference(difference) =>
        {
            raise_kernel_term(term.root(), parameter_binding, state, bound_variables)
        }
        // The operation at its written `uint64` format, as the source wrote it.
        term if matches!(term.binary(), Some((MachineIntegerType::UInt64, ..))) => {
            raise_kernel_term(term.root(), parameter_binding, state, bound_variables)
        }
        term if let Some((MachineIntegerType::UInt64, bits)) = term.written_literal_bits() => {
            Some(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint64_literal(bits as u64),
            ))
        }
        // A signed constant is the same word read as its `uint64` value.
        term if let Some(constant) = term.int64_constant() => Some(SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::uint64_literal(constant as u64),
        )),
        // A call's `uint64` result is spelled as the call result it is,
        // already at the equality's unsigned format.
        term if call_result_type(term, state) == Some(ProgramType::UInt64) => raise_operand_word(
            Some(MachineIntegerType::UInt64),
            term,
            parameter_binding,
            state,
            bound_variables,
        ),
        term => {
            let root = term.root().clone();
            match root.node() {
                crate::kernel::KernelTermNode::Call { name, arguments } => raise_call(
                    name,
                    arguments,
                    SynthesisInputs::new(parameter_binding, state, bound_variables),
                ),
                crate::kernel::KernelTermNode::If { arguments } => raise_conditional(
                    &root,
                    arguments,
                    true,
                    SynthesisInputs::new(parameter_binding, state, bound_variables),
                ),
                _ => None,
            }
        }
    }
}

thread_local! {
    /// The cell of the 64-bit read an unsigned equality spells at `uint64`.
    static UNSIGNED_WIDE_READ: std::cell::RefCell<Option<Address>> =
        const { std::cell::RefCell::new(None) };
}

/// Marks, while it lives, the cell whose 64-bit reads the unsigned operand
/// being raised spells at `uint64`.
struct UnsignedWideReadScope(Option<Address>);

impl UnsignedWideReadScope {
    fn enter(pointer: &Address) -> Self {
        Self(UNSIGNED_WIDE_READ.with(|slot| slot.replace(Some(pointer.clone()))))
    }
}

impl Drop for UnsignedWideReadScope {
    fn drop(&mut self) {
        UNSIGNED_WIDE_READ.with(|slot| slot.replace(self.0.take()));
    }
}

/// The type a versioned read of `pointer` at `kind` is spelled at: its
/// kernel decoding, or `uint64` for a read of the cell an unsigned equality
/// marked. A read nested in that read's address is of another cell, so it
/// keeps its decoding.
fn versioned_read_type(pointer: &Address, kind: crate::kernel::LoadKind) -> Option<ProgramType> {
    if kind.scalar_read_type() == Some(ProgramType::Int64)
        && UNSIGNED_WIDE_READ.with(|slot| slot.borrow().as_ref() == Some(pointer))
    {
        return Some(ProgramType::UInt64);
    }
    kind.scalar_read_type()
}

/// Preserve a narrow operation at its own width. A cast of a promoted
/// operation would instead narrow the result of the wider operation.
fn typed_narrow_operation(expression: SyntaxTerm, format: MachineIntegerType) -> SyntaxTerm {
    let ty = match format {
        MachineIntegerType::Int8 => InterfaceType::Int8,
        MachineIntegerType::UInt8 => InterfaceType::UInt8,
        MachineIntegerType::Int16 => InterfaceType::Int16,
        MachineIntegerType::UInt16 => InterfaceType::UInt16,
        _ => return expression,
    };
    crate::surface::machine_context::annotate(ty, expression)
        .expect("a retained narrow operation has representable operands")
}

/// Keep the observation's interpretation inside its program point selector.
fn synthesize_observation_operand(
    expression: SyntaxTerm,
    format: ProgramType,
) -> Option<SyntaxTerm> {
    Some(match expression {
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector,
            expression: Box::new(synthesize_observation_operand(*expression, format)?),
        },
        SyntaxTerm::Old(expression) => SyntaxTerm::Old(Box::new(synthesize_observation_operand(
            *expression,
            format,
        )?)),
        // A literal displacement has no state of its own. Put the entire
        // cast inside old so it parses as an entry-state computation.
        SyntaxTerm::Add(base, index)
            if matches!(base.as_ref(), SyntaxTerm::Old(_))
                && matches!(
                    index.as_ref(),
                    SyntaxTerm::IntegerLiteral(_)
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Value(_))
                ) =>
        {
            let SyntaxTerm::Old(base) = *base else {
                unreachable!()
            };
            SyntaxTerm::Old(Box::new(synthesize_observation_operand(
                SyntaxTerm::Add(base, index),
                format,
            )?))
        }
        // A load through a historical address, or an element at an index
        // read there (`to + at(loop(0).head, i)`), can still belong to this
        // point. The parser refuses a pointer cast of such an operand, so
        // bind the pointer before casting it, preserving each read's point
        // and decoding.
        expression
            if format.pointee().is_some()
                && crate::surface::parser::cast_operand_reads_another_point(&expression) =>
        {
            synthesize_raw_pointer_view(expression, format)?
        }
        // An operand already converted to `format` reads at it; converting
        // again would only restate the cast.
        expression @ SyntaxTerm::CUnary {
            op: CUnaryOp::Cast(CastShape { target_type, .. }),
            ..
        } if target_type == format => expression,
        // The node the cast's printed text parses to. Its Surface operand is
        // authoritative: it keeps resource fields and scoped bindings.
        expression => crate::surface::lowering::click_cast_term(expression, format, false, false),
    })
}

/// A `uint32` order spelled as a comparison of `uint32` operands.
///
/// The kernel's 32-bit words carry no signedness, so each operand is spelled
/// so that it reads as `uint32`: constants and `uint32` locals keep their
/// direct spellings, and computed operands and signed locals receive an
/// explicit `uint32` cast; a state-relative operand is spelled in its state.
/// A written comparison of two `uint32` values is the `uint32` comparison,
/// whatever a named local holds, so the spelling lowers back to this order.
fn synthesize_unsigned_comparison(
    operator: ComparisonOperator,
    [left, right]: [MachineOperandView<'_>; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxProposition> {
    // The `uint32` local holding the operand, named directly: a signed local
    // can hold the same bits, and its name would make the comparison signed.
    let operand = |term: MachineOperandView<'_>| match term.word32_constant() {
        Some(bits) => Some(SyntaxTerm::ProgramExpression(
            crate::kernel::program_expression::uint32_literal(bits),
        )),
        None => names_holding_view(state.locals(), term)
            .find_map(|name| {
                if name.is_named("result")
                    || name == &crate::kernel::CONTRACT_RESULT
                    || !state.locals().get(name).is_some_and(|value| {
                        value.program_type() == crate::kernel::ProgramType::UInt32
                            && value
                                .native_payload()
                                .is_none_or(|native| matches!(native, ProgramValue::UInt32(_)))
                    })
                {
                    return None;
                }
                if name
                    .local_id()
                    .is_some_and(crate::kernel::LocalBindingId::is_temporary)
                {
                    synthesize_call_capture(state, name)
                } else {
                    Some(program_operand(ProgramExpression::Variable(
                        surface_local_name(name),
                    )))
                }
            })
            .or_else(|| {
                let expression = raise_operand_word(
                    Some(MachineIntegerType::UInt32),
                    term,
                    parameter_binding,
                    state,
                    bound_variables,
                )?;
                // A C cast around the entire conditional can read a
                // wrapping arithmetic arm at int32 before the outer cast.
                // Observe the word where the conditional selects it.
                if term.conditional_view().is_some_and(|(_, arms)| {
                    arms.iter().any(|arm| {
                        matches!(
                            arm.binary(),
                            Some((
                                MachineIntegerType::UInt32,
                                MachineBinaryOp::Add
                                    | MachineBinaryOp::Subtract
                                    | MachineBinaryOp::Multiply,
                                _
                            ))
                        )
                    })
                }) {
                    return Some(SyntaxTerm::Call {
                        name: "to_integer".into(),
                        arguments: vec![expression].into(),
                    });
                }
                // A state-relative operand is the uint32 word itself, spelled
                // in its state; a conversion would wrap its selected read.
                if matches!(expression, SyntaxTerm::At { .. } | SyntaxTerm::Old(_)) {
                    return Some(expression);
                }
                synthesize_uint32_operand(expression)
            }),
    };
    let mut left = operand(left)?;
    let mut right = operand(right)?;
    if is_integer_observation(&left) || is_integer_observation(&right) {
        for side in [&mut left, &mut right] {
            if !is_integer_observation(side) {
                *side = SyntaxTerm::Call {
                    name: "to_integer".into(),
                    arguments: vec![side.clone()].into(),
                };
            }
        }
    }
    Some(SyntaxProposition::Comparison {
        left,
        operator,
        right,
    })
}

/// A local's storage is spelled by the local, such as `&pool`.
fn synthesize_resource_local_address(
    address: &Address,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let locals = state.locals();
    let name = locals.name_for_slot(address)?;
    let object = ProgramExpression::Variable(surface_local_name(name));
    // A record's C binding can have a byte-array storage type. Only a
    // source array can use its name as a pointer to its first element.
    let array = locals.array_object_element_type(name).is_some()
        && (name
            .program_type()
            .is_some_and(|ty| ty.array_length().is_some())
            || locals.aggregate_layout(name).is_none());
    Some(SyntaxTerm::ProgramExpression(if array {
        object
    } else {
        ProgramExpression::AddressOf(Box::new(object))
    }))
}

fn synthesize_resource_thin_pointer_argument(
    address: &Address,
    address_is_provenance: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
    written_argument: impl FnOnce() -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    synthesize_resource_local_address(address, state).or_else(|| {
        match binder_addressed_pointer_at_address(
            address,
            || address_is_provenance,
            bound_variables,
        ) {
            Some(BinderAddressed::Own(binder)) => Some(SyntaxTerm::ProgramExpression(binder)),
            // The complete-value route can find an exact local, cast or read.
            // An address alone can select the wrong provenance in these cases.
            Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => written_argument(),
            None => synthesize_surface_pointer_expression(
                address,
                parameter_binding,
                state,
                bound_variables,
            ),
        }
    })
}

/// One argument of a declared resource, spelled by the value it carries.
fn synthesize_surface_resource_argument(
    argument: crate::kernel::ResourceFieldValue<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::ResourceFieldValue as A;
    match argument {
        A::Program(ProgramValue::Pointer(pointer)) if pointer.is_wide() => {
            synthesize_resource_local_address(pointer.address(), state)
                .or_else(|| slices::raise_slice(pointer, parameter_binding, state, bound_variables))
        }
        A::Program(ProgramValue::Pointer(pointer)) => {
            synthesize_resource_local_address(pointer.address(), state)
                .or_else(|| raise_whole_pointer(pointer, parameter_binding, state, bound_variables))
        }
        A::Program(ProgramValue::Bool(word)) => {
            synthesize_retained_bool(word, parameter_binding, state, bound_variables)
        }
        A::Program(ProgramValue::Parameter(term)) => {
            synthesize_surface_algebraic(term, parameter_binding, state, bound_variables)
        }
        A::Algebraic(term) => {
            synthesize_surface_algebraic(term, parameter_binding, state, bound_variables)
        }
        A::Integer(term) => synthesize_surface_integer(
            &term.clone().into(),
            parameter_binding,
            state,
            bound_variables,
        ),
        A::Program(
            value @ (ProgramValue::Int8(_)
            | ProgramValue::UInt8(_)
            | ProgramValue::Int16(_)
            | ProgramValue::UInt16(_)
            | ProgramValue::Int32(_)
            | ProgramValue::UInt32(_)
            | ProgramValue::Int64(_)
            | ProgramValue::UInt64(_)),
        ) => {
            let (_, word) = value.written_integer_operand()?;
            raise_written_word(word, parameter_binding, state, bound_variables)
        }
        _ => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                format!(
                    "resource argument: no route for a `{}` value",
                    debug_variant_path(&argument, 2)
                )
            });
            None
        }
    }
}

/// The variant path, up to `depth` variants deep, that a value's `Debug`
/// form opens with: `Program::Float32` for a float argument. It names the
/// kind a raise reason has no route for.
fn debug_variant_path(value: &impl std::fmt::Debug, depth: usize) -> String {
    let debug = format!("{value:?}");
    let mut path = Vec::new();
    for segment in debug.split('(').take(depth) {
        let name = segment
            .split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .next()
            .unwrap_or_default();
        if name.is_empty() {
            break;
        }
        path.push(name);
        if name.len() != segment.len() {
            break;
        }
    }
    path.join("::")
}

/// A call result already carries its native pointer type. When that type
/// supplies the range stride, use the saved pointer directly.
fn synthesize_saved_result_range_base(
    base: &SyntaxTerm,
    range: &MemoryRange,
) -> Option<SyntaxTerm> {
    let SyntaxTerm::RegionResult(region) = base else {
        return None;
    };
    if range.element_width() == 1 && range.carrier_has_known_bounds() {
        return None;
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let (base, width) = recorded_result_range_base(points.as_ref()?, region, range.base())?;
        (width == range.element_width()).then_some(base)
    })
}

/// Spell the exact scalar pointer a call returned at its exit.
fn recorded_result_range_base(
    points: &RecordedStates,
    region: &CodeRegionRef,
    address: &Address,
) -> Option<(SyntaxTerm, u32)> {
    let selector = ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: region.clone(),
        kind: ProgramPointKind::Exit,
    });
    points.get(&selector)?;
    let value = points
        .region_result_value_at(region, Some(&selector))
        .ok()?;
    let pointer = value.value().pointer()?;
    if pointer.address() != address
        || matches!(
            pointer.object_class(),
            Some(crate::kernel::effective_type::CAccessClass::Struct(_))
        )
    {
        return None;
    }
    // Keep the result's declared pointee. A complete datatype cell may
    // be wider than any scalar (e.g. 24 bytes for a Rust vector).
    let width = pointer.program_type().pointee_width()?;
    Some((
        SyntaxTerm::At {
            selector,
            expression: Box::new(SyntaxTerm::RegionResult(region.clone())),
        },
        width,
    ))
}

/// One argument of a declared resource, `index` of `arguments`, spelled from
/// its retained program value or its written argument, as lowering reads it
/// back. Composite, token and authority descriptors all raise arguments here.
fn synthesize_resource_argument(
    arguments: &crate::kernel::ResourceArguments,
    index: usize,
    name: &str,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let retained = arguments.retained_program_slot(index);
    if let Some(value) = retained
        && MachineIntegerType::from_program_type(value.program_type())
            .is_some_and(|format| format.bits() <= 64)
        && let Some(root) = value.producer_root()
        && let Some(argument) = raise_written_word(
            MachineOperandView::Shared(&root),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(argument);
    }
    if let Some(pointer) = retained.and_then(|value| value.value().pointer())
        && !pointer.is_wide()
        && let Some(binding) = exact_pointer_holder(pointer, state)
    {
        return Some(SyntaxTerm::ProgramExpression(binding));
    }
    // The null pointer constant has the resource parameter's pointer type.
    if arguments.pointer(index).is_some_and(|pointer| {
        pointer.program_type().is_thin_pointer()
            && pointer.is_null()
            && pointer.provenance() == pointer.address()
    }) {
        return Some(SyntaxTerm::IntegerLiteral("0".into()));
    }
    if let Some(pointer) = arguments.pointer(index)
        && let Some(result) = function_result_pointer_name(|result| {
            result.shared().same_source_payload(pointer.shared())
        })
    {
        return Some(result);
    }
    if let Some(member) = arguments
        .pointer(index)
        .and_then(|pointer| synthesize_resource_member_pointer(pointer, parameter_binding, state))
    {
        return Some(member);
    }
    let written_argument = || {
        arguments.get(index).and_then(|argument| {
            synthesize_surface_resource_argument(
                argument,
                parameter_binding,
                state,
                bound_variables,
            )
        })
    };
    let raised = if let Some((address, address_is_provenance)) =
        retained.and_then(|value| value.written_thin_pointer_address())
    {
        synthesize_resource_thin_pointer_argument(
            &address,
            address_is_provenance,
            parameter_binding,
            state,
            bound_variables,
            written_argument,
        )
    } else {
        written_argument()
    };
    if raised.is_none() {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!("resource `{name}`: argument {index} unspelled")
        });
    }
    raised
}

/// Sets the footprint entry an instance of one side of a `contains` is
/// spelled at, and restores the outer one on drop.
struct SynthesisFootprintEntryScope(Option<ProgramPointSelector>);

impl SynthesisFootprintEntryScope {
    fn enter(entry: Option<ProgramPointSelector>) -> Self {
        Self(SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| slot.replace(entry)))
    }
}

impl Drop for SynthesisFootprintEntryScope {
    fn drop(&mut self) {
        let outer = self.0.take();
        SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| *slot.borrow_mut() = outer);
    }
}

/// `at(R.entry, b)` for an instance in region `R`'s footprint. The recorded
/// entry names the same value even if call preparation rebuilt its storage.
fn spell_instance_at_footprint_entry(
    instance: &crate::kernel::ResourceInstance,
    selector: ProgramPointSelector,
) -> Option<ResourceSubject> {
    let identity = instance.identity();
    let name = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let held = points.get(&selector).is_some_and(|entry| {
            entry
                .resource_instance_at_path(identity, &[])
                .is_some_and(|held| held.is_same_value(instance) || held == instance)
        });
        if !held {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: the entry of the region whose footprint holds it does not hold it"
                    .to_string()
            });
            return None;
        }
        let name = points.scope_binder_at(&selector, identity).map(str::to_owned);
        if name.is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: no binder names it at the entry of the region whose footprint holds it"
                    .to_string()
            });
        }
        name
    })?;
    Some(ResourceSubject::At {
        selector,
        resource: Box::new(ResourceSubject::Instance {
            name,
            family: instance.name().to_owned(),
            identity,
            at: None,
        }),
    })
}

pub(super) fn synthesize_surface_resource_subject(
    resource: &Resource,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ResourceSubject> {
    let _frame = SurfaceSynthesisFrame::enter("resource")?;
    if let Resource::Star(pair) = resource {
        return Some(ResourceSubject::Star(
            Box::new(synthesize_surface_resource_subject(
                &pair.0,
                parameter_binding,
                state,
                bound_variables,
            )?),
            Box::new(synthesize_surface_resource_subject(
                &pair.1,
                parameter_binding,
                state,
                bound_variables,
            )?),
        ));
    }
    if matches!(resource, Resource::Emp) {
        return Some(ResourceSubject::Emp);
    }
    // A theorem's resource parameter is its written name, which lowering
    // reads back to the parameter at the same position.
    if let Resource::Parameter(variable) = resource {
        let name = bound_variables
            .get(variable)
            .and_then(|binder| binder.written());
        if name.is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource parameter: no written binder names it".to_string()
            });
        }
        let name = name?.to_owned();
        return Some(ResourceSubject::Parameter {
            name,
            index: usize::try_from(variable.0).ok()?,
        });
    }
    // A region's footprint is `R.footprint`, for the region whose recorded
    // entry and exit it runs between; lowering reads that region's footprint
    // back from the same records.
    if let Resource::Footprint(footprint) = resource {
        let region = SYNTHESIS_RECORDED_POINTS
            .with(|slot| slot.borrow().as_ref()?.footprint_region(footprint));
        if region.is_none() {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "footprint: no recorded region runs between its points".to_string()
            });
        }
        return Some(ResourceSubject::Footprint(region?));
    }
    if let Resource::Completion(handle) = resource {
        return Some(ResourceSubject::Declared {
            kind: crate::surface::ResourceKind::Completion,
            name: "completion".into(),
            arguments: vec![raise_written_word(
                handle.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?],
            parameter_types: vec![crate::languages::interface::InterfaceType::UInt64(
                crate::languages::c::target::LongRank::Long,
            )],
            whole_iterated: false,
        });
    }
    use crate::kernel::SpecMutexResourceKind;
    if let Some((kind, identity)) = match resource {
        Resource::MutexGuard(identity) => Some((SpecMutexResourceKind::Guard, identity)),
        Resource::MutexLive(identity) => Some((SpecMutexResourceKind::Live, identity)),
        _ => None,
    } {
        let mutex = identity.mutex();
        let names_resource = |state: &ExecutionState| {
            kind.resource_at(state, mutex)
                .is_some_and(|fact| fact.resource() == resource)
        };
        let raise = |state: &ExecutionState| {
            Some(ResourceSubject::Declared {
                kind: crate::surface::ResourceKind::Token,
                name: kind.name().into(),
                arguments: vec![synthesize_surface_pointer_expression(
                    mutex,
                    parameter_binding,
                    state,
                    bound_variables,
                )?],
                parameter_types: Vec::new(),
                whole_iterated: false,
            })
        };
        if names_resource(state) {
            return raise(state);
        }
        let footprint_entry = SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| slot.borrow().clone());
        if let Some(selector) = footprint_entry
            && let Some(subject) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let entry = points.as_ref()?.get(&selector)?;
                names_resource(entry).then(|| raise(entry)).flatten()
            })
        {
            return Some(ResourceSubject::At {
                selector,
                resource: Box::new(subject),
            });
        }
        if let Some(subject) = SYNTHESIS_ENTRY_STATE.with(|slot| {
            let entry = slot.borrow();
            let entry = entry.as_ref()?;
            names_resource(entry).then(|| raise(entry)).flatten()
        }) {
            return Some(ResourceSubject::At {
                selector: ProgramPointSelector::from(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                resource: Box::new(subject),
            });
        }
        // A lock can be released and acquired again at the same address.
        // For a historical descriptor, check the epoch as well as the address.
        if let Some(subject) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let points = slot.borrow();
            points
                .as_ref()?
                .iter_newest_first()
                .find_map(|(selector, recorded)| {
                    crate::instrumentation::record_deterministic_work(1);
                    if !names_resource(recorded) {
                        return None;
                    }
                    Some(ResourceSubject::At {
                        selector: selector.clone(),
                        resource: Box::new(raise(recorded)?),
                    })
                })
        }) {
            return Some(subject);
        }
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            let identity = match kind {
                SpecMutexResourceKind::Guard => "acquisition",
                SpecMutexResourceKind::Live => "initialization",
            };
            format!("{}: no recorded state spells this {identity}", kind.name())
        });
        return None;
    }
    // A declared composite or token is its name applied to its arguments,
    // `list(node)` or `slot(&pool, p)`, which lowering reads back to the
    // same resource.
    if let Resource::Composite { name, arguments } | Resource::Token { name, arguments } = resource
    {
        // A resource described in another state is spelled `at(P, R)`, for
        // the point `P` that recorded the state.
        if let Some(moment) = arguments.moment()
            && !resource.names_resource_of(&state.description())
        {
            let raise_at = |selector: ProgramPointSelector, recorded: &ExecutionState| {
                Some(ResourceSubject::At {
                    selector,
                    resource: Box::new(synthesize_surface_resource_subject(
                        resource,
                        parameter_binding,
                        recorded,
                        bound_variables,
                    )?),
                })
            };
            // The region may consume a result of an earlier call in the
            // same statement. Function entry can have the same memory
            // without the result that is in scope at the region's entry.
            if let Some(selector) = SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| slot.borrow().clone())
                && let Some(raised) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                    let points = slot.borrow();
                    crate::instrumentation::record_deterministic_work(1);
                    let entry = points.as_ref()?.get(&selector)?;
                    resource
                        .names_resource_of(&entry.description())
                        .then(|| raise_at(selector, entry))
                })
            {
                return raised;
            }
            let entry = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone());
            if let Some(entry) = entry.filter(|entry| moment.is_of(entry)) {
                return raise_at(
                    ProgramPointSelector::from(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                    &entry,
                );
            }
            let recorded = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                slot.borrow()
                    .as_ref()?
                    .point_describing(moment)
                    .map(|(selector, recorded)| (selector.clone(), recorded.clone()))
            });
            let Some((selector, recorded)) = recorded else {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    format!("{name}: no recorded state is the one it is described in")
                });
                return None;
            };
            return raise_at(selector, &recorded);
        }
        let kind = if matches!(resource, Resource::Composite { .. }) {
            crate::surface::ResourceKind::Composite
        } else {
            crate::surface::ResourceKind::Token
        };
        let arguments = (0..arguments.len())
            .map(|index| {
                synthesize_resource_argument(
                    arguments,
                    index,
                    name,
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })
            .collect::<Option<Vec<_>>>()?;
        return Some(ResourceSubject::Declared {
            kind,
            name: name.clone(),
            arguments,
            parameter_types: Vec::new(),
            whole_iterated: false,
        });
    }
    // Population authority is `authority(R(anchor))`, or
    // `authority(R(anchor, _, ...))` for its population arity, which lowering
    // builds back through `ResourceDescription::population_authority`.
    if let Resource::PopulationAuthority(description) = resource {
        let anchor = synthesize_resource_argument(
            description.arguments(),
            0,
            description.family(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        let arity = description.population_arity().unwrap_or(1);
        let arguments = std::iter::once(anchor)
            .chain(std::iter::repeat_n(
                SyntaxTerm::ResourceWildcard,
                arity.saturating_sub(1),
            ))
            .collect();
        return Some(ResourceSubject::Authority(Box::new(
            crate::surface::ResourceClause::Declared {
                // The checked schema declaration expansion would attach,
                // as the descriptor retains it.
                type_schema: Some(description.schema().clone()),
                resource_type_arguments: Vec::new(),
                resource_arguments: Vec::new(),
                access: crate::surface::ResourceAccessMode::Own,
                kind: crate::surface::ResourceKind::Token,
                name: description.family().to_string(),
                arguments,
                parameter_types: Vec::new(),
            },
        )));
    }
    // A bound instance is its binder: `b` for `owns b: box(child)`, `r` for
    // `let { rest: r } = unfold(t)`, as the path's proof scope binds it (the
    // newest binding of a name; a rebound name no longer names its earlier
    // instance). A bare binder names the instance the state holds under that identity,
    // so it spells this instance only while the state holds this one: a
    // consumed, produced or remade instance is another value of the binder.
    // Such an instance is spelled `at(P, b)`, with `P` the point its mint
    // recorded on it, when the state named there holds this very instance.
    if let Resource::Instance(instance) = resource
        && let Some(moment) = resource.moment()
    {
        let identity = instance.identity();
        // The instance a state holds that this describes, with its storage.
        let held_in = |state: &ExecutionState| {
            let held = state.resource_instance_at_path(identity, &[])?;
            let plain = resource.held_in(&state.description());
            (plain == Resource::Instance(held.clone())).then(|| Resource::Instance(held.clone()))
        };
        if let Some(held) = held_in(state) {
            return synthesize_surface_resource_subject(
                &held,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        let entry = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone());
        let recorded = entry
            .filter(|entry| moment.is_of(entry))
            .map(|entry| {
                (
                    ProgramPointSelector::from(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                    entry,
                )
            })
            .or_else(|| {
                SYNTHESIS_RECORDED_POINTS.with(|slot| {
                    slot.borrow()
                        .as_ref()?
                        .point_describing(moment)
                        .map(|(selector, recorded)| (selector.clone(), recorded.clone()))
                })
            });
        let named = recorded.and_then(|(selector, recorded)| {
            let held = held_in(&recorded)?;
            Some((selector, recorded, held))
        });
        // One opened where the point was reached is held at the point's oldest
        // name; a later name can record the state with it open.
        let named = named.or_else(|| {
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let (selector, recorded) = points.as_ref()?.first_point_describing(moment)?;
                Some((selector.clone(), recorded.clone(), held_in(recorded)?))
            })
        });
        if let Some((selector, recorded, held)) = named {
            return Some(ResourceSubject::At {
                selector,
                resource: Box::new(synthesize_surface_resource_subject(
                    &held,
                    parameter_binding,
                    &recorded,
                    bound_variables,
                )?),
            });
        }
        // Points between which only the proof moved share one memory, and the
        // one above can precede the instance. The instance records where it was
        // made, which names the state when it is described in that one.
        let made = synthesize_surface_resource_subject(
            &resource.undescribed(),
            parameter_binding,
            state,
            bound_variables,
        );
        if let Some(ResourceSubject::At { selector, .. }) = &made
            && SYNTHESIS_RECORDED_POINTS.with(|slot| {
                slot.borrow()
                    .as_ref()
                    .and_then(|points| points.get(selector))
                    .is_some_and(|recorded| resource.names_resource_of(&recorded.description()))
            })
        {
            return made;
        }
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            "resource instance: no recorded state is the one it is described in".to_string()
        });
        return None;
    }
    if let Resource::Instance(instance) = resource {
        let identity = instance.identity();
        let recorded_proof_resource = || {
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let points = points.as_ref()?;
                if let Some((selector, name)) = points.proof_resource_point(instance) {
                    return Some(ResourceSubject::At {
                        selector: selector.clone(),
                        resource: Box::new(ResourceSubject::Instance {
                            name: name.to_owned(),
                            family: instance.name().to_owned(),
                            identity,
                            at: None,
                        }),
                    });
                }
                // Consecutive tactic hand-backs can have no intervening program point.
                let mint = instance.introduction()?.mint_id?;
                let (depth, name, earlier) = points.scope_names().shadowed_by_mint(mint)?;
                earlier
                    .is_same_value(instance)
                    .then(|| ResourceSubject::Shadowed {
                        depth,
                        name: name.to_owned(),
                    })
            })
        };
        let entry_mint = instance.introduction().is_some_and(|introduced| {
            matches!(
                introduced.minted_by,
                crate::kernel::model_fields::ModelMint::ContractEntry { .. }
            )
        });
        let spelling = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let points = slot.borrow();
            let points = points.as_ref()?;
            if let Some(name) = points.scope_names().name_of(identity) {
                return Some((name.to_owned(), false));
            }
            if entry_mint {
                let call = points
                    .unnamed_entry_resource_calls
                    .as_ref()?
                    .get(&identity)?;
                return Some((call.clone(), true));
            }
            None
        });
        let Some((name, by_entry_call)) = spelling else {
            if let Some(subject) = recorded_proof_resource() {
                return Some(subject);
            }
            // One no binder names is spelled by the call that handed it
            // back: as it is now, else as that call left it.
            if let Some((region, name)) = handed_back_by_call(instance) {
                let subject = ResourceSubject::RegionResource { region, name };
                if state
                    .resource_instance_at_path(identity, &[])
                    .is_some_and(|held| held.is_same_value(instance))
                {
                    return Some(subject);
                }
                let left_at = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                    let points = slot.borrow();
                    let (selector, left) = points
                        .as_ref()?
                        .minted_point(instance.introduction()?.mint_id?)?;
                    left.resource_instance_at_path(identity, &[])
                        .is_some_and(|held| held.is_same_value(instance))
                        .then_some(selector)
                });
                if let Some(selector) = left_at {
                    return Some(ResourceSubject::At {
                        selector,
                        resource: Box::new(subject),
                    });
                }
            }
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: no binder in the proof scope names it".to_string()
            });
            return None;
        };
        let current = ResourceSubject::Instance {
            name,
            family: instance.name().to_owned(),
            identity,
            at: None,
        };
        if !by_entry_call
            && state
                .resource_instance_at_path(identity, &[])
                .is_some_and(|held| held.is_same_value(instance))
        {
            return Some(current);
        }
        // The contract's own entry instance is spelled at the function's
        // entry, where the entry state holds it.
        if entry_mint {
            let held_at_entry = SYNTHESIS_ENTRY_STATE.with(|slot| {
                slot.borrow().as_ref().is_some_and(|entry| {
                    entry
                        .resource_instance_at_path(identity, &[])
                        .is_some_and(|held| held.is_same_value(instance))
                })
            });
            if !held_at_entry {
                crate::surface::proof::raise_lower_audit::note_reason(|| {
                    "resource instance: the contract entry it was minted at does not hold it"
                        .to_string()
                });
                return None;
            }
            return Some(ResourceSubject::At {
                selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                    region: CodeRegionRef::Function,
                    kind: ProgramPointKind::Entry,
                }),
                resource: Box::new(current),
            });
        }
        if instance.introduction().is_none() {
            // An instance the region whose footprint holds it consumed or
            // changed is spelled at that region's entry, by the binder that
            // named it there, when the entry state holds this very instance.
            if let Some(selector) = SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| slot.borrow().clone())
                && let Some(subject) = spell_instance_at_footprint_entry(instance, selector)
            {
                return Some(subject);
            }
            if let Some(subject) = recorded_proof_resource() {
                return Some(subject);
            }
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "resource instance: its binder names another instance here, and no recorded point names this one".to_string()
            });
            return None;
        }
        // A proof tactic can produce an instance immediately before the
        // region whose footprint includes it. That region's entry already
        // names the exact instance.
        if instance
            .introduction()
            .is_some_and(|mint| mint.minted_by.proof_step_callee().is_some())
            && let Some(entry) = SYNTHESIS_FOOTPRINT_ENTRY.with(|slot| slot.borrow().clone())
            && let Some(subject) = spell_instance_at_footprint_entry(instance, entry)
        {
            return Some(subject);
        }
        if let Some(subject) = recorded_proof_resource() {
            return Some(subject);
        }
        let selector = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let points = slot.borrow();
            let points = points.as_ref()?;
            let introduced = instance.introduction()?;
            let Some((selector, at_point)) = points.mint_point(identity, introduced) else {
                // The proof step's value needs a later recorded state where
                // a binder still holds it.
                if let Some(callee) = introduced.minted_by.proof_step_callee() {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "resource instance: minted by a proof step (`{callee}`), with no recorded state naming it"
                        )
                    });
                } else {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        "resource instance: no recorded transition or point names its mint"
                            .to_string()
                    });
                }
                return None;
            };
            match crate::surface::point_instance(at_point, Some(state), identity.into()) {
                Ok(read) if read.is_same_value(instance) => Some(selector),
                Ok(_) => {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "resource instance: `at({}, ...)`, where its mint is named, reads another value of its binder",
                            crate::surface::diagnostics::describe_program_point_selector(&selector)
                        )
                    });
                    None
                }
                Err(_) => {
                    crate::surface::proof::raise_lower_audit::note_reason(|| {
                        format!(
                            "resource instance: `at({}, ...)`, where its mint is named, reads no instance of its binder",
                            crate::surface::diagnostics::describe_program_point_selector(&selector)
                        )
                    });
                    None
                }
            }
        });
        let selector = selector?;
        return Some(ResourceSubject::At {
            selector,
            resource: Box::new(current),
        });
    }
    let Resource::Memory(range) = resource else {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!(
                "resource: no Surface route for a `{}` resource",
                debug_variant_path(resource, 1)
            )
        });
        return None;
    };
    let unspelled = |what: &str| {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            format!("memory range: {what} unspelled")
        });
    };
    // A scalar's storage is its address, not its current value or the zero
    // offset within its block. The slot index supplies the exact local name.
    // An object's own spelling (a prepared parameter object, a materialized
    // result, a local's slot) lowers to the object's address, which carries
    // its allocation; a pointer the router names carries what a pointer at
    // that address carries.
    // A range whose carrier is a member array was formed through that
    // member: it is spelled as the parser spells the member, which lowers
    // back to the same subobject, rather than from the owner's address.
    if let Some(subject) =
        synthesize_member_array_range(range, parameter_binding, state, bound_variables)
    {
        return Some(subject);
    }
    if let Some(field) = synthesize_value_field_range(range, parameter_binding, state) {
        return Some(ResourceSubject::Memory(field));
    }
    if let Some(field) =
        synthesize_symbolic_field_slot(range, parameter_binding, state, bound_variables)
    {
        return Some(ResourceSubject::Memory(field));
    }
    if let Some(field) = synthesize_record_field_slot(range, parameter_binding, state) {
        return Some(ResourceSubject::Memory(field));
    }
    if let Some(subject) = prepared_parameter_memory(range) {
        return Some(subject);
    }
    if !range.has_wide_bounds() {
        let [start, end] = range.stored_bounds().map(|bound| bound.operand_view());
        let width = range.element_width();
        if let Some(base) = function_result_pointer_name(|result| {
            result.program_type().pointee_width() == Some(width)
                && range.matches_int32_range_at(result)
        }) {
            return Some(ResourceSubject::SavedMemory {
                base,
                start: raise_operand_word(
                    Some(range.kind().machine_format()),
                    start,
                    parameter_binding,
                    state,
                    bound_variables,
                )?,
                end: Some(raise_operand_word(
                    Some(range.kind().machine_format()),
                    end,
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
            });
        }
    }
    let member_base = synthesize_named_member_range_base(range, parameter_binding, state);
    let mut base_names_object = true;
    let surface_base = if let Some(object) = prepared_parameter_object(range.base()) {
        object
    } else if is_materialized_address(range.base()) {
        let Some(base) = synthesize_materialized_result(range.base()) else {
            unspelled("materialized result base");
            return None;
        };
        // An aggregate result is materialized in byte storage. The
        // declaration supplies its element type when naming that object.
        if let AddressBase::AutomaticLocal { binding, .. } = &range.base().base
            && let Some(name) = binding.struct_name()
            && matches!(range.base().offset.view(), OffsetView::Constant(0))
            && SYNTHESIS_STRUCT_OWNERS.with(|slot| {
                let owners = slot.borrow();
                let owners = owners.as_ref()?;
                owners
                    .structs
                    .get(name)
                    .or_else(|| owners.prepared_record_layouts.get(name))
                    .and_then(|layout| layout.size().bytes())
            }) == Some(range.element_width())
            && matches!(base, SyntaxTerm::RegionResult(_))
        {
            SyntaxTerm::CUnary {
                operand: Box::new(base),
                op: CUnaryOp::Cast(CastShape::new(
                    ProgramType::struct_type(name).ptr(),
                    crate::kernel::IntegerCastMode::Standard,
                )),
            }
        } else {
            base
        }
    } else if let Some(object) = synthesize_resource_local_address(range.base(), state) {
        object
    } else if let Some(pointer) = member_base.as_ref() {
        base_names_object = false;
        pointer.clone()
    } else {
        let Some(base) = synthesize_surface_pointer_expression(
            range.base(),
            parameter_binding,
            state,
            bound_variables,
        ) else {
            unspelled("base");
            return None;
        };
        base_names_object = false;
        base
    };
    // The return slot can be named before construction, even at a
    // recorded point where the result value has no binding yet.
    let surface_base = match surface_base {
        SyntaxTerm::ProgramExpression(
            base @ ProgramExpression::Variable(crate::kernel::BindingName::ContractResult),
        ) if matches!(range.base().base, AddressBase::ExternalObject(_)) => {
            program_operand(ProgramExpression::AddressOf(Box::new(base)))
        }
        base => base,
    };
    let mut surface_base = surface_base;
    let stepped = (!base_names_object && !range.carrier_has_known_bounds())
        .then(|| keep_view_of_byte_steps(&mut surface_base, parameter_binding, state))
        .flatten();
    let cast = |base: SyntaxTerm, to: ProgramType| {
        let cast = synthesize_observation_operand(base, to);
        if cast.is_none() {
            unspelled(&format!("base cast to {to:?}"));
        }
        cast
    };
    // One element whose index only a recorded point names is written
    // `p[at(L, i)]`, which the parser reads as a saved-memory subject over
    // the parameter at its own element width.
    if let SyntaxTerm::Add(element_base, index) = &surface_base
        && contract_expression_to_program_expression(index).is_none()
        && !range.has_wide_bounds()
        && range.start_operand().word32_constant() == Some(0)
        && range.end_operand().word32_constant() == Some(1)
        && parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
            .any(|(parameter, argument)| {
                matches!(element_base.as_ref(), SyntaxTerm::ProgramExpression(name)
                    if *name == parameter_pointer_name(parameter, argument))
                    && parameter
                        .interface_type()
                        .pointee_type()
                        .map(|pointee| pointee.to_kernel_type().byte_width())
                        == Some(range.element_width())
            })
    {
        return Some(ResourceSubject::SavedMemory {
            base: (**element_base).clone(),
            start: (**index).clone(),
            end: None,
        });
    }
    let surface_base =
        if let Some(saved_result) = synthesize_saved_result_range_base(&surface_base, range) {
            saved_result
        } else if member_base.as_ref() == Some(&surface_base) {
            // The member spelling already preserves the carrier and stride.
            surface_base
        } else {
            // A range counts its retained element width, which need not be the
            // pointee width of the name (for example, a struct field's backing),
            // so its scalar coordinates are spelled at that width. The cast
            // never changes the pointer's carrier (C11 6.3.2.3p7 keeps the
            // value), except a conversion to a character pointer, which forms
            // the byte view of the whole allocation. A range that carries its
            // allocation where its base's own pointer would not is spelled
            // through that byte view. Other byte ranges keep the view their
            // base already carries. This also keeps `sizeof(T)` in byte
            // coordinates when the base's C declaration steps by an
            // element.
            let abstract_object = range.wide_bound_operands().is_some_and(|(start, end)| {
                start.uint64_constant() == Some(0)
                    && crate::kernel::TypeParameterName::of_size_operand(end).is_some()
            });
            let element_pointer = match range.element_width() {
                1 => Some(ProgramType::UInt8.ptr()),
                _ if abstract_object => None,
                2 => Some(ProgramType::UInt16.ptr()),
                4 => Some(ProgramType::Int32.ptr()),
                8 => record_pointer_run(range, parameter_binding, state)
                    .or(Some(ProgramType::UInt64.ptr())),
                _ => None,
            };
            match element_pointer {
                None => surface_base,
                Some(element_pointer)
                    if range.carrier_has_known_bounds()
                        && !base_names_object
                        && !range.base_pointer_carries_allocation() =>
                {
                    let bytes =
                        synthesize_allocation_byte_view(surface_base, ProgramType::UInt8.ptr())?;
                    if element_pointer == ProgramType::UInt8.ptr() {
                        bytes
                    } else {
                        cast(bytes, element_pointer)?
                    }
                }
                // Keep the allocation view when the base already has it.
                Some(ProgramType::Pointer(interned!(ProgramType::UInt8)))
                    if range.carrier_has_known_bounds() =>
                {
                    cast(
                        cast(surface_base, ProgramType::Void.ptr())?,
                        ProgramType::UInt8.ptr(),
                    )?
                }
                // A character pointer already counts bytes. Retype any other
                // base through Click's untyped `Pointer` to keep its view.
                Some(ProgramType::Pointer(interned!(ProgramType::UInt8))) => {
                    if spelled_declared_type(&surface_base, parameter_binding, state)
                        .is_some_and(ProgramType::is_character_pointer)
                    {
                        surface_base
                    } else {
                        cast(
                            cast(surface_base, ProgramType::Opaque.ptr())?,
                            ProgramType::UInt8.ptr(),
                        )?
                    }
                }
                // Keep a reference's own pointer type so a one-cell
                // range prints as the referenced place.
                Some(_)
                    if range.single_element_width().is_some()
                        && matches!(&surface_base,
                            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name))
                                if name.reference_referent().is_some()
                        )
                        && spelled_declared_type(&surface_base, parameter_binding, state)
                            .and_then(ProgramType::pointee_type)
                            .is_some_and(|ty| ty.byte_width() == range.element_width()) =>
                {
                    surface_base
                }
                Some(element_pointer) => cast(surface_base, element_pointer)?,
            }
        };
    // A range reads its bounds in its own index kind: int32, or uint64 for a
    // wide range. A point-named word read carries only the bits, and a bound
    // such as a generic `sizeof(T)` carries no format of its own, so the
    // range supplies the interpretation.
    let wide = range.has_wide_bounds();
    let raise_bound = |bound: MachineOperandView<'_>| {
        if wide
            && let Some((point, cell, crate::kernel::LoadKind::Bits64)) = bound.written_read_parts()
            && point.read_version_id().is_some()
        {
            return synthesize_typed_word_read(
                point,
                cell,
                ProgramType::UInt64,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        raise_operand_word(
            Some(range.kind().machine_format()),
            bound,
            parameter_binding,
            state,
            bound_variables,
        )
    };
    let (range_start, range_end) = range.retained_bounds();
    let (
        crate::kernel::MachineOperandView::Shared(start_term),
        crate::kernel::MachineOperandView::Shared(end_term),
    ) = (range_start.operand_view(), range_end.operand_view());
    let Some(surface_start) = raise_bound(range_start.operand_view()) else {
        unspelled("start bound");
        return None;
    };
    let Some(surface_end) = raise_bound(range_end.operand_view()) else {
        unspelled("end bound");
        return None;
    };
    let (Some(semantic_base), Some(start), Some(end)) = (
        contract_expression_to_program_expression(&surface_base),
        contract_expression_to_program_expression(&surface_start),
        contract_expression_to_program_expression(&surface_end),
    ) else {
        return Some(ResourceSubject::SavedMemory {
            base: surface_base,
            start: surface_start,
            end: Some(surface_end),
        });
    };
    let width = range.element_width();
    // Bytes stepped from `struct p *a` to a whole element, `a[i]` at a wide
    // index, are a range of `struct p` again.
    if !matches!(width, 1 | 2 | 4 | 8)
        && let Some(name) = &stepped
        && let Some(record) = name.struct_name()
        && let Some(layout) = with_named_pointee_layout(name, parameter_binding, Clone::clone)
        && layout.size().bytes() == Some(width)
    {
        let shape = CastShape::new(
            ProgramType::struct_type(record).ptr(),
            crate::kernel::IntegerCastMode::Standard,
        );
        let base = SyntaxTerm::CUnary {
            operand: Box::new(surface_base),
            op: CUnaryOp::Cast(shape),
        };
        return Some(ResourceSubject::Memory(ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: contract_expression_to_program_expression(&base)?,
            start,
            end,
            surface: ContractSegmentSurface::RecordRange {
                base,
                start: surface_start,
                end: surface_end,
                layout: std::sync::Arc::new(RecordRangeLayout { layout }),
            },
        }));
    }
    // A non-scalar stride needs the declaration used by the range. In
    // particular, naming the address of a cast parameter alone (a worker's
    // void * argument, for example) would drop the record type and stride.
    let owner = if !wide && !matches!(width, 1 | 2 | 4 | 8) {
        // `m` for an `int *m` cannot name `struct s` elements. Another
        // pointer to the same address, `struct s *p = (void *)m`, does.
        let other_stride = || {
            let mut displaced = &semantic_base;
            while let ProgramExpression::Add(pointer, _) = displaced {
                displaced = pointer.as_ref();
            }
            let displaced = SyntaxTerm::ProgramExpression(displaced.clone());
            spelled_declared_type(&displaced, parameter_binding, state)
                .and_then(ProgramType::pointee_type)
                .is_some_and(|pointee| {
                    !matches!(pointee, ProgramType::Void | ProgramType::Opaque)
                        && pointee.byte_width() != width
                })
        };
        let mut other_name = None;
        range_struct_owners(parameter_binding, state)
            .into_iter()
            .find_map(|owner| {
                let names_range = owner.layout.size().bytes() == Some(width)
                    && crate::kernel::MemoryRange::from_pointer_value(
                        &owner.pointer,
                        start_term,
                        end_term,
                        width,
                    ) == *range;
                if !names_range {
                    return None;
                }
                let names_base = owner.base == semantic_base
                    || matches!(&owner.base, ProgramExpression::Cast { expression, .. }
                    if **expression == semantic_base);
                if names_base {
                    return Some(owner);
                }
                other_name.get_or_insert(owner);
                None
            })
            .or_else(|| other_name.filter(|_| other_stride()))
    } else {
        None
    };
    let (semantic_base, surface_base, layout) = match owner {
        Some(owner) => {
            let surface = if owner.base == semantic_base {
                surface_base
            } else {
                SyntaxTerm::ProgramExpression(owner.base.clone())
            };
            (
                owner.base,
                surface,
                Some(std::sync::Arc::new(RecordRangeLayout {
                    layout: owner.layout,
                })),
            )
        }
        None => (semantic_base, surface_base, None),
    };
    Some(
        ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: semantic_base,
            start,
            end,
            surface: match layout {
                Some(layout) => ContractSegmentSurface::RecordRange {
                    base: surface_base,
                    start: surface_start,
                    end: surface_end,
                    layout,
                },
                None => ContractSegmentSurface::Range {
                    base: surface_base,
                    start: surface_start,
                    end: surface_end,
                },
            },
        }
        .into_observed_memory(),
    )
}

/// Where `base` steps the bytes of a named object pointer,
/// `(a as (uint8 *)) + k`, steps them through Click's untyped pointer
/// instead, `((a as Pointer) as (uint8 *)) + k`: the first is the byte view
/// of `a`'s whole allocation, and the second keeps the array object `a`
/// points into. Returns the name stepped. This follows the written spine to
/// that one name.
fn keep_view_of_byte_steps(
    base: &mut SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<crate::kernel::BindingName> {
    let byte_pointer = ProgramType::UInt8.ptr();
    let kept_name = |source: &ProgramExpression| {
        let ProgramExpression::Variable(name) = source else {
            return None;
        };
        let source = SyntaxTerm::ProgramExpression(source.clone());
        spelled_pointer_type(&source, parameter_binding, state)
            .ty
            .filter(|ty| {
                ty.is_thin_pointer()
                    && !ty.is_character_pointer()
                    && *ty != ProgramType::Opaque.ptr()
            })
            .map(|_| name.clone())
    };
    let mut term = base;
    let mut expression = loop {
        crate::instrumentation::record_deterministic_work(1);
        term = match term {
            SyntaxTerm::Add(pointer, _) => pointer,
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::PointerOffsetBytes(_),
            } => operand,
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Cast(shape),
            } if shape.target_type == byte_pointer => {
                let name = kept_name(&contract_expression_to_program_expression(operand)?)?;
                **operand =
                    synthesize_observation_operand((**operand).clone(), ProgramType::Opaque.ptr())?;
                return Some(name);
            }
            SyntaxTerm::ProgramExpression(expression) => break expression,
            _ => return None,
        };
    };
    loop {
        crate::instrumentation::record_deterministic_work(1);
        expression = match expression {
            ProgramExpression::Add(pointer, _)
            | ProgramExpression::PointerOffsetBytes { pointer, .. } => pointer,
            ProgramExpression::Cast {
                expression: source,
                target_type,
                ..
            } if *target_type == byte_pointer => {
                let name = kept_name(source)?;
                **source = crate::kernel::program_expression::cast(
                    (**source).clone(),
                    ProgramType::Opaque.ptr(),
                );
                return Some(name);
            }
            _ => return None,
        };
    }
}

fn with_named_pointee_layout<T>(
    name: &crate::kernel::BindingName,
    parameter_binding: ParameterBinding<'_>,
    project: impl Fn(&crate::languages::interface::RecordLayout) -> T,
) -> Option<T> {
    SYNTHESIS_STRUCT_OWNERS
        .with(|slot| {
            let slot = slot.borrow();
            let owners = slot.as_ref()?;
            name.struct_name()
                .and_then(|tag| owners.structs.get(tag))
                .or_else(|| owners.locals.get(name))
                .map(&project)
        })
        .or_else(|| {
            let parameter = parameter_binding
                .parameters
                .get(parameter_binding.index?.position(name.source_name())?)?;
            if !parameter.matches_binding(name) {
                return None;
            }
            parameter.pointee_struct_layout().map(project)
        })
}

/// A merged span of adjacent links still has a pointer element type when
/// the declaration covers the entire span with that one type. Mixed fields
/// have no such element type. The memory range keeps its original bounds.
fn record_pointer_run(
    range: &MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    let width = range.element_width();
    let (first, last) = (range.constant_start()?, range.constant_end()?);
    if first >= last {
        return None;
    }
    let lo = first.checked_mul(width)?;
    let hi = last.checked_mul(width)?;
    state
        .locals()
        .pointer_objects_at(range.base())
        .find_map(|(name, _)| {
            crate::instrumentation::record_deterministic_work(1);
            with_named_pointee_layout(name, parameter_binding, |layout| {
                if hi > layout.size().bytes()? || layout.record_type()?.union_name().is_some() {
                    return None;
                }
                let mut ty = None;
                let mut fields = layout.fields_from_byte_offset(lo);
                for index in first..last {
                    let (_, field) = fields.next()?;
                    let cell = field.interface_type().to_kernel_type();
                    if !cell.is_thin_pointer()
                        || cell.is_function_pointer()
                        || field.byte_width() != width
                        || field.offset().bytes()? != index * width
                        || ty.is_some_and(|prev| prev != cell)
                    {
                        return None;
                    }
                    ty = Some(cell);
                }
                ty.map(ProgramType::ptr)
            })?
        })
}

fn symbolic_record_field(
    layout: crate::kernel::SymbolicLayoutName,
    field: &str,
) -> Option<crate::languages::interface::RecordField> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners.as_ref()?;
        owners
            .structs
            .get(layout.name())
            .or_else(|| owners.prepared_record_layouts.get(layout.name()))
            .filter(|record| record.symbolic_layout() == Some(layout))?
            .field(field)
            .cloned()
    })
}

/// A whole field of a symbolic record is named by its owner and declared
/// field index. Neither a byte offset nor a concrete size is needed.
fn synthesize_symbolic_field_slot(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ContractSegment> {
    let (object, layout, index) = range.whole_symbolic_field()?;
    let name = layout.field_name(index);
    let field = symbolic_record_field(layout, name)?;
    let ty = field.interface_type().to_kernel_type();
    let abstract_size = matches!(ty, ProgramType::Parameter(p) if p.has_abstract_size());
    if field.offset().bytes().is_some()
        || ty.is_aggregate()
        || field.array_shape().is_some()
        || range.has_wide_bounds() != abstract_size
        || (!abstract_size && ty.byte_width() != range.element_width())
    {
        return None;
    }
    let base =
        synthesize_surface_pointer_expression(&object, parameter_binding, state, bound_variables)?;
    let lowered = contract_expression_to_program_expression(&base)?;
    Some(crate::surface::parser::symbolic_field_segment(
        lowered, base, name, &field,
    ))
}

/// Spell a field slot that includes padding before the next member in the
/// coordinates of its struct. A byte view can select another carrier.
fn synthesize_record_field_slot(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ContractSegment> {
    if range.has_wide_bounds() {
        return None;
    }
    let [start, end] = range.stored_bounds().map(|bound| bound.operand_view());
    let width = range.element_width();
    let first = start.word32_constant()?.checked_mul(width)?;
    let last = end.word32_constant()?.checked_mul(width)?;
    if first >= last || width == 0 {
        return None;
    }
    state
        .locals()
        .pointer_objects_at(range.base())
        .find_map(|(name, pointer)| {
            crate::instrumentation::record_deterministic_work(1);
            if !can_name_pointer_local(name) || !range.matches_int32_range_at(pointer) {
                return None;
            }
            with_named_pointee_layout(name, parameter_binding, |layout| {
                layout.size().bytes()?;
                let mut fields = layout.fields_from_byte_offset(first);
                let (member, field) = fields.next()?;
                let ty = field.interface_type().to_kernel_type();
                if field.offset().bytes()? != first
                    || ty.is_aggregate()
                    || last - first <= field.byte_width()
                    || width != ty.byte_width()
                {
                    return None;
                }
                let (_, next) = fields
                    .find(|(_, other)| other.offset().bytes().is_some_and(|at| at > first))?;
                (next.offset().bytes()? == last).then(|| ContractSegment {
                    element_type: None,
                    uninitialized: false,
                    state: ContractSegmentState::Current,
                    base: ProgramExpression::Variable(surface_local_name(name)),
                    start: ProgramExpression::value(int32(first / width)),
                    end: ProgramExpression::value(int32(last / width)),
                    surface: ContractSegmentSurface::Field {
                        base: None,
                        name: member.to_owned(),
                        ty: Some(ty),
                    },
                })
            })?
        })
}

/// Spell the cell of a struct field that holds a datatype value by the
/// field, `memory((&p.f)[0..1])`. No scalar pointer type steps by such a
/// value's size, and a range on the struct pointer would count whole structs.
fn synthesize_value_field_range(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ContractSegment> {
    let width = range.element_width();
    if range.has_wide_bounds() || matches!(width, 1 | 2 | 4 | 8) {
        return None;
    }
    let [start, end] = range.stored_bounds().map(|bound| bound.operand_view());
    if start.word32_constant() != Some(0) || end.word32_constant() != Some(1) {
        return None;
    }
    range_struct_owners(parameter_binding, state)
        .into_iter()
        .find_map(|owner| {
            let (name, field) = owner.layout.fields().iter().find(|(_, field)| {
                matches!(
                    field.interface_type().to_kernel_type(),
                    ProgramType::Parameter(_)
                ) && field.byte_width() == width
                    && owner.pointer.address().offset_by_layout(field.offset()) == *range.base()
            })?;
            let (member, member_surface) =
                scalar_array_member_place(&owner.base, name, field, field.offset());
            let address = ProgramExpression::AddressOf(Box::new(member));
            let zero = crate::kernel::program_expression::int32_literal(0);
            let one = crate::kernel::program_expression::int32_literal(1);
            Some(ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: address,
                start: zero.clone(),
                end: one.clone(),
                surface: ContractSegmentSurface::Range {
                    base: SyntaxTerm::CUnary {
                        operand: Box::new(member_surface),
                        op: CUnaryOp::AddressOf { member: None },
                    },
                    start: SyntaxTerm::ProgramExpression(zero),
                    end: SyntaxTerm::ProgramExpression(one),
                },
            })
        })
}

/// A local whose complete pointer names the member range's carrier.
fn synthesize_named_member_range_base(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    if range.has_wide_bounds() {
        return None;
    }
    range.member_carrier_within()?;
    state
        .locals()
        .pointer_objects_at(range.base())
        .find_map(|(name, pointer)| {
            if !can_name_pointer_local(name)
                || pointer.program_type().pointee_width() != Some(range.element_width())
            {
                return None;
            }
            range.matches_int32_range_at(pointer).then_some(())?;
            let base = program_operand(ProgramExpression::Variable(surface_local_name(name)));
            // A bare range on a struct pointer counts records. Spell a
            // range joining four-byte member slots in the units it uses.
            if range.element_width() == 4
                && with_named_pointee_layout(name, parameter_binding, |_| ()).is_some()
            {
                synthesize_observation_operand(base, ProgramType::Int32.ptr())
            } else {
                Some(base)
            }
        })
}

/// A one-dimensional array whose elements have scalar C place syntax.
fn scalar_array_field_element_type(
    field: &crate::languages::interface::RecordField,
) -> Option<ProgramType> {
    if field.array_shape().is_some_and(|shape| shape.len() > 1)
        || field.struct_name().is_some()
        || field.union_name().is_some()
    {
        return None;
    }
    field
        .interface_type()
        .to_kernel_type()
        .array_element_type()
        .filter(|ty| {
            !ty.is_thin_pointer() && !matches!(*ty, ProgramType::Float32 | ProgramType::Float64)
        })
}

fn scalar_array_member_place(
    base: &ProgramExpression,
    name: &str,
    field: &crate::languages::interface::RecordField,
    offset: crate::kernel::LayoutOffset,
) -> (ProgramExpression, SyntaxTerm) {
    let lowered = ProgramExpression::TypedLoad {
        pointer: Box::new(ProgramExpression::Subobject {
            pointer: Box::new(crate::kernel::program_expression::pointer_offset_bytes(
                base.clone(),
                offset,
            )),
            width: field.byte_width(),
        }),
        value_type: field.interface_type().to_kernel_type(),
        volatile: false,
        pointee_constant: field.pointee_is_constant(),
        access_class: None,
        source: Default::default(),
    };
    let surface = SyntaxTerm::Field {
        base: Box::new(program_operand(base.clone())),
        field: name.to_owned(),
        field_type: Some(field.interface_type()),
        lowered: lowered.clone(),
        offset_bytes: offset,
    };
    (lowered, surface)
}

/// A range over a scalar array member of a struct the call names, `p->data[a..b]`
/// or the one element `p->data[j]`, spelled from the range's member carrier:
/// the object it was selected within is a struct owner's pointee, and the
/// base's offset in it falls inside that owner's array field. The segment is
/// the one the parser builds for that spelling: the member's address narrowed
/// to its subobject, at the range's own bounds, or that address advanced to
/// element `j` for one element.
fn synthesize_member_array_range(
    range: &crate::kernel::MemoryRange,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ResourceSubject> {
    let within = range.member_carrier_within()?;
    if range.has_wide_bounds() {
        return None;
    }
    let width = range.element_width();
    for owner in range_struct_owners(parameter_binding, state) {
        if owner.pointer.provenance() != within {
            continue;
        }
        let Some(offset) = range
            .base()
            .shared_element_index_from_base_with_width(&owner.pointer, 1)
            .and_then(|index| index.operand_view().word32_constant())
        else {
            continue;
        };
        let Some((name, field, index)) = owner.layout.fields().iter().find_map(|(name, field)| {
            let element_type = scalar_array_field_element_type(field)?;
            let from = offset.checked_sub(field.offset().bytes()?)?;
            (element_type.byte_width() == width && from < field.byte_width() && from % width == 0)
                .then(|| (name, field, from / width))
        }) else {
            continue;
        };
        let (member, member_surface) =
            scalar_array_member_place(&owner.base, name, field, field.offset());
        let [start, end] = range.stored_bounds().map(|bound| bound.operand_view());
        if index == 0 {
            let format = Some(range.kind().machine_format());
            let start_surface =
                raise_operand_word(format, start, parameter_binding, state, bound_variables)?;
            let end_surface =
                raise_operand_word(format, end, parameter_binding, state, bound_variables)?;
            return Some(ResourceSubject::Memory(ContractSegment {
                element_type: None,
                uninitialized: false,
                state: ContractSegmentState::Current,
                base: member,
                start: contract_expression_to_program_expression(&start_surface)?,
                end: contract_expression_to_program_expression(&end_surface)?,
                surface: ContractSegmentSurface::Range {
                    base: member_surface,
                    start: start_surface,
                    end: end_surface,
                },
            }));
        }
        if start.word32_constant() != Some(0) || end.word32_constant() != Some(1) {
            return None;
        }
        // One element is its address, `&p->data[j]`, which the parser keeps
        // as the program expression it lowers to.
        let address = ProgramExpression::AddressOf(Box::new(ProgramExpression::Index(
            Box::new(member),
            Box::new(crate::kernel::program_expression::int32_literal(index)),
        )));
        let zero = crate::kernel::program_expression::int32_literal(0);
        let one = crate::kernel::program_expression::int32_literal(1);
        return Some(ResourceSubject::Memory(ContractSegment {
            element_type: None,
            uninitialized: false,
            state: ContractSegmentState::Current,
            base: address.clone(),
            start: zero.clone(),
            end: one.clone(),
            surface: ContractSegmentSurface::Range {
                base: SyntaxTerm::ProgramExpression(address),
                start: SyntaxTerm::ProgramExpression(zero),
                end: SyntaxTerm::ProgramExpression(one),
            },
        }));
    }
    None
}

/// A resource argument can name a member directly, as in `&p->value`, or
/// through array decay, as in `p->data`. Both keep the member's own bounds
/// which a byte offset from `p` would discard.
fn synthesize_resource_member_pointer(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let bounds = pointer.bounds()?;
    if bounds.start() != pointer.address() {
        return None;
    }
    let width = MachineOperandView::Shared(bounds.width()).word32_constant()?;
    range_struct_owners(parameter_binding, state)
        .into_iter()
        .filter(|owner| owner.pointer.provenance() == pointer.provenance())
        .find_map(|owner| {
            let offset = pointer
                .address()
                .shared_element_index_from_base_with_width(&owner.pointer, 1)?
                .operand_view()
                .word32_constant()?;
            if let Some((name, field)) = owner.layout.fields().iter().find(|(_, field)| {
                field.offset_bytes() == offset
                    && field.byte_width() == width
                    && scalar_array_field_element_type(field)
                        .is_some_and(|element| element.ptr() == pointer.program_type())
            }) {
                return Some(scalar_array_member_place(&owner.base, name, field, field.offset()).1);
            }
            synthesize_member_address_in(pointer.address(), width, pointer.program_type(), || {
                [owner]
            })
        })
}

/// Name an offset in a scalar array member at the member's element stride.
fn synthesize_member_array_element_address(
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if address.base != AddressBase::ExternalArgument {
        return None;
    }
    let OffsetView::Add(base, offset) = address.offset.view() else {
        return None;
    };
    // A later constant movement follows the indexed member address. Keep
    // that step separate so it lowers to the same nested offset.
    let (base, offset, trailing_bytes) = match (base.view(), offset.view()) {
        (OffsetView::Add(member, index), OffsetView::Constant(bytes)) => {
            (member, index, Some(bytes))
        }
        _ => (base, offset, None),
    };
    let (index, width) = match offset.view() {
        OffsetView::Int32Scaled { index, byte_width }
        | OffsetView::Int64Scaled {
            index, byte_width, ..
        } => (index, byte_width),
        _ => return None,
    };
    let member_base = address.with_offset(base.clone());
    for owner in range_struct_owners(parameter_binding, state) {
        let mut members = owner.layout.fields().iter().filter(|(_, field)| {
            scalar_array_field_element_type(field)
                .is_some_and(|ty| i64::from(ty.byte_width()) == width)
                && owner.pointer.address().offset_by_layout(field.offset()) == member_base
        });
        let (Some((name, field)), None) = (members.next(), members.next()) else {
            continue;
        };
        let (_, member) = scalar_array_member_place(&owner.base, name, field, field.offset());
        let first = SyntaxTerm::Index(
            Box::new(member),
            Box::new(program_operand(ProgramExpression::value(int32(0)))),
        );
        let first = SyntaxTerm::CUnary {
            operand: Box::new(first),
            op: CUnaryOp::AddressOf { member: None },
        };
        let element = SyntaxTerm::Add(
            Box::new(first),
            Box::new(pointer_indices::raise(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?),
        );
        return Some(if let Some(bytes) = trailing_bytes {
            if bytes % width != 0 {
                return None;
            }
            let elements = i32::try_from(bytes / width).ok()?;
            SyntaxTerm::Add(
                Box::new(element),
                Box::new(program_operand(ProgramExpression::value(int32(
                    elements.cast_unsigned(),
                )))),
            )
        } else {
            element
        });
    }
    None
}

/// Whether a parameter's bare name still means the value it was passed: false
/// once the function has reassigned it or a local hides it, when the bare name
/// means another value and the passed one is spelled at function entry instead.
fn parameter_names_its_argument(
    name: &crate::kernel::BindingName,
    argument: &ProgramExpression,
    state: &ExecutionState,
) -> bool {
    // A by-value aggregate parameter's name denotes the object its binding
    // holds in `state`: the input object until the body copies it, and the
    // copy afterwards. The input object is then read only through `old` or a
    // recorded point, never through the bare name.
    if let Some(slot) = state.locals().aggregate_object_pointer(name) {
        return argument
            .pointer_literal()
            .is_none_or(|passed| passed.address() == slot);
    }
    // An array, or a local that has no value yet, hides it too.
    if state.locals().hides_parameter(name.source_name()) {
        return false;
    }
    let ProgramExpression::Value(passed) = argument else {
        return true;
    };
    state.locals().get(name).is_none_or(|current| {
        current == &crate::kernel::StoredExecutionValue::from(passed.value().clone())
    })
}

fn declared_struct_pointer(name: &crate::kernel::BindingName) -> Option<&'static str> {
    name.program_type()?.pointee()?.struct_name()
}

/// `base` cast to the four-byte carrier a raised offset counts in.
fn as_four_byte_carrier(base: ProgramExpression) -> ProgramExpression {
    ProgramExpression::Cast {
        expression: Box::new(base),
        target_type: ProgramType::Int32.ptr(),
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    }
}

/// `base` as a pointer that steps by four bytes, the units a raised index
/// counts. A C name declared to step by anything else, such as a struct
/// pointer, is cast to the four-byte carrier: C pointer arithmetic on it
/// steps by its declared type.
/// An already scaled expression counts in four-byte units. A source
/// parameter may instead step by an arbitrary object size. SliceData
/// has the stride of the element, not the width of the wide pointer.
fn in_four_byte_units(
    base: ProgramExpression,
    parameter: Option<&ImportedParameter>,
) -> ProgramExpression {
    let Some(parameter) = parameter else {
        return base;
    };
    if parameter_element_size(parameter).and_then(|size| size.bytes()) == Some(4) {
        base
    } else {
        as_four_byte_carrier(base)
    }
}

fn four_byte_pointer_base(base: ProgramExpression) -> ProgramExpression {
    match base {
        ProgramExpression::Add(base, index) => {
            ProgramExpression::Add(Box::new(four_byte_pointer_base(*base)), index)
        }
        base => as_four_byte_carrier(base),
    }
}

/// Recover a C parameter's qualification after pointer arithmetic has
/// packaged its index as a native expression. A bare reserved name can
/// also be the contract result of the enclosing proof.
fn qualify_program_index(
    index: &ProgramExpression,
    parameters: ParameterBinding<'_>,
) -> Option<SyntaxTerm> {
    let (left, right, operator): (_, _, fn(Box<SyntaxTerm>, Box<SyntaxTerm>) -> SyntaxTerm) =
        match index {
            ProgramExpression::Variable(name)
                if crate::surface::is_click_value_name(name.clone())
                    && name.named().is_some_and(|name| match parameters.index {
                        Some(index) => index.position(name).is_some(),
                        None => parameters.parameters.iter().any(|p| p.name() == name),
                    }) =>
            {
                return Some(SyntaxTerm::ProgramBinding(name.to_string()));
            }
            ProgramExpression::Add(left, right) => (left, right, SyntaxTerm::Add),
            ProgramExpression::Subtract(left, right) => (left, right, SyntaxTerm::Subtract),
            ProgramExpression::Multiply(left, right) => (left, right, SyntaxTerm::Multiply),
            _ => return None,
        };
    let (raised_left, raised_right) = (
        qualify_program_index(left, parameters),
        qualify_program_index(right, parameters),
    );
    if raised_left.is_none() && raised_right.is_none() {
        return None;
    }
    Some(operator(
        Box::new(raised_left.unwrap_or_else(|| program_operand(left.as_ref().clone()))),
        Box::new(raised_right.unwrap_or_else(|| program_operand(right.as_ref().clone()))),
    ))
}

/// Preserve a field address when the declared layout names the offset.
/// Spell other displacements on non-word parameters in bytes. A word
/// displacement can use `+ k` directly only for a four-byte stride.
fn pointer_at_byte_offset(
    base: ProgramExpression,
    parameter: Option<&ImportedParameter>,
    byte_offset: i64,
) -> Option<SyntaxTerm> {
    if let Some(layout) = parameter.and_then(ImportedParameter::pointee_struct_layout)
        && let Some((name, field)) = scalar_field_at(layout, byte_offset)
    {
        return Some(field_address(base, name.to_owned(), field));
    }
    if let Some(parameter) = parameter
        && parameter_element_size(parameter).and_then(|size| size.bytes()) != Some(4)
        && let Ok(bytes) = u32::try_from(byte_offset)
        && bytes <= i32::MAX as u32
    {
        return synthesize_byte_offset(program_operand(base), bytes);
    }
    if byte_offset % 4 != 0 {
        return None;
    }
    Some(SyntaxTerm::ProgramExpression(ProgramExpression::Add(
        Box::new(in_four_byte_units(base, parameter)),
        Box::new(ProgramExpression::value(crate::kernel::int32(
            i32::try_from(byte_offset / 4).ok()? as u32,
        ))),
    )))
}

fn scalar_field_at(
    layout: &crate::languages::interface::RecordLayout,
    byte_offset: i64,
) -> Option<(&str, &crate::languages::interface::RecordField)> {
    let offset = u32::try_from(byte_offset).ok()?;
    layout
        .fields_from_byte_offset(offset)
        .take_while(|(_, field)| field.offset().bytes() == Some(offset))
        .find(|(_, field)| {
            let ty = field.interface_type().to_kernel_type();
            field.union_name().is_none()
                && field.rust_type().is_none()
                && (ty.is_thin_pointer() || field.struct_name().is_none())
        })
}

/// The scalar or pointer field struct `tag` declares at `byte_offset`.
fn struct_field_at(
    tag: &str,
    byte_offset: i64,
) -> Option<(String, crate::languages::interface::RecordField)> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let layout = owners.as_ref()?.structs.get(tag)?;
        let (name, field) = scalar_field_at(layout, byte_offset)?;
        Some((name.to_owned(), field.clone()))
    })
}

/// `&base->field` as a C expression.
fn field_address_expression(
    base: ProgramExpression,
    field_name: &str,
    field: &crate::languages::interface::RecordField,
) -> Option<ProgramExpression> {
    match field_address(base, field_name.to_owned(), field) {
        address @ SyntaxTerm::CUnary { .. } => contract_expression_as_program_expression(&address),
        _ => None,
    }
}

/// `&base->field`, as the parser spells a field's address.
fn field_address(
    base: ProgramExpression,
    field_name: String,
    field: &crate::languages::interface::RecordField,
) -> SyntaxTerm {
    let pointer = owner_field_pointer(&base, field.offset());
    let read = ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type: field.interface_type().to_kernel_type(),
        volatile: false,
        pointee_constant: field.pointee_is_constant(),
        access_class: None,
        source: Default::default(),
    };
    SyntaxTerm::CUnary {
        operand: Box::new(SyntaxTerm::Field {
            base: Box::new(program_operand(base)),
            field: field_name,
            field_type: Some(field.interface_type()),
            lowered: read.clone(),
            offset_bytes: field.offset(),
        }),
        op: CUnaryOp::split(&ProgramExpression::AddressOf(Box::new(read)))
            .expect("an address is a unary C operation")
            .0,
    }
}

pub(super) fn synthesize_surface_pointer_offset(
    term: &AddressOffset,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    raise_pointer_offset(term, parameter_binding, state, bound_variables).map(|(offset, _)| offset)
}

/// Naming a parameter removes its local binding ID. Return the declaration
/// with its name so a containing offset can still use its type and layout.
fn raise_pointer_offset<'a>(
    term: &AddressOffset,
    parameter_binding: ParameterBinding<'a>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, Option<&'a ImportedParameter>)> {
    let _frame = SurfaceSynthesisFrame::enter("pointer-offset")?;
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        if let Some(pointer) = argument.pointer_literal()
            && pointer.offset == *term
            && parameter_names_its_argument(
                &crate::surface::surface_parameter_binding(parameter.binding_name()),
                argument,
                state,
            )
        {
            let name = parameter_pointer_name(parameter, argument);
            return Some((SyntaxTerm::ProgramExpression(name), Some(parameter)));
        }
    }
    if let Some(field) = synthesize_parameter_field_pointer_value(term, parameter_binding, state) {
        return Some((field, None));
    }
    let raised = match term.view() {
        OffsetView::Add(left, right) => {
            let indexed_pointer = |base: &AddressOffset, byte_offset: &AddressOffset| {
                let OffsetView::Constant(byte_offset) = byte_offset.view() else {
                    return None;
                };
                let (SyntaxTerm::ProgramExpression(base), parameter) =
                    raise_pointer_offset(base, parameter_binding, state, bound_variables)?
                else {
                    return None;
                };
                pointer_at_byte_offset(base, parameter, byte_offset)
            };
            let dynamically_indexed_pointer = |base: &AddressOffset, index: &AddressOffset| {
                let OffsetView::Int32Scaled {
                    index,
                    byte_width: 4,
                } = index.view()
                else {
                    return None;
                };
                let (base, parameter) =
                    raise_pointer_offset(base, parameter_binding, state, bound_variables)?;
                let base = contract_expression_to_program_expression(&base)?;
                let index = contract_expression_to_program_expression(&raise_written_word(
                    index.operand_view(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?)?;
                if let Some(index) = qualify_program_index(&index, parameter_binding) {
                    return Some(SyntaxTerm::Add(
                        Box::new(program_operand(four_byte_pointer_base(base))),
                        Box::new(index),
                    ));
                }
                Some(SyntaxTerm::ProgramExpression(ProgramExpression::Add(
                    Box::new(in_four_byte_units(base, parameter)),
                    Box::new(index),
                )))
            };
            indexed_pointer(left, right)
                .or_else(|| indexed_pointer(right, left))
                .or_else(|| dynamically_indexed_pointer(left, right))
                .or_else(|| dynamically_indexed_pointer(right, left))
        }
        // An element index names its scaled offset, as for `int32` above:
        // `values[x]` for an unsigned `x` scales `(uint64)x`, and two such
        // offsets are equal exactly when their indices are.
        OffsetView::Int32Scaled {
            index,
            byte_width: 1 | 4,
        }
        | OffsetView::Int64Scaled {
            index,
            byte_width: 1 | 4,
            unsigned: true,
        } => raise_written_word(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        ),
        OffsetView::Constant(_)
        | OffsetView::Variable(_)
        | OffsetView::Int32Scaled { .. }
        | OffsetView::Int64Scaled { .. } => None,
    }?;
    Some((raised, None))
}

/// Names a canonical pointer value through a currently readable pointer field
/// of a struct parameter. Allocation identity conditions compare canonical
/// allocation offsets, not the memory-load syntax that produced them; this
/// reverse lookup recovers stable source syntax at each recorded state.
fn synthesize_parameter_field_pointer_value(
    term: &AddressOffset,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    for (parameter, argument) in parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
    {
        let (Some(layout), Some(base)) = (parameter.struct_layout(), argument.pointer_literal())
        else {
            continue;
        };
        if !parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        ) {
            continue;
        }
        for (field_name, field) in layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            if !value_type.is_thin_pointer() {
                continue;
            }
            let field_pointer = base.offset_by_layout(field.offset());
            let loaded_offset = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(value)) => value.offset.clone(),
                _ => continue,
            };
            if !crate::kernel::offsets_have_same_canonical_form(&loaded_offset, term) {
                continue;
            }
            let base_expression = ProgramExpression::Variable(
                crate::surface::surface_parameter_binding(parameter.binding_name()),
            );
            let lowered_pointer = owner_member_pointer(&base_expression, field);
            return Some(SyntaxTerm::Field {
                base: Box::new(program_operand(base_expression)),
                field: field_name.clone(),
                field_type: Some(field.interface_type()),
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(lowered_pointer),
                    value_type,
                    volatile: false,
                    pointee_constant: field.pointee_is_constant(),
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset(),
            });
        }
    }
    // The same lookup through a cast `void *` parameter or a struct-pointer
    // local: a pointer field's cell may hold a view's fresh value rather
    // than a registered load, and this is its only spelling.
    for owner in struct_owners(parameter_binding, state) {
        for (field_name, field) in owner.layout.fields() {
            let value_type = field.interface_type().to_kernel_type();
            if !value_type.is_thin_pointer() {
                continue;
            }
            let field_pointer = owner.pointer.offset_by_layout(field.offset());
            let loaded_offset = match state.memory().load(&field_pointer) {
                ExpressionOutcome::Value(ProgramValue::Pointer(value)) => value.offset.clone(),
                ExpressionOutcome::Value(ProgramValue::Int32(value)) => {
                    let Some(offset) = int32_scaled_offset(
                        value.operand_view(),
                        i64::from(value_type.pointee_type()?.byte_width()),
                    ) else {
                        continue;
                    };
                    offset
                }
                _ => continue,
            };
            if !crate::kernel::offsets_have_same_canonical_form(&loaded_offset, term) {
                continue;
            }
            return Some(SyntaxTerm::Field {
                base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
                field: field_name.clone(),
                field_type: Some(field.interface_type()),
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(owner_member_pointer(&owner.base, field)),
                    value_type,
                    volatile: false,
                    pointee_constant: field.pointee_is_constant(),
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset(),
            });
        }
    }
    None
}

/// The registered read, if naming its cell in this state selects the same value.
fn registered_load_in_state(
    variable: &Variable,
    state: &ExecutionState,
) -> Option<WrittenMachineRead> {
    let read = crate::kernel::registered_load_read_for_variable(variable)?;
    scalar_read_in_state(&read, state).then_some(read)
}

/// Spell a read whose version is indexed by its program point. A matching
/// current or entry state can name it; otherwise use the version's selector.
fn synthesize_point_read(
    version: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_spelled_point_read(
        version,
        pointer,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    )
    .map(|(expression, _)| expression)
}

/// Whether a place declared at `declared` names a read decoded at
/// `value_type`. A pointer load nested in an address carries no type of its
/// own (`design/loads.md`, "Raising"): asked at Click's untyped `Pointer`,
/// any pointer declaration names it, object or function, since one cell at
/// one version point is one load whatever type decodes it.
fn place_names_read_at(value_type: ProgramType, declared: ProgramType) -> bool {
    if value_type == ProgramType::Opaque.ptr() {
        crate::kernel::PointerLoadCategory::of_type(declared).is_some()
            || declared.is_slice_pointer()
    } else {
        declared == value_type
    }
}

/// Whether a shared term is a `uint64` literal.
fn unsigned_literal_term(term: &crate::kernel::KernelTerm) -> bool {
    crate::kernel::MachineOperandView::Shared(term)
        .direct_literal()
        .is_some_and(|value| value.written_bits().0 == MachineIntegerType::UInt64)
}

/// The type a field or load spelling reads at, from its lowered load.
fn spelled_load_type(expression: &SyntaxTerm) -> Option<ProgramType> {
    match expression {
        SyntaxTerm::Field {
            lowered: ProgramExpression::TypedLoad { value_type, .. },
            ..
        }
        | SyntaxTerm::ProgramExpression(ProgramExpression::TypedLoad { value_type, .. })
        | SyntaxTerm::MemoryLoad { value_type, .. } => Some(*value_type),
        _ => None,
    }
}

/// A saved read has the same declared type as the place inside its selector.
fn read_inside_selector(mut expression: &SyntaxTerm) -> &SyntaxTerm {
    while let SyntaxTerm::Old(inner)
    | SyntaxTerm::At {
        expression: inner, ..
    } = expression
    {
        expression = inner;
    }
    expression
}

pub(super) fn spelled_read_type(expression: &SyntaxTerm) -> Option<ProgramType> {
    spelled_load_type(read_inside_selector(expression))
}

/// The pointee type of a pointer place's declaration, when `address` is a
/// bare parameter or local: `*pp` with `int32 **pp` reads an `int32 *`.
/// A local shadows a parameter of the same name, as in C, so the state's
/// locals are asked first.
fn declared_pointee_of_named_pointer(
    address: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<ProgramType> {
    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) = address else {
        return None;
    };
    let declared = state
        .locals()
        .get(name)
        .map(|local| local.program_type())
        .or_else(|| {
            parameter_binding
                .parameters
                .iter()
                .find(|parameter| {
                    crate::surface::surface_parameter_binding(parameter.binding_name()) == *name
                })
                .map(|parameter| parameter.interface_type().to_kernel_type())
        })?;
    declared.pointee_type()
}

/// The place that spells the cell at `pointer` read at `value_type` in
/// `state`, with the type it is spelled at: a declared scalar, an owned or
/// declared field, or `load<T>(address)`. Asked at the untyped `Pointer`, a
/// pointer cell is spelled at its declaration's type, or as
/// `load<Pointer>(address)` where no declaration names it.
fn synthesize_cell_place(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    if let Some(read) = synthesize_null_result_read(pointer, value_type) {
        return Some((read, value_type));
    }
    let untyped = value_type == ProgramType::Opaque.ptr();
    let spelled = |expression: SyntaxTerm| {
        let ty = spelled_load_type(&expression).unwrap_or(value_type);
        place_names_read_at(value_type, ty).then_some((expression, ty))
    };
    if let Some((name, ty)) = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let (name, ty) = owners.as_ref()?.storage_scalars.get(pointer)?;
        (place_names_read_at(value_type, *ty)
            && state.locals().hidden_static_object(pointer).is_none())
        .then(|| (name.clone(), *ty))
    }) {
        return Some((program_operand(ProgramExpression::Variable(name)), ty));
    }
    if let Some(field) = synthesize_storage_field(pointer, value_type, state) {
        return Some(field);
    }
    if let Some(field) =
        synthesize_owned_field_at_address(pointer, value_type, state).and_then(&spelled)
    {
        return Some(field);
    }
    let field = if untyped {
        synthesize_parameter_field_load_matching(pointer, None, parameter_binding, state).or_else(
            || synthesize_local_field_load_matching(pointer, None, parameter_binding, state),
        )
    } else {
        synthesize_struct_field_load(pointer, value_type, parameter_binding, state)
    };
    if let Some(field) = field.and_then(&spelled) {
        return Some(field);
    }
    if let Some(field) = synthesize_symbolic_layout_field_load(
        pointer,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(field);
    }
    // A read of an element of a parameter or local pointer to the read's
    // type is spelled `p[k]`, as the source reads it, with no typed load of
    // the address.
    if let Some(kind) = crate::kernel::LoadKind::of_type(value_type) {
        let indexed = |pointer: &Address| {
            synthesize_parameter_indexed_load(
                pointer,
                value_type,
                parameter_binding,
                state,
                bound_variables,
            )
            .or_else(|| {
                synthesize_local_indexed_load(
                    pointer,
                    kind,
                    Some(value_type),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            })
        };
        // `(p + i)[k]` lowers to the element address of `p[i]` plus a
        // constant displacement kept as its own addition. Spell it as the
        // source writes it: the displaced pointer, indexed by `k`. One index
        // `i + k` would lower to one step.
        let width = i64::from(value_type.byte_width());
        if let OffsetView::Add(inner, tail) = pointer.offset.view()
            && let OffsetView::Constant(bytes) = tail.view()
            && bytes > 0
            && width != 0
            && bytes % width == 0
            && let OffsetView::Add(_, step) = inner.view()
            && matches!(
                step.view(),
                OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
            )
            && let Some(SyntaxTerm::Index(origin, index)) =
                indexed(&pointer.with_offset(inner.clone()))
        {
            return Some((
                SyntaxTerm::Index(
                    Box::new(SyntaxTerm::Add(origin, index)),
                    Box::new(SyntaxTerm::IntegerLiteral((bytes / width).to_string())),
                ),
                value_type,
            ));
        }
        if let Some(indexed) = indexed(pointer) {
            return Some((indexed, value_type));
        }
    }
    if let Some(element) = synthesize_local_array_element(
        pointer,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some((element, value_type));
    }
    // A rewritten cell address carries the masked word, with no pointer
    // domain to decode. Spell the load at that numerical address directly.
    if matches!(
        value_type,
        ProgramType::UInt64 | ProgramType::Pointer(interned!(ProgramType::Opaque))
    ) && let Some(word) = pointer
        .shared()
        .integer_address_root()
        .map(MachineOperandView::Shared)
        && matches!(word.binary(), Some((_, MachineBinaryOp::BitwiseAnd, _)))
        && let Some(word) = raise_written_word(word, parameter_binding, state, bound_variables)
    {
        let zero = SyntaxTerm::IntegerLiteral("0".into());
        let untyped = crate::surface::lowering::click_cast_term(
            zero,
            ProgramType::Opaque.ptr(),
            false,
            false,
        );
        let address = SyntaxTerm::Call {
            name: crate::surface::WITH_ADDRESS.into(),
            arguments: vec![untyped, word].into(),
        };
        return Some((synthesize_memory_load(address, value_type), value_type));
    }
    // A byte slice already supplies the required stride. Its producer
    // may be a saved call result, which cannot be put inside a C cast.
    if value_type == ProgramType::UInt8
        && let Some((address, 1)) = slices::slice_data_pointer_with_width(
            pointer,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some((synthesize_memory_load(address, value_type), value_type));
    }
    let address = displaced_struct_parameter_byte_view(pointer, parameter_binding, state)
        .map(program_operand)
        .or_else(|| {
            synthesize_surface_pointer_expression(
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )
        })
        .or_else(|| {
            // A callback postcondition can read through its return pointer
            // from a view recorded before the result had a local name.
            function_result_pointer_name(|result| {
                result.address().shared().syntax_equal(pointer.shared())
            })
        })
        .or_else(|| {
            if let Some(word) = pointer.shared().integer_address_root() {
                return raise_integer_address_pointer(
                    word,
                    parameter_binding,
                    state,
                    bound_variables,
                );
            }
            // A rewritten cell can retain a byte displacement from a pointer
            // reconstructed from a word. Raise the cast at its own read point.
            let AddressBase::PureFunctionApplication(_) = &pointer.base else {
                return None;
            };
            let OffsetView::Constant(bytes) = pointer.offset.view() else {
                return None;
            };
            let bytes = u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)?;
            let origin = pointer.with_offset(AddressOffset::constant(0));
            let word = origin.shared().integer_address_root()?;
            let cast =
                raise_integer_address_pointer(word, parameter_binding, state, bound_variables)?;
            synthesize_byte_offset(cast, bytes)
        })?;
    // Keep the type arguments a reference to a program enum, or to a library
    // type such as `Vec<u32>`, declares: *slot identifies the whole
    // instantiation, while a load spelling cannot write them.
    if matches!(value_type, ProgramType::Parameter(ty)
        if ty.is_enum() || ty.primitive_instance().is_some())
        && declared_pointee_of_named_pointer(&address, parameter_binding, state) == Some(value_type)
        && let SyntaxTerm::ProgramExpression(pointer) = address
    {
        return Some((
            program_operand(ProgramExpression::Load(Box::new(pointer))),
            value_type,
        ));
    }
    // Preserve the pointer decoding of a declared integer word. A raw
    // address can use a pointer declaration or the untyped load spelling.
    let load_type = if crate::kernel::PointerLoadCategory::of_type(value_type).is_some() {
        match declared_pointee_of_named_pointer(&address, parameter_binding, state) {
            Some(ty) if untyped && crate::kernel::PointerLoadCategory::of_type(ty).is_some() => ty,
            Some(ty)
                if ty == value_type || matches!(ty, ProgramType::UInt64 | ProgramType::Int64) =>
            {
                value_type
            }
            _ => ProgramType::Opaque.ptr(),
        }
    } else {
        value_type
    };
    // An element of a global or static array read at the array's element
    // type is `array[index]`, as the source spells it.
    if pointer.base.is_static_storage_block()
        && let OffsetView::Constant(at) = pointer.offset.view()
        && let Some(read) = state
            .locals()
            .array_objects_with_slot_in(&pointer.base)
            .into_iter()
            .find_map(|(name, element_type, slot)| {
                crate::instrumentation::record_deterministic_work(1);
                let OffsetView::Constant(start) = slot.offset.view() else {
                    return None;
                };
                let bytes = at.checked_sub(start)?;
                let width = i64::from(element_type.byte_width());
                if !state.locals().declares_scalar_array(name)
                    || element_type != load_type
                    || width == 0
                    || bytes < 0
                    || bytes % width != 0
                {
                    return None;
                }
                let base = ProgramExpression::Variable(surface_local_name(name));
                let index = bytes / width;
                SYNTHESIS_STRUCT_OWNERS.with(|slot| {
                    let owners = slot.borrow();
                    if let Some(&array_type) =
                        owners.as_ref().and_then(|o| o.storage_arrays.get(name))
                        && matches!(
                            array_type.array_element_type(),
                            Some(ProgramType::Array(..))
                        )
                    {
                        return synthesize_shaped_element(
                            program_operand(base.clone()),
                            base,
                            index.try_into().ok()?,
                            array_type,
                        );
                    }
                    Some(SyntaxTerm::Index(
                        Box::new(program_operand(base)),
                        Box::new(SyntaxTerm::IntegerLiteral(index.to_string())),
                    ))
                })
            })
    {
        return Some((read, load_type));
    }
    // A direct pure call already names the pointer used by the typed
    // load. A C byte-view cast would require a C object expression here.
    let address = if value_type == ProgramType::UInt8 && !matches!(address, SyntaxTerm::Call { .. })
    {
        // Static storage can be named by an aggregate declaration rather
        // than a scalar pointer. Take its byte view through `void *`.
        let address = if pointer.base.is_static_storage_block() {
            synthesize_observation_operand(address, ProgramType::Void.ptr())?
        } else {
            address
        };
        retype_pointer_arithmetic(
            address,
            ProgramType::UInt8.ptr(),
            pointer,
            parameter_binding,
            state,
            bound_variables,
        )?
    } else {
        address
    };
    Some((synthesize_memory_load(address, load_type), load_type))
}

/// A read of a field of a symbolic-layout struct, `base->f`, through any
/// pointer synthesis can spell. The field is named by the `offsetof(L, f)`
/// term its address retains, and the base is the address before that term,
/// raised by the pointer routes; the read lowers as the parser lowers the
/// written `base->f`. A base no route spells leaves the read unraised.
fn synthesize_symbolic_layout_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let (rest, layout, field_index) =
        crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)?;
    let field_name = layout.field_name(field_index);
    let field = symbolic_record_field(layout, field_name)?;
    // An embedded aggregate or array field has no value of its own to read.
    if field.struct_name().is_some() && !field.interface_type().is_thin_pointer()
        || field.union_name().is_some()
        || field.array_element_width().is_some()
    {
        return None;
    }
    let declared = field.interface_type().to_kernel_type();
    if !place_names_read_at(value_type, declared) {
        return None;
    }
    let object = pointer.with_offset(rest.cloned().unwrap_or_else(|| AddressOffset::constant(0)));
    let base =
        synthesize_surface_pointer_expression(&object, parameter_binding, state, bound_variables)?;
    let lowered_base = match &base {
        SyntaxTerm::Old(inner)
        | SyntaxTerm::Exact(inner)
        | SyntaxTerm::At {
            expression: inner, ..
        } => crate::surface::lowering::contract_expression_as_program_expression(inner),
        _ => crate::surface::lowering::contract_expression_as_program_expression(&base),
    }?;
    let field_pointer =
        crate::kernel::program_expression::pointer_offset_bytes(lowered_base, field.offset());
    let field_pointer = if field.byte_width() == 0 {
        field_pointer
    } else {
        ProgramExpression::Subobject {
            pointer: Box::new(field_pointer),
            width: field.byte_width(),
        }
    };
    Some((
        SyntaxTerm::Field {
            base: Box::new(base),
            field: field_name.into(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(field_pointer),
                value_type: declared,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field.offset(),
        },
        declared,
    ))
}

/// Whether `pointer` is in the body's own copy of a by-value struct
/// parameter. `old(p.f)` names the input object the copy was made from, so
/// the copy's fields at entry are read at `statement(0).entry`.
fn is_by_value_parameter_copy(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    entry: &ExecutionState,
) -> bool {
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter(|(parameter, _)| parameter.is_struct_value())
        .any(|(parameter, argument)| {
            entry
                .locals()
                .aggregate_object_pointer(parameter.binding_name())
                .is_some_and(|copy| copy.base == pointer.base)
                && argument
                    .pointer_literal()
                    .is_none_or(|input| input.base != pointer.base)
        })
}

/// The value field of a by-value struct parameter's input object at
/// `pointer`, spelled `p.f` as the parser builds it. The input object is the
/// parameter's retained argument, so the field is found from the parameter's
/// layout and that argument, never from the names a state holds.
fn by_value_parameter_input_field(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let (parameter, input) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .filter(|(parameter, _)| parameter.is_struct_value())
        .find_map(|(parameter, argument)| {
            let input = argument.pointer_literal()?;
            (input.base == pointer.base).then_some((parameter, input))
        })?;
    let layout = parameter.struct_layout()?;
    let base = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
        parameter.binding_name(),
    ));
    let leaf = |field: &crate::languages::interface::RecordField| {
        field.struct_name().is_none()
            && field.union_name().is_none()
            && field.array_element_width().is_none()
    };
    let (name, field) = if let Some((rest, owner, index)) =
        crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)
    {
        // An abstract field's offset names the owner and field exactly.
        // The input itself can have a nonzero offset among the arguments.
        if layout.symbolic_layout() != Some(owner)
            || rest.cloned().unwrap_or_else(|| AddressOffset::constant(0)) != input.offset
        {
            return None;
        }
        let name = owner.field_name(index);
        (name, layout.field(name).filter(|field| leaf(field))?)
    } else {
        let offset = pointer
            .shared_element_index_from_base_with_width(input, 1)?
            .operand_view()
            .word32_constant()?;
        let Some(pair) = layout
            .fields_from_byte_offset(offset)
            .next()
            .filter(|(_, field)| field.offset().bytes() == Some(offset) && leaf(field))
        else {
            return scalar_field_read_at_offset(layout, base, offset, value_type);
        };
        pair
    };
    let declared = field.interface_type().to_kernel_type();
    if !place_names_read_at(value_type, declared) {
        return None;
    }
    Some((
        SyntaxTerm::Field {
            base: Box::new(program_operand(base.clone())),
            field: name.to_string(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&base, field)),
                value_type: declared,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field.offset(),
        },
        declared,
    ))
}

fn scalar_field_read_at_offset(
    layout: &crate::languages::interface::RecordLayout,
    base: ProgramExpression,
    offset: u32,
    value_type: ProgramType,
) -> Option<(SyntaxTerm, ProgramType)> {
    let (name, field_offset, interface_type, pointee_constant) =
        layout.scalar_field_at_byte_offset(offset)?;
    let declared = interface_type.to_kernel_type();
    if !place_names_read_at(value_type, declared) {
        return None;
    }
    Some((
        SyntaxTerm::Field {
            base: Box::new(program_operand(base.clone())),
            field: name.to_string(),
            field_type: Some(*interface_type),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(owner_field_pointer(&base, field_offset)),
                value_type: declared,
                volatile: false,
                pointee_constant,
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field_offset,
        },
        declared,
    ))
}

/// The field of a global or static struct object at `pointer`, spelled
/// through the object's declaration and read at the field's declared type.
fn synthesize_storage_field(
    pointer: &Address,
    value_type: ProgramType,
    state: &ExecutionState,
) -> Option<(SyntaxTerm, ProgramType)> {
    SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let field = owners.as_ref()?.storage_fields.get(pointer)?;
        let object = pointer.with_offset(AddressOffset::constant(0));
        if !place_names_read_at(value_type, field.ty)
            || state.locals().hidden_static_object(&object).is_some()
        {
            return None;
        }
        let base = ProgramExpression::Variable(field.object.clone());
        Some((
            SyntaxTerm::Field {
                base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
                field: field.field.clone(),
                field_type: None,
                lowered: ProgramExpression::TypedLoad {
                    pointer: Box::new(owner_field_pointer(&base, field.offset)),
                    value_type: field.ty,
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
                offset_bytes: field.offset,
            },
            field.ty,
        ))
    })
}

/// [`synthesize_point_read`], with the type its place spells the read at:
/// `value_type`, or, for a pointer load asked at the untyped `Pointer`, the
/// declared type of the field, slot or parameter that names it. A pointer
/// load no place names spells as `load<Pointer>(address)`.
fn synthesize_spelled_point_read(
    version: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<(SyntaxTerm, ProgramType)> {
    let untyped = value_type == ProgramType::Opaque.ptr();
    let boolean = value_type == ProgramType::Bool;
    let needs_boolean_declaration = boolean
        && !version
            .seen_memory()
            .memory()
            .has_boolean_cell_type(pointer);
    let place = |state: &ExecutionState| {
        if needs_boolean_declaration {
            let field = synthesize_struct_field_load(pointer, value_type, parameter_binding, state)
                .or_else(|| synthesize_owned_field_at_address(pointer, value_type, state))?;
            return Some((field, value_type));
        }
        synthesize_cell_place(
            pointer,
            value_type,
            parameter_binding,
            state,
            bound_variables,
        )
        .or_else(|| {
            // A cell the proof spelled through a qualified name keeps it.
            SYNTHESIS_QUALIFIED_SOURCES
                .with(|slot| {
                    slot.borrow()
                        .as_ref()?
                        .storage
                        .qualified_load_sources
                        .get(pointer)
                        .cloned()
                })
                .map(|source| (source, value_type))
        })
    };
    // The version the place's own read selects at `state`, read at the type
    // it is spelled at: an untyped nested load is spelled at its place's
    // declared type, object or function pointer, and that read must lower to
    // this load.
    let selects_at = |state: &ExecutionState, ty: ProgramType| {
        let point = state.program_point();
        point
            .ordinary_typed_version(pointer, ty)
            .or_else(|| {
                // As in parameter_cell_load, a value without an indexed
                // store is read at the version of the complete object.
                // LoadKind::of_type only describes scalar and pointer cells.
                let ProgramType::Parameter(parameter) = ty else {
                    return None;
                };
                // Only a whole-object read can use this fallback. A call
                // can preserve the bytes but end the typed store's index.
                // A plain load then returns the stored value, not the read
                // at the store. Name that read at its recorded point.
                if !version.is_cell_version() {
                    return None;
                }
                point.point_for_read(pointer, crate::kernel::LoadKind::Algebraic(parameter))
            })
            .as_ref()
            == Some(version)
    };
    // The cell walk selects the newest point after which nothing changed
    // the cell. A materialized read of the same cell can take precedence.
    let unchanged_at = |state: &ExecutionState| {
        // A symbolic typed Bool read uses its observation point, even
        // though its truth test reads a UInt8 carrier.
        !boolean
            && crate::kernel::LoadKind::of_type(value_type)
                .and_then(|kind| state.program_point().point_for_read(pointer, kind))
                .as_ref()
                == Some(version)
    };
    // A pointer place's plain read names the version
    // `ProgramPoint::place_read_version` gives at the type the place is
    // spelled at, the version lowering builds. An exact read or a typed load
    // can select a different version of the same place.
    let pointer_place = value_type.is_thin_pointer();
    let place_names = |state: &ExecutionState, ty: ProgramType| {
        state
            .program_point()
            .place_read_version(pointer, ty)
            .as_ref()
            == Some(version)
    };
    let exact_names = |state: &ExecutionState| {
        version.is_exact_read() && state.program_point().names_exact_read(version)
    };
    let holds_other_read = |state: &ExecutionState, ty: ProgramType| {
        MachineIntegerType::from_program_type(ty)
            .and_then(|format| {
                state
                    .program_point()
                    .materialized_word_read(pointer, format)
            })
            .is_some_and(|held| held != *version)
    };
    let expression = |state: &ExecutionState| {
        let (expression, ty) = place(state)?;
        if pointer_place {
            return if place_names(state, ty) {
                Some((expression, ty))
            } else if exact_names(state) {
                Some((SyntaxTerm::Exact(Box::new(expression)), ty))
            } else if selects_at(state, ty) {
                let address = synthesize_surface_pointer_expression(
                    pointer,
                    parameter_binding,
                    state,
                    bound_variables,
                )?;
                Some((synthesize_memory_load(address, ty), ty))
            } else {
                None
            };
        }
        // Without an indexed version a load can return the cell's own
        // stored read, or fall back to the ordinary cell walk. Preserve an
        // inferred version when that walk selects it: pinning it with exact
        // would prevent a later address rewrite from reselecting the cell.
        if matches!(expression, SyntaxTerm::MemoryLoad { .. })
            && MachineIntegerType::from_program_type(ty).is_some()
            && version.is_cell_version()
            && state.program_point().names_exact_read(version)
            && (holds_other_read(state, ty)
                || matches!(pointer.base, AddressBase::Load(_))
                    && !selects_at(state, ty)
                    && !unchanged_at(state))
        {
            return Some((SyntaxTerm::Exact(Box::new(expression)), ty));
        }
        // A cell can hold its own earlier read, stored back unchanged. A plain
        // load then returns that read, so a read written with `exact` keeps it.
        if MachineIntegerType::from_program_type(ty).is_some()
            && exact_names(state)
            && !version.is_cell_version()
            && !selects_at(state, ty)
        {
            return Some((SyntaxTerm::Exact(Box::new(expression)), ty));
        }
        if unchanged_at(state) {
            return Some((expression, ty));
        }
        if untyped && !version.is_exact_read() && !selects_at(state, ty) {
            return None;
        }
        // The spelling depends on the load's read key, not on which selection
        // built it first: where the place's ordinary read at `state` is this
        // load, it is spelled plainly, and `exact` only where it is not.
        Some((
            if version.is_exact_read() && !selects_at(state, ty) {
                SyntaxTerm::Exact(Box::new(expression))
            } else {
                expression
            },
            ty,
        ))
    };
    let selects_version = |state: &ExecutionState| {
        let point = state.program_point();
        // A whole-object version can be selected at a later state. Only
        // an explicit exact read needs the point that named it.
        if matches!(value_type, ProgramType::Parameter(_)) {
            return selects_at(state, value_type) || exact_names(state);
        }
        if pointer_place {
            return exact_names(state)
                || place(state)
                    .is_some_and(|(_, ty)| place_names(state, ty) || selects_at(state, ty));
        }
        if unchanged_at(state) {
            // A call can leave the cell holding its pre-call read. If
            // the plain load would return that read, only the version's
            // own point can spell the later read with `exact`.
            exact_names(state)
                || !holds_other_read(state, value_type)
                || selects_at(state, value_type)
        } else if version.is_exact_read() {
            point.names_exact_read(version)
        } else if untyped {
            // A nested load has no decoding of its own; a version selected
            // for either pointer category may be the one its place names.
            selects_at(state, value_type)
                || selects_at(
                    state,
                    ProgramType::Function(crate::kernel::CallbackSignature::UNSPECIFIED).ptr(),
                )
        } else {
            selects_at(state, value_type)
        }
    };
    // A by-value struct parameter's input object is read only at entry, as
    // `old(p.f)`: after the body binds its own copy, the bare name `p` names
    // the copy, whichever object the current state's locals hold.
    // The retained input can carry the cell version from before the body copy.
    if let Some((field, ty)) =
        by_value_parameter_input_field(pointer, value_type, parameter_binding)
        && let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && (version.is_cell_version_at_function_entry()
            || unchanged_at(&entry)
            || selects_at(&entry, ty))
    {
        return Some((SyntaxTerm::Old(Box::new(field)), ty));
    }
    if selects_version(state) {
        return expression(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && !is_by_value_parameter_copy(pointer, parameter_binding, &entry)
        && selects_version(&entry)
    {
        if let Some((expression, ty)) = expression(&entry) {
            return Some((SyntaxTerm::Old(Box::new(expression)), ty));
        }
        if pointer_place || needs_boolean_declaration {
            return None;
        }
        // An opened resource can name the cell now. Bind its witness in
        // this scope, then read through the saved pointer at entry.
        let witness = synthesize_open_witness(pointer, None, state)?;
        let SyntaxTerm::ResourceField(field) = &witness else {
            return None;
        };
        let name = "saved_pointer";
        let read = synthesize_memory_load(SyntaxTerm::Binding(name.into()), value_type);
        let read = if version.is_exact_read() && !selects_at(&entry, value_type) {
            SyntaxTerm::Exact(Box::new(read))
        } else {
            read
        };
        return Some((
            SyntaxTerm::Let {
                name: name.into(),
                click_type: field.click_type.clone(),
                value: Box::new(witness),
                body: Box::new(SyntaxTerm::Old(Box::new(read))),
            },
            value_type,
        ));
    }
    // A checked read of a caller's cell the path leaves unchanged reads it at
    // the function-entry version (`ProgramPoint::entry_integer_version`): it
    // is that cell's entry value, spelled at the entry state.
    if !boolean
        && !version.is_exact_read()
        && let Some(kind) = crate::kernel::LoadKind::of_type(value_type)
        && state
            .program_point()
            .entry_integer_version(pointer, kind)
            .as_ref()
            == Some(version)
        && let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
    {
        let (expression, ty) = place(&entry)?;
        return Some((SyntaxTerm::Old(Box::new(expression)), ty));
    }
    use crate::surface::proof::raise_lower_audit::note_reason;
    // Spelling the place can raise nested reads, which consult the recorded
    // points again; release the borrow before spelling.
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let Some(selector) = points.point_name(version.read_version_id()?) else {
            note_reason(|| "point read: its version point has no name".to_string());
            return None;
        };
        let Some(recorded) = points.get_exact(selector) else {
            note_reason(|| "point read: its named point has no recorded state".to_string());
            return None;
        };
        Some((selector.clone(), recorded.clone()))
    })?;
    let recorded = &recorded;
    let selector = &selector;
    {
        if !selects_version(recorded) {
            note_reason(|| {
                "point read: the recorded state at its point selects another version".to_string()
            });
            return None;
        }
        let Some((mut expression, ty)) = expression(recorded) else {
            note_reason(|| "point read: no place spells its cell at its point".to_string());
            return None;
        };
        qualify_recorded_load_pointer(&mut expression, selector, pointer);
        Some((
            SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(expression),
            },
            ty,
        ))
    }
}

/// The cell can predate the call that returned its address. Keep the
/// memory at the selected point, but name that pointer at its own call's
/// exit if the selected snapshot does not yet (or no longer) name it.
fn qualify_recorded_load_pointer(
    read: &mut SyntaxTerm,
    selector: &ProgramPointSelector,
    address: &Address,
) {
    let read = match read {
        SyntaxTerm::Exact(inner) => inner.as_mut(),
        other => other,
    };
    let SyntaxTerm::MemoryLoad { pointer, .. } = read else {
        return;
    };
    let SyntaxTerm::RegionResult(region) = pointer.as_ref() else {
        return;
    };
    let Some((call, result)) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let parent = region.completion_call();
        let index = points
            .result_region_index(parent.as_ref().map_or(region, |(call, _)| call))
            .ok()?;
        let held = match &parent {
            Some((_, slot)) if points.records_call_snapshots() => points
                .call_results_at(selector)
                .and_then(|calls| calls.completion(index, *slot)),
            None if points.result_uses_snapshot(index) => points
                .call_results_at(selector)
                .and_then(|calls| calls.get(&index)),
            _ => return None,
        };
        if held
            .and_then(|v| v.value().pointer())
            .is_some_and(|p| p.address() == address)
        {
            return None;
        }
        // The point is the collecting call's exit. Only the value inside
        // `at` includes the projection onto the suspended invocation.
        Some(match parent {
            Some((call, _)) => (points.source_call_region(call), region.clone()),
            None => {
                let call = points.source_call_region(region.clone());
                (call.clone(), call)
            }
        })
    }) else {
        return;
    };
    **pointer = SyntaxTerm::At {
        selector: ProgramPointRef {
            region: call,
            kind: ProgramPointKind::Exit,
        }
        .into(),
        expression: Box::new(SyntaxTerm::RegionResult(result)),
    };
}

fn scalar_read_in_state(read: &WrittenMachineRead, state: &ExecutionState) -> bool {
    let (_, pointer, kind) = read.written_read_parts();
    crate::kernel::canonical_read_at(&state.program_point(), pointer, kind) == *read
}

// Unsigned division and remainder use the usual C conversion of both
// operands when either operand is uint32. Keep an explicit state outside
// the cast so reconstruction never silently changes which memory is read.
fn synthesize_uint32_operand(expression: SyntaxTerm) -> Option<SyntaxTerm> {
    synthesize_observation_operand(expression, ProgramType::UInt32)
}

/// `expression` converted to `int32`, inside its program point selector: the
/// signed counterpart of [`synthesize_uint32_operand`].
fn synthesize_int32_operand(expression: SyntaxTerm) -> Option<SyntaxTerm> {
    synthesize_observation_operand(expression, ProgramType::Int32)
}

fn variable_spells_uint64(
    term: &KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> bool {
    let crate::kernel::KernelTermNode::Variable(variable) = term.node() else {
        return false;
    };
    if let Some(name) = state.locals().names_holding_variable(*variable).next() {
        return state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::UInt64);
    }
    crate::surface::diagnostics::describe_parameter_machine_operand(
        MachineOperandView::Shared(term),
        parameter_binding,
    )
    .is_some_and(|name| {
        parameter_binding.parameters.iter().any(|parameter| {
            parameter.name() == name
                && parameter.interface_type().to_kernel_type() == ProgramType::UInt64
        })
    })
}

/// Whether the raised expression has type `uint32`. Follow the same local
/// and parameter names as the raiser before inspecting casts and arithmetic.
/// Each name lookup examines one local or parameter.
fn bitvector_spells_uint32(
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> bool {
    if let Some(variable) = term.variable()
        && bound_variables.contains_key(variable)
    {
        return false;
    }
    if term.word32_constant().is_some() {
        return false;
    }
    if let Some(name) = names_holding_view(state.locals(), term).next() {
        return state
            .locals()
            .get(name)
            .is_some_and(|value| value.program_type() == ProgramType::UInt32);
    }
    if let Some(name) =
        crate::surface::diagnostics::describe_parameter_machine_operand(term, parameter_binding)
    {
        return parameter_binding.parameters.iter().any(|parameter| {
            parameter.name() == name && parameter.interface_type() == InterfaceType::UInt32
        });
    }
    match term.binary() {
        Some((
            MachineIntegerType::Int32,
            MachineBinaryOp::Add
            | MachineBinaryOp::Subtract
            | MachineBinaryOp::Multiply
            | MachineBinaryOp::Divide
            | MachineBinaryOp::Remainder,
            [left, right],
        )) => {
            bitvector_spells_uint32(left, parameter_binding, state, bound_variables)
                || bitvector_spells_uint32(right, parameter_binding, state, bound_variables)
        }
        Some((
            MachineIntegerType::UInt32,
            MachineBinaryOp::Divide | MachineBinaryOp::Remainder,
            _,
        )) => true,
        // A conversion to `uint32`, spelled `x as uint32`.
        _ => matches!(
            term.cast(),
            Some((
                MachineCastSpelling::Generic,
                _,
                MachineIntegerType::UInt32,
                _
            ))
        ),
    }
}

/// A population's count at function entry, which the kernel holds as an
/// opaque symbol, is spelled `old(count(R(anchor, _, ...)))`; one a lock
/// acquired is spelled `at(<the lock's region>.exit, count(...))`. A fact the
/// kernel records about it, such as the bound a consumed member places on
/// it, then has a source spelling and can be cited. One exact member's entry
/// count is spelled with every argument of the member in order,
/// `old(count(R(a, k)))`.
fn synthesize_population_entry_count(
    variable: Variable,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    if let Some(entry) = state.population_entry_count(variable)
        && let Some(member) = &entry.member
    {
        // A member count a lock acquired is not its entry value.
        if entry.acquired {
            return None;
        }
        let arguments = member
            .iter()
            .map(|value| {
                synthesize_surface_resource_argument(
                    value.into(),
                    parameter_binding,
                    state,
                    &BTreeMap::new(),
                )
            })
            .collect::<Option<Vec<_>>>()?;
        return Some(SyntaxTerm::Old(Box::new(SyntaxTerm::ResourceCount(
            Box::new(ResourceClause::Declared {
                type_schema: None,
                resource_type_arguments: Vec::new(),
                resource_arguments: Vec::new(),
                access: ResourceAccessMode::Own,
                kind: ResourceKind::Token,
                name: entry.family.to_string(),
                arguments,
                parameter_types: Vec::new(),
            }),
        ))));
    }
    let population = state.population_with_entry_count(variable)?;
    let anchor = population.arguments().only_pointer()?;
    // An authority is indexed by the whole pointer. A byte offset loses
    // the subobject bounds of a member such as &record->field.
    let anchor = synthesize_bounded_member_pointer(
        anchor.shared(),
        anchor.address(),
        parameter_binding,
        state,
        &BTreeMap::new(),
    )
    .or_else(|| raise_whole_pointer(anchor, parameter_binding, state, &BTreeMap::new()))?;
    let wildcards = population.population_arity().map_or(0, |arity| arity - 1);
    let arguments = std::iter::once(anchor)
        .chain(std::iter::repeat_n(SyntaxTerm::ResourceWildcard, wildcards))
        .collect();
    let count = SyntaxTerm::ResourceCount(Box::new(ResourceClause::Declared {
        type_schema: None,
        resource_type_arguments: Vec::new(),
        resource_arguments: Vec::new(),
        access: ResourceAccessMode::Own,
        kind: ResourceKind::Token,
        name: population.family().to_string(),
        arguments,
        parameter_types: Vec::new(),
    }));
    // A total a lock acquired is the count once the lock returns, where its
    // control holds the population's authority: the exit of the region the
    // lock started at.
    if let Some(point) = state.population_count_acquired_point(variable) {
        return SYNTHESIS_RECORDED_POINTS.with(|slot| {
            Some(SyntaxTerm::At {
                selector: slot
                    .borrow()
                    .as_ref()?
                    .acquired_total_point(variable, point)?,
                expression: Box::new(count),
            })
        });
    }
    Some(SyntaxTerm::Old(Box::new(count)))
}

fn synthesize_call_capture(
    state: &ExecutionState,
    name: &crate::kernel::BindingName,
) -> Option<SyntaxTerm> {
    if !name
        .local_id()
        .is_some_and(crate::kernel::LocalBindingId::is_temporary)
    {
        return None;
    }
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let value = state.locals().get(name)?;
        points
            .call_capture_expression(name, value, None)
            .or_else(|| {
                let selector = points.point_name(state.program_point_id()?)?;
                points.call_capture_expression(name, value, Some(selector))
            })
    })
}

fn synthesize_named_integer_local<'a>(
    state: &ExecutionState,
    mut holders: impl Iterator<Item = &'a crate::kernel::BindingName>,
) -> Option<SyntaxTerm> {
    if let Some(name) = holders
        .next()
        .filter(|name| has_surface_iterator_binding(name))
    {
        if name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
        {
            return synthesize_call_capture(state, name);
        }
        // A parameter is spelled by its source name, as everywhere else the
        // raiser names it; only a block local keeps its declaration's
        // identity, which a same-named parameter could otherwise shadow.
        let name = if name
            .local_id()
            .is_some_and(crate::kernel::LocalBindingId::is_parameter)
        {
            crate::surface::surface_parameter_binding(name)
        } else {
            surface_local_name(name)
        };
        return Some(program_operand(ProgramExpression::Variable(name)));
    }
    None
}

/// A retained word read carries its interpretation. Spell that exact typed
/// load, at the same selected state, instead of a signed load followed by
/// an unsigned cast (which introduces a different observation node).
fn synthesize_typed_word_read(
    memory: &crate::kernel::ProgramPoint,
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if memory.read_version_id().is_some() {
        return synthesize_point_read(
            memory,
            pointer,
            value_type,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    let read = crate::kernel::canonical_read_at(
        memory,
        pointer,
        crate::kernel::LoadKind::of_type(value_type)?,
    );
    let at_state = |state: &ExecutionState| {
        let address = synthesize_surface_pointer_expression(
            pointer,
            parameter_binding,
            state,
            bound_variables,
        );
        let Some(address) = address else {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                let variant = |text: String| {
                    text.split(|c: char| !c.is_alphanumeric())
                        .next()
                        .unwrap_or("")
                        .to_string()
                };
                format!(
                    "cell address unspelled: base {}, offset {}",
                    variant(format!("{:?}", pointer.base)),
                    variant(format!("{:?}", pointer.offset))
                )
            });
            return None;
        };
        Some(synthesize_memory_load(address, value_type))
    };
    if scalar_read_in_state(&read, state) {
        return at_state(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && scalar_read_in_state(&read, &entry)
    {
        return Some(SyntaxTerm::Old(Box::new(at_state(&entry)?)));
    }
    let (selector, recorded) = recorded_point_of_load(&read)?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(at_state(&recorded)?),
    })
}

fn synthesize_retained_sequence_element(
    value: &crate::kernel::RetainedProgramValue,
    parameters: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match value.producer_root() {
        Some(root) => raise_kernel_term(&root, parameters, state, bound),
        None => synthesize_surface_sequence_element(value.old_form(), parameters, state, bound),
    }
}

fn synthesize_surface_sequence_element(
    value: &ProgramValue,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    match value {
        ProgramValue::Int32(_) | ProgramValue::UInt64(_) => {
            let (_, word) = value.written_integer_operand()?;
            raise_written_word(word, parameter_binding, state, bound)
        }
        _ => synthesize_surface_value_in_scope(value, parameter_binding, state, bound),
    }
}

fn synthesize_surface_sequence(
    value: &crate::kernel::SequenceTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("sequence")?;
    Some(match value.node().as_ref() {
        crate::kernel::SequenceTermNode::Literal(values) => SyntaxTerm::SequenceLiteral(
            (0..values.len())
                .map(|index| match values.retained_element(index) {
                    Some(value) => {
                        synthesize_retained_sequence_element(value, parameter_binding, state, bound)
                    }
                    None => synthesize_surface_sequence_element(
                        values.get(index)?,
                        parameter_binding,
                        state,
                        bound,
                    ),
                })
                .collect::<Option<Vec<_>>>()?,
        ),
        crate::kernel::SequenceTermNode::Concat(left, right) => SyntaxTerm::SequenceConcat(
            Box::new(synthesize_surface_sequence(
                left,
                parameter_binding,
                state,
                bound,
            )?),
            Box::new(synthesize_surface_sequence(
                right,
                parameter_binding,
                state,
                bound,
            )?),
        ),
    })
}

/// An integer read of a pointer, `p as uint64`.
fn raise_integer_address(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // `p as uint64`. The pointer may have only a Surface spelling,
    // such as a call's `region(N).result`; then the cast wraps it.
    let cast = |expression| ProgramExpression::Cast {
        expression: Box::new(expression),
        target_type: ProgramType::UInt64,
        integer_mode: crate::kernel::IntegerCastMode::Standard,
        pointee_struct_size: None,
        pointee_volatile: false,
        pointee_constant: false,
        explicit_qualification: false,
    };
    let expression = if let Some(operand) = pointer.shared().integer_address_root() {
        raise_integer_address_pointer(operand, parameter_binding, state, bound_variables)?
    } else if let Some(field) = synthesize_pointer_model_field(pointer, None, state) {
        field
    } else {
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?
    };
    Some(match expression {
        SyntaxTerm::ProgramExpression(pointer) => SyntaxTerm::ProgramExpression(cast(pointer)),
        operand => SyntaxTerm::CUnary {
            operand: Box::new(operand),
            op: CUnaryOp::Cast(CastShape::new(
                ProgramType::UInt64,
                crate::kernel::IntegerCastMode::Standard,
            )),
        },
    })
}

/// The source conversion of an integer-derived address, with its bits
/// read at their recorded point.
fn raise_integer_address_pointer(
    root: &KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let word = MachineOperandView::Shared(root);
    let masked = match word.binary() {
        Some((_, MachineBinaryOp::BitwiseAnd, [left, right]))
            if left.written_literal_bits().is_some() =>
        {
            Some((right, true))
        }
        Some((_, MachineBinaryOp::BitwiseAnd, [left, right]))
            if right.written_literal_bits().is_some() =>
        {
            Some((left, false))
        }
        _ => None,
    };
    let expression = raise_written_word(word, parameter_binding, state, bound_variables)?;
    if let Some((operand, mask_on_left)) = masked
        && let SyntaxTerm::BitwiseAnd(left, right) = &expression
    {
        let (source, mask) = if mask_on_left {
            (right, left)
        } else {
            (left, right)
        };
        if matches!(source.as_ref(), SyntaxTerm::RegionResult(_)) {
            // A cast needs a C operand. A local assigned the call result
            // names the same word at the point where the local holds it.
            let key = match operand {
                MachineOperandView::Shared(_) => {
                    crate::kernel::RecordedInteger::Leaf(operand.written_leaf()?)
                }
            };
            let (selector, local) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let slot = slot.borrow();
                let (selector, name, _) =
                    slot.as_ref()?.point_naming_recorded(key, |name, state| {
                        !name
                            .local_id()
                            .is_some_and(crate::kernel::LocalBindingId::is_temporary)
                            && has_surface_iterator_binding(name)
                            && state
                                .locals()
                                .get(name)
                                .is_some_and(|held| held.program_type() == ProgramType::UInt64)
                    })?;
                Some((
                    selector.clone(),
                    program_operand(ProgramExpression::Variable(surface_local_name(name))),
                ))
            })?;
            let local = Box::new(local);
            let (left, right) = if mask_on_left {
                (mask.clone(), local)
            } else {
                (local, mask.clone())
            };
            return Some(SyntaxTerm::At {
                selector,
                expression: Box::new(synthesize_observation_operand(
                    SyntaxTerm::BitwiseAnd(left, right),
                    ProgramType::Opaque.ptr(),
                )?),
            });
        }
    }
    // Keep a literal mask and its pointer cast at the recorded word read.
    let mask_on_left =
        masked.and_then(|(operand, left)| operand.written_read_point().map(|_| left));
    synthesize_integer_pointer_cast(
        expression,
        ProgramType::Opaque.ptr(),
        mask_on_left,
        None,
        false,
    )
}

/// Results, binders and 32-bit literals take precedence over names of holdings.
fn raise_word_leaf(
    term: MachineOperandView<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if let Some(variable) = term.variable() {
        if let Some(result) = synthesis_result_variable(*variable) {
            return Some(result);
        }
        if let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
        {
            return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                name.into(),
            )));
        }
    }
    if let MachineOperandView::Shared(root) = term
        && let Some((spelling @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32), _)) =
            term.written_literal_bits()
    {
        return Some(raise_literal_at(root, spelling));
    }
    None
}

/// The holding that names a machine integer before its structure is
/// spelled, in the old chain's order: a live local, the parameter it was
/// passed as, a proof binder, a read event, a call step, a recorded call's
/// result, a local aggregate field, a reference-state local, a recorded
/// local, the newest recorded cell (spelled there by `spell_at_cell`), or a
/// population entry count. `None` when nothing holds it; `Some(None)` when
/// the selected holding refuses it.
fn synthesize_bitvector_holding(
    term: MachineOperandView<'_>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    spell_at_cell: impl FnOnce(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<Option<SyntaxTerm>> {
    if let Some(named) =
        synthesize_named_integer_local(state, names_holding_view(state.locals(), term))
    {
        return Some(Some(named));
    }
    // The term is the value a parameter was passed. No local holds it now, or
    // the search above would have named it, so if that parameter is a local
    // of this state it has been reassigned, and its bare name means the new
    // value; the passed value is the parameter read at function entry.
    // Naming it by the bare name printed `n <= n` for the invariant
    // `n <= at(loop.entry, n)` in a loop that counts `n` down, which lowers
    // to a different proposition, and `both` then refused to split a bundle
    // whose text did not match its goal.
    if let Some(name) =
        crate::surface::diagnostics::describe_parameter_machine_operand(term, parameter_binding)
    {
        return Some(Some(parameter_value_spelling(name, state)));
    }
    if let Some(variable) = term.variable()
        && let Some(name) = proof_binder_name(*variable)
    {
        return Some(Some(SyntaxTerm::ProgramExpression(
            ProgramExpression::Variable((name).into()),
        )));
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_scalar(term))
    {
        return Some(Some(SyntaxTerm::RegionResult(region)));
    }
    if let Some(results) = &state.step_results {
        let result = match term {
            MachineOperandView::Shared(root) => results
                .step_holding_kernel_integer(root)
                .map(call_step_result),
        };
        if let Some(result) = result {
            return Some(result);
        }
    }
    if let Some(result) =
        SYNTHESIS_RECORDED_POINTS.with(|slot| slot.borrow().as_ref()?.call_scalar_expression(term))
    {
        return Some(Some(result));
    }
    if let Some(field) = synthesize_local_aggregate_field(term, state) {
        return Some(Some(field));
    }
    if let Some(retained_state) = synthesize_state_local(term) {
        return Some(Some(retained_state));
    }
    if let Some(recorded) = synthesize_recorded_local(term) {
        return Some(Some(recorded));
    }
    if let Some(recorded) = synthesize_recorded_cell_value_with(term, spell_at_cell) {
        return Some(Some(recorded));
    }
    if let Some(variable) = term.variable()
        && let Some(count) = synthesize_population_entry_count(*variable, parameter_binding, state)
    {
        return Some(Some(count));
    }
    None
}

/// Restore explicit calls in invariant-body goals so their defining equations
/// can be opened by ordinary `unfold`. Array states are named only when
/// they are exactly the current or function-entry state; no frame search
/// or memory-content comparison is used to choose the spelling.
fn synthesize_surface_call<'a>(
    name: &str,
    values: impl IntoIterator<Item = &'a crate::kernel::PureFunctionArgument>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_surface_call_with_inputs(
        name,
        values,
        crate::kernel::KernelTermImport::argument,
        parameter_binding,
        state,
        bound_variables,
    )
}

#[inline(never)]
fn synthesize_surface_call_with_inputs<T>(
    name: &str,
    values: impl IntoIterator<Item = T>,
    mut argument: impl FnMut(&mut crate::kernel::KernelTermImport, T) -> crate::kernel::KernelTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("function-call")?;
    let mut importer = crate::kernel::KernelTermImport::default();
    let arguments = values
        .into_iter()
        .map(|value| {
            if !consume_surface_synthesis_work("function-argument") {
                return None;
            }
            Some(argument(&mut importer, value))
        })
        .collect::<Option<Vec<_>>>()?;
    raise_call(
        name,
        &arguments,
        SynthesisInputs::new(parameter_binding, state, bound_variables),
    )
}

/// Name the originating view when the argument retained a recorded point.
fn synthesize_at_program_point(
    point: &crate::kernel::ProgramPoint,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let matches = |state: &ExecutionState| state.program_point().names_read_view(point);
    if matches(state) {
        return raise(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && matches(&entry)
    {
        return Some(SyntaxTerm::Old(Box::new(raise(&entry)?)));
    }
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let Some((selector, state)) = points.point_naming_read(point) else {
            // Name which of the lookup's three steps missed: two indexed
            // lookups, made only while the audit collects reasons.
            crate::surface::proof::raise_lower_audit::note_decline(|| {
                match point.id().and_then(|id| points.point_name(id)) {
                    None => "point read: its version point has no name",
                    Some(selector) if points.get_exact(selector).is_none() => {
                        "point read: its named point has no recorded state"
                    }
                    Some(_) => {
                        "point read: the recorded state at its point selects another version"
                    }
                }
                .to_string()
            });
            return None;
        };
        Some((selector.clone(), state.clone()))
    })?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(raise(&recorded)?),
    })
}

fn synthesize_at_read_origin(
    point: &crate::kernel::ProgramPoint,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    if point.id().is_some() {
        synthesize_at_program_point(point, state, raise)
    } else {
        synthesize_at_memory(&point.seen_memory(), state, raise)
    }
}

/// An array argument at the first name of the point it is read at. Assigning
/// the pointer makes no point, so the state and the point's later names can
/// have lost it. Kept out of the recursive raiser's stack frame.
#[inline(never)]
fn synthesize_at_first_point(
    point: &crate::kernel::ProgramPoint,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let first = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let (selector, recorded) = slot.as_ref()?.first_point_naming_read(point)?;
        Some((selector.clone(), recorded.clone()))
    });
    let Some((selector, recorded)) = first else {
        return synthesize_at_read_origin(point, state, raise);
    };
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(raise(&recorded)?),
    })
}

/// A state-bearing argument selects its memory by identity. An intermediate
/// recorded state is as explicit as `old`; no timeline or frame search is
/// needed to recover that state's source selector.
fn synthesize_at_memory(
    memory: &crate::kernel::SharedMemory,
    state: &ExecutionState,
    raise: impl Fn(&ExecutionState) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    if *memory == crate::kernel::intern_memory_ref(state.memory()) {
        return raise(state);
    }
    if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
        && *memory == crate::kernel::intern_memory_ref(entry.memory())
    {
        return Some(SyntaxTerm::Old(Box::new(raise(&entry)?)));
    }
    let (selector, recorded) = SYNTHESIS_RECORDED_POINTS
        .with(|slot| {
            let slot = slot.borrow();
            let (selector, recorded) = slot.as_ref()?.point_reading_memory(memory)?;
            Some((selector.clone(), recorded.clone()))
        })
        .or_declined(|| "memory read: no recorded point holds its memory".to_string())?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(raise(&recorded)?),
    })
}

fn synthesize_legacy_call_argument(
    value: &crate::kernel::PureFunctionArgument,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::kernel::PureFunctionArgumentView as Argument;
    // The returned value is `result` wherever it is passed, as the contract
    // writes it.
    let argument = value.view();
    if let Argument::Program(_) | Argument::Machine(_) = argument {
        let root = crate::kernel::KernelTermImport::default().argument(value);
        let root = match root.node() {
            crate::kernel::KernelTermNode::ProgramParameter { operand } => operand.clone(),
            _ => root,
        };
        if let Some(result) = synthesis_result_term(&root) {
            return Some(result);
        }
    }
    Some(match argument {
        // As `raise_call_argument`: a proof name, the literal `0` for null,
        // or else the pointer itself.
        Argument::Program(value @ ProgramValue::Pointer(pointer)) => {
            if let Some(name) = pointer_names::native_name(value) {
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into()))
            } else if pointer.address() == &Address::null() {
                SyntaxTerm::IntegerLiteral("0".into())
            } else {
                synthesize_surface_value_in_scope(value, parameter_binding, state, bound_variables)?
            }
        }
        Argument::Program(ProgramValue::Bool(word)) => {
            synthesize_retained_bool(word, parameter_binding, state, bound_variables)?
        }
        Argument::Program(value @ (ProgramValue::Float32(_) | ProgramValue::Float64(_)))
            if crate::surface::diagnostics::exact_float_literal_spelling(value).is_some() =>
        {
            SyntaxTerm::ProgramExpression(ProgramExpression::value(value.clone()))
        }
        // A word carries its own width. A computed pointer address or tag
        // lowers from its numeric operand. A complete pointer word has an
        // independent identity that a spelling of the number would lose.
        Argument::Program(value)
            if !matches!(value, ProgramValue::PointerInteger(record) if record.is_opaque_word())
                && let Some((_, word)) = value.numeric_value().written_integer_operand() =>
        {
            let raised = raise_written_word(word, parameter_binding, state, bound_variables)?;
            // As `raise_call`: an `int32` literal argument is written bare.
            unsuffixed_int32_literal(&raised).unwrap_or(raised)
        }
        Argument::Machine(value) => raise_operand_word(
            Some(value.ty()),
            MachineOperandView::Shared(value.written_producer()),
            parameter_binding,
            state,
            bound_variables,
        )?,
        Argument::Integer(value) => {
            synthesize_surface_integer(value, parameter_binding, state, bound_variables)?
        }
        Argument::Algebraic(value) => {
            synthesize_surface_algebraic(value, parameter_binding, state, bound_variables)?
        }
        // A substituted call can retain its written array slot. Project that
        // slot to the same state-bearing operand as a freshly lowered call.
        Argument::ArrayRef {
            pointer: ProgramValue::Pointer(_),
            ..
        } => {
            let root = crate::kernel::KernelTermImport::default().argument(value);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)?
        }
        _ => return None,
    })
}

// Invert the parser's row-major flattening for both aggregate fields and
// static arrays. An out-of-range offset must not wrap to a different cell.
fn synthesize_shaped_element(
    base: SyntaxTerm,
    lowered_base: ProgramExpression,
    mut index: u32,
    array_type: ProgramType,
) -> Option<SyntaxTerm> {
    let shape = array_type.array_shape()?;
    let mut indexes = vec![ProgramExpression::value(int32(0)); shape.len()];
    for (slot, &dimension) in indexes.iter_mut().zip(&shape).rev() {
        *slot = ProgramExpression::value(int32(index.checked_rem(dimension)?));
        index /= dimension;
    }
    if index != 0 {
        return None;
    }
    let offset = crate::surface::parser::flatten_array_indices(
        indexes.clone(),
        &array_type.index_strides()?,
    );
    Some(SyntaxTerm::ArrayIndex {
        base: Box::new(base),
        indexes: indexes
            .into_iter()
            .map(SyntaxTerm::ProgramExpression)
            .collect(),
        array_type,
        lowered: ProgramExpression::Index(
            Box::new(crate::surface::parser::flattened_array_base(
                lowered_base,
                array_type,
            )),
            Box::new(offset),
        ),
    })
}

/// A local aggregate's field or element that holds `term`, spelled as that
/// field. The cell is the one the term's provenance names: inside a
/// recorded cell's spelling, the cell that held the term at that point;
/// otherwise the cell a load term reads. One slot lookup and one search of
/// that aggregate's fields place it; no aggregate local or field is walked.
fn synthesize_local_aggregate_field(
    term: MachineOperandView<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let recorded = SYNTHESIS_RECORDED_HOLDING_CELL.with(|slot| {
        slot.borrow()
            .as_ref()
            .filter(|(fingerprint, _)| {
                Some(*fingerprint) == crate::kernel::held_operand_fingerprint(term)
            })
            .map(|(_, cell)| cell.clone())
    });
    let cell = match (recorded, term) {
        (Some(cell), _) => cell,
        (None, MachineOperandView::Shared(_)) => term.written_read_point()?.1,
    };
    let (name, field, index) = state.locals().aggregate_element_at(&cell)?;
    let ExpressionOutcome::Value(value) = state.memory().load(&cell) else {
        return None;
    };
    if !crate::kernel::value_holds_operand(&crate::kernel::ExecutionValue::Native(value), term) {
        return None;
    }
    let element_count = field
        .program_type()
        .flat_array_parts()
        .map_or(1, |(_, length)| length);
    let base = ProgramExpression::Variable(surface_local_name(name));
    let lowered_pointer = owner_field_pointer(&base, field.offset());
    let field_expression = SyntaxTerm::Field {
        base: Box::new(SyntaxTerm::ProgramExpression(base)),
        field: field.name().to_string(),
        field_type: None,
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(lowered_pointer),
            value_type: field.program_type(),
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset(),
    };
    if element_count == 1 {
        Some(field_expression)
    } else if let ProgramType::Array(..) = field.program_type() {
        let SyntaxTerm::Field { lowered, .. } = &field_expression else {
            unreachable!()
        };
        let lowered = lowered.clone();
        synthesize_shaped_element(field_expression, lowered, index, field.program_type())
    } else {
        Some(SyntaxTerm::Index(
            Box::new(field_expression),
            Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                int32(index),
            ))),
        ))
    }
}

pub(super) fn bitvector_term_is_load_free(term: &crate::kernel::KernelTerm) -> bool {
    pointer_indices::load_free(crate::kernel::MachineOperandView::Shared(term))
}

/// `p[index]` for a read of an element of the object a pointer parameter
/// still names, when the parameter's declared element type is the read's.
fn synthesize_parameter_indexed_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("parameter-index")?;
    parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            let base = argument.pointer_literal()?;
            if pointer.base != base.base
                || parameter.pointee_struct_layout().is_some()
                || parameter.interface_type().pointee_type()?.to_kernel_type() != value_type
                || !parameter_names_its_argument(
                    &crate::surface::surface_parameter_binding(parameter.binding_name()),
                    argument,
                    state,
                )
            {
                return None;
            }
            let index = synthesis_element_index(pointer, base, value_type.byte_width())?;
            if !pointer_indices::byte_index_is_load_free(index.operand_view()) {
                return None;
            }
            let index = pointer_indices::raise(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?;
            // A wider element's index lowers scaled at its own width, so
            // only a byte read keeps index arithmetic in the subscript.
            if value_type != ProgramType::UInt8
                && crate::surface::parser::has_arithmetic_spine(&index)
            {
                return None;
            }
            let base = parameter_pointer_name(parameter, argument);
            Some(SyntaxTerm::Index(
                Box::new(
                    qualify_program_index(&base, parameter_binding)
                        .unwrap_or_else(|| program_operand(base)),
                ),
                Box::new(unsuffixed_int32_literal(&index).unwrap_or(index)),
            ))
        })
}

fn synthesize_local_indexed_load(
    pointer: &Address,
    kind: crate::kernel::LoadKind,
    exact_element: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("local-index")?;
    state.locals().object_values().find_map(|(name, value)| {
        let view = value.pointer()?;
        let base = view.address();
        if is_materialized_address(base)
            || name == &crate::kernel::CONTRACT_RESULT
            || matches!(
                view.object_class(),
                Some(crate::kernel::effective_type::CAccessClass::Struct(_))
            )
        {
            return None;
        }
        // `local[index]` is the C spelling only when the local is the base
        // the address was formed from: the address is the local's own offset
        // plus an index. Two unrelated pointers into one symbolic block (a
        // struct-pointer local and an array it points to, both external)
        // also have a numeric difference, but indexing the local by it names
        // a different C expression, one that reads the local as an `int32`
        // array and lowers to a different address term.
        if pointer.base != base.base
            || !(matches!(base.offset.view(), OffsetView::Constant(0))
                || matches!(pointer.offset.view(), OffsetView::Add(left, right)
                    if left == &base.offset || right == &base.offset))
        {
            return None;
        }
        let element_type = view.program_type().pointee_type()?;
        if crate::kernel::LoadKind::of_type(element_type) != Some(kind)
            || exact_element.is_some_and(|exact| exact != element_type)
        {
            return None;
        }
        let element_width = element_type.byte_width();
        let index = synthesis_element_index(pointer, base, element_width)?;
        // This candidate is for ordinary `local[index]` forms. If the
        // derived index itself reads memory, trying to synthesize that load
        // can rediscover another local-relative form with a still larger
        // index indefinitely. More specific field and pointer forms are
        // tried by the surrounding reconstruction logic.
        if !pointer_indices::load_free(index.operand_view()) {
            return None;
        }
        let base = ProgramExpression::Variable(surface_local_name(name));
        Some(SyntaxTerm::Index(
            Box::new(
                qualify_program_index(&base, parameter_binding)
                    .unwrap_or_else(|| program_operand(base)),
            ),
            Box::new(pointer_indices::raise(
                index.operand_view(),
                parameter_binding,
                state,
                bound_variables,
            )?),
        ))
    })
}

fn synthesize_parameter_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_parameter_field_load_matching(pointer, Some(value_type), parameter_binding, state)
}

fn synthesize_parameter_field_load_matching(
    pointer: &Address,
    value_type: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    // A field load is a constant number of elements from its parameter's
    // argument, so the naming index selects, in order, the arguments with the
    // load's block and symbolic offset; without it, every parameter is tried.
    let candidates: Box<
        dyn Iterator<
            Item = (
                &crate::languages::interface::ImportedParameter,
                &ProgramExpression,
            ),
        >,
    > = match parameter_binding.naming {
        Some(naming) => Box::new(naming.pointer_roots(pointer)),
        None => Box::new(
            parameter_binding
                .parameters
                .iter()
                .zip(parameter_binding.arguments),
        ),
    };
    for (parameter, argument) in candidates {
        // Once the function reassigns the parameter, its bare name points
        // elsewhere: `p->field` would read through the new pointer.
        if !parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        ) {
            continue;
        }
        let (Some(layout), Some(base)) = (parameter.struct_layout(), argument.pointer_literal())
        else {
            continue;
        };
        let Some(element_offset) = pointer
            .shared_element_index_from_base_with_width(base, 4)
            .and_then(|offset| offset.operand_view().word32_constant())
        else {
            continue;
        };
        let offset_bytes = element_offset.checked_mul(4)?;
        // An embedded record can put a scalar between the outer
        // record's field starts. Keep its full path at the original offset.
        if let Some(ty) = value_type
            && layout
                .scalar_field_at_byte_offset(offset_bytes)
                .is_some_and(|(name, ..)| name.contains('.'))
        {
            let base = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
                parameter.binding_name(),
            ));
            if let Some((field, _)) = scalar_field_read_at_offset(layout, base, offset_bytes, ty) {
                return Some(field);
            }
        }
        let Some((field_name, field)) = layout
            .fields()
            .iter()
            .find(|(_, field)| field.offset().bytes() == Some(offset_bytes))
        else {
            continue;
        };
        let declared_type = field.interface_type().to_kernel_type();
        if !value_type.map_or_else(|| declared_type.is_pointer(), |ty| ty == declared_type) {
            continue;
        }
        let value_type = declared_type;
        let base = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
            parameter.binding_name(),
        ));
        let field_pointer = owner_member_pointer(&base, field);
        return Some(SyntaxTerm::Field {
            base: Box::new(program_operand(base)),
            field: field_name.clone(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(field_pointer),
                value_type,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: offset_bytes.into(),
        });
    }
    None
}

/// The field read a struct-pointer local performs at `pointer`, spelled
/// `local->field`, when the installed local layout scope knows the local's
/// struct and this state holds the local's pointer value.
fn synthesize_local_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_local_field_load_matching(pointer, Some(value_type), parameter_binding, state)
}

fn synthesize_local_field_load_matching(
    pointer: &Address,
    value_type: Option<ProgramType>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    for owner in struct_owners(parameter_binding, state) {
        // Compare each field's address with the load's pointer directly: an
        // object reached through an opaque `void *` keeps a byte-scaled
        // offset that element arithmetic over the struct width would miss.
        let Some((field_name, field)) = owner.layout.fields().iter().find(|(_, field)| {
            let field_pointer = owner.pointer.offset_by_layout(field.offset());
            field_pointer.base == pointer.base
                && crate::kernel::offsets_have_same_canonical_form(
                    &field_pointer.offset,
                    &pointer.offset,
                )
        }) else {
            continue;
        };
        let declared_type = field.interface_type().to_kernel_type();
        if !value_type.map_or_else(|| declared_type.is_pointer(), |ty| ty == declared_type) {
            continue;
        }
        let value_type = declared_type;
        return Some(SyntaxTerm::Field {
            base: Box::new(SyntaxTerm::ProgramExpression(owner.base.clone())),
            field: field_name.clone(),
            field_type: Some(field.interface_type()),
            lowered: ProgramExpression::TypedLoad {
                pointer: Box::new(owner_member_pointer(&owner.base, field)),
                value_type,
                volatile: false,
                pointee_constant: field.pointee_is_constant(),
                access_class: None,
                source: Default::default(),
            },
            offset_bytes: field.offset(),
        });
    }
    None
}

/// A field read spelled through a struct-pointer parameter or, failing
/// that, through a struct-pointer local of the function under proof.
fn synthesize_struct_field_load(
    pointer: &Address,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_parameter_field_load(pointer, value_type, parameter_binding, state)
        .or_else(|| synthesize_local_field_load(pointer, value_type, parameter_binding, state))
        .or_else(|| synthesize_prepared_parameter_field_load(pointer, value_type))
}

/// The call result naming `pointer`, or an address displaced from one: the
/// result a call returned into `state`, or one the proof's recorded points
/// name.
fn call_result_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // A slice result names its data pointer only as `R.as_ptr()`
    // (`slices::slice_data_pointer`).
    if let Some(results) = &state.step_results
        && let Some(expression) = state_call_result(results.keyed_by_address(pointer), |value| {
            value
                .pointer()
                .is_some_and(|held| held.address() == pointer && !held.is_wide())
        })
    {
        return expression;
    }
    if let Some(expression) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .call_result_address_expression(pointer)
    }) {
        return Some(expression);
    }
    if !matches!(
        pointer.offset.view(),
        OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
    ) {
        return None;
    }
    // Keep the call as the base and use the index at its original machine
    // width. An exact lookup suffices for a call that introduced this base.
    let base = pointer.with_offset(AddressOffset::constant(0));
    let (region, width) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        let points = points.borrow();
        let points = points.as_ref()?;
        let region = points.call_result_naming_pointer(&base)?;
        let value = points.region_result_value(&region).ok()?;
        let result = value.value().pointer()?;
        // A record pointer's stride comes from its layout, not its scalar
        // carrier. This path raises indices over ordinary scalar pointees.
        if matches!(
            result.object_class(),
            Some(crate::kernel::effective_type::CAccessClass::Struct(_))
        ) {
            return None;
        }
        Some((region, result.program_type().pointee_width()?))
    })?;
    let index = synthesis_element_index(pointer, &base, width)?;
    Some(SyntaxTerm::Add(
        Box::new(SyntaxTerm::RegionResult(region)),
        Box::new(pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )?),
    ))
}

fn synthesize_typed_load(pointer: SyntaxTerm, value_type: ProgramType) -> SyntaxTerm {
    match pointer {
        SyntaxTerm::ProgramExpression(pointer) => {
            SyntaxTerm::ProgramExpression(typed_load_expression(pointer, value_type))
        }
        operand => synthesize_memory_load(operand, value_type),
    }
}

/// A read of an element of a spelled pointer whose declared type points at
/// `value_type` is written in source as `base[index]`: `base` itself reads
/// element zero and `base + index` the element `index`. Anything else is
/// handed back for a typed `load`.
fn source_element_read(
    pointer: SyntaxTerm,
    value_type: ProgramType,
) -> Result<SyntaxTerm, SyntaxTerm> {
    // Only a source place reads elements this way; a raw `load` base stays a
    // `load` of its own.
    let reads_elements = |base: &SyntaxTerm| {
        // A record subscript steps by the complete record layout. Only
        // use an element spelling when the declaration names this cell.
        // Subscripts on a copied parameter select its inline arrays.
        // A pointer field instead supplies the address of a separate load.
        !matches!(base, SyntaxTerm::MemoryLoad { .. })
            && !matches!(base, SyntaxTerm::Field { base, .. }
                if matches!(base.as_ref(), SyntaxTerm::RegionParameter { .. }))
            && spelled_load_type(base).and_then(|pointer| pointer.pointee_type())
                == Some(value_type)
    };
    match pointer {
        SyntaxTerm::Add(base, index) if reads_elements(&base) => Ok(SyntaxTerm::Index(base, index)),
        base if reads_elements(&base) => Ok(SyntaxTerm::Index(
            Box::new(base),
            Box::new(SyntaxTerm::IntegerLiteral("0".to_string())),
        )),
        pointer => Err(pointer),
    }
}

// Lower these reads through the selected memory, even when a program
// expression could also be interpreted as a by-value aggregate projection.
fn synthesize_memory_load(operand: SyntaxTerm, value_type: ProgramType) -> SyntaxTerm {
    let operand = match source_element_read(operand, value_type) {
        Ok(index) => return index,
        Err(operand) => operand,
    };
    SyntaxTerm::MemoryLoad {
        pointer: Box::new(operand),
        value_type,
        volatile: false,
        pointee_constant: false,
    }
}

/// The address `offset` bytes into the byte array `bytes`, as the address of a
/// `value_type`, and the value read there.
pub(super) fn synthesize_value_in_bytes(
    bytes: SyntaxTerm,
    offset: u64,
    value_type: ProgramType,
) -> Option<(SyntaxTerm, SyntaxTerm)> {
    let place = if offset == 0 {
        bytes
    } else {
        SyntaxTerm::Add(
            Box::new(bytes),
            Box::new(SyntaxTerm::ProgramExpression(
                crate::kernel::program_expression::uint64_literal(offset),
            )),
        )
    };
    let address = synthesize_observation_operand(place, value_type.ptr())?;
    Some((address.clone(), synthesize_memory_load(address, value_type)))
}

/// A guarded claim can retain a logical read through its null return value.
/// The return's name supplies the pointer type needed by the load.
fn synthesize_null_result_read(pointer: &Address, value_type: ProgramType) -> Option<SyntaxTerm> {
    if pointer != &Address::null() {
        return None;
    }
    let address = function_result_pointer_name(|result| result.address() == pointer)?;
    Some(synthesize_memory_load(address, value_type))
}

fn typed_load_expression(pointer: ProgramExpression, value_type: ProgramType) -> ProgramExpression {
    ProgramExpression::TypedLoad {
        pointer: Box::new(pointer),
        value_type,
        volatile: false,
        pointee_constant: false,
        access_class: None,
        source: Default::default(),
    }
}

/// The field of an aggregate local that `address` reads, spelled
/// `local.field`. Offset-based synthesis cannot name the local's distinct
/// block: its owner is the block's retained binding and its field the one the
/// local's declared layout places at that offset.
fn synthesize_owned_field_at_address(
    address: &Address,
    value_type: ProgramType,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let name: crate::kernel::BindingName = match &address.base {
        AddressBase::AutomaticLocal { binding, .. } => binding.clone().into(),
        block @ AddressBase::Concrete(_) => {
            crate::kernel::SymbolicMemory::named_local_binding(block)?
        }
        _ => return None,
    };
    let slot = state.locals().aggregate_object_pointer(&name)?;
    let layout = state.locals().aggregate_layout(&name)?;
    let Some(field) = layout.fields().iter().find(|field| {
        place_names_read_at(value_type, field.program_type())
            && slot.offset_by_layout(field.offset()) == *address
    }) else {
        return synthesize_owned_array_field_element(address, value_type, &name, slot, layout);
    };
    // The field's declaration spells the read; for a typed read it is
    // `value_type` itself.
    let value_type = field.program_type();
    if is_materialized_address(address) {
        return Some(synthesize_typed_load(
            synthesize_materialized_result(address)?,
            value_type,
        ));
    }
    let base = ProgramExpression::Variable(surface_local_name(&name));
    Some(SyntaxTerm::Field {
        base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
        field: field.name().to_string(),
        field_type: None,
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(owner_field_pointer(&base, field.offset())),
            value_type,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset(),
    })
}

/// `local.field[i]`: a read of element `i` of a one-dimensional scalar-array
/// member of an aggregate local, spelled as the source writes it. The owner
/// is the block's retained binding; the member is the one field whose bytes
/// in the local's declared layout contain the read, and `i` is the read's
/// distance into it in the member's declared element width. The read and the
/// object both sit at constant offsets in the local's block; a symbolic index
/// is not raised here.
fn synthesize_owned_array_field_element(
    address: &Address,
    value_type: ProgramType,
    name: &crate::kernel::BindingName,
    slot: &Address,
    layout: &crate::kernel::AggregateLayout,
) -> Option<SyntaxTerm> {
    use crate::surface::proof::raise_lower_audit::note_reason;
    if is_materialized_address(address) || address.base != slot.base {
        return None;
    }
    let (OffsetView::Constant(read), OffsetView::Constant(object)) =
        (address.offset.view(), slot.offset.view())
    else {
        return None;
    };
    let into_object = read.checked_sub(object)?;
    let mut containing = layout.fields().iter().filter(|field| {
        matches!(field.offset(), crate::kernel::LayoutOffset::Bytes(start)
            if (i64::from(start)..i64::from(start) + i64::from(field.program_type().byte_width()))
                .contains(&into_object))
    });
    let (Some(field), None) = (containing.next(), containing.next()) else {
        note_reason(|| "owned member element: no single member holds the read".into());
        return None;
    };
    let crate::kernel::LayoutOffset::Bytes(start) = field.offset() else {
        return None;
    };
    let array_type = field.program_type();
    let Some((element_type, pointer_slot)) = array_type.array_element_type().and_then(|element| {
        let pointer_slot = element.is_thin_pointer()
            && field.array_shape().is_none_or(|shape| shape.len() == 1)
            && place_names_read_at(value_type, element);
        (pointer_slot || field.array_shape().is_none() && element == value_type)
            .then_some((element, pointer_slot))
    }) else {
        note_reason(|| {
            "owned member element: the member is not a scalar array of the read's type".into()
        });
        return None;
    };
    let width = i64::from(element_type.byte_width());
    let into_field = into_object - i64::from(start);
    if width == 0 || into_field % width != 0 {
        note_reason(|| "owned member element: the read is not element-aligned".into());
        return None;
    }
    let base = ProgramExpression::Variable(surface_local_name(name));
    // A pointer slot is a read from the aggregate's own storage.
    if pointer_slot {
        let base = ProgramExpression::AddressOf(Box::new(base));
        let bytes = u32::try_from(into_object).ok()?;
        return Some(synthesize_typed_load(
            SyntaxTerm::ProgramExpression(owner_field_pointer(&base, bytes)),
            element_type,
        ));
    }
    let index = u32::try_from(into_field / width).ok()?;
    let member = SyntaxTerm::Field {
        base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
        field: field.name().to_string(),
        field_type: None,
        // The parser's member address: the field's place narrowed to the
        // member.
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(ProgramExpression::Subobject {
                pointer: Box::new(owner_field_pointer(&base, field.offset())),
                width: array_type.byte_width(),
            }),
            value_type: array_type,
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset(),
    };
    let subscript = ProgramExpression::value(int32(index));
    let SyntaxTerm::Field { lowered, .. } = &member else {
        unreachable!("the member was built as a field read")
    };
    let lowered = ProgramExpression::Index(Box::new(lowered.clone()), Box::new(subscript.clone()));
    Some(SyntaxTerm::ArrayIndex {
        base: Box::new(member),
        indexes: vec![SyntaxTerm::ProgramExpression(subscript)],
        array_type,
        lowered,
    })
}

/// The address of the pointer read that `pointer` is, when `state` names
/// that read: a legacy load variable whose canonical load in `state` is
/// itself, or a loaded pointer at displacement zero that `state`'s canonical
/// read of its defining address reproduces.
fn pointer_read_address_in_state(pointer: &Address, state: &ExecutionState) -> Option<Address> {
    if !matches!(pointer.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let memory = crate::kernel::intern_memory_ref(state.memory());
    match &pointer.base {
        AddressBase::Symbolic(variable) => {
            let (_, address) = crate::kernel::registered_load_for_variable(variable)?;
            registered_load_in_state(variable, state).map(|_| address)
        }
        AddressBase::Load(_) => {
            let read = pointer.as_loaded_value()?;
            // A retained read always names its exact defining state,
            // including a post-store read whose canonical value is now known.
            (memory == read.point.seen_memory()
                || Address::canonical_loaded_value(&state.program_point(), &read.defining_address)
                    == *pointer)
                .then_some(read.defining_address)
        }
        _ => None,
    }
}

fn synthesize_owned_pointer_field(pointer: &Address, state: &ExecutionState) -> Option<SyntaxTerm> {
    let address = pointer_read_address_in_state(pointer, state)?;
    let name: crate::kernel::BindingName = match &address.base {
        AddressBase::AutomaticLocal { binding, .. } => binding.clone().into(),
        block @ AddressBase::Concrete(_) => {
            crate::kernel::SymbolicMemory::named_local_binding(block)?
        }
        _ => return None,
    };
    let slot = state.locals().aggregate_object_pointer(&name)?;
    let layout = state.locals().aggregate_layout(&name)?;
    let field = layout.fields().iter().find(|field| {
        field.program_type().is_thin_pointer() && slot.offset_by_layout(field.offset()) == address
    })?;
    if is_materialized_address(&address) {
        return Some(synthesize_typed_load(
            synthesize_materialized_result(&address)?,
            field.program_type(),
        ));
    }
    let base = ProgramExpression::Variable(surface_local_name(&name));
    Some(SyntaxTerm::Field {
        base: Box::new(SyntaxTerm::ProgramExpression(base.clone())),
        field: field.name().to_string(),
        field_type: None,
        lowered: ProgramExpression::TypedLoad {
            pointer: Box::new(owner_field_pointer(&base, field.offset())),
            value_type: field.program_type(),
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        },
        offset_bytes: field.offset(),
    })
}

/// The element index `pointer` is at from `base`, as the term a source index
/// expression lowers to. A 64-bit index (`bytes[k]` for a `uint64` `k`) is
/// its own 64-bit value: spelled back, it lowers to the same displacement,
/// and every synthesized candidate is re-lowered and compared before use.
fn synthesis_element_index(
    pointer: &Address,
    base: &Address,
    element_width: u32,
) -> Option<pointer_indices::SourceIndex> {
    // A cursor that moved back from a displaced pointer keeps both
    // operations. Let address synthesis spell the two additions together.
    // An incomplete record supplies no stride. Leave a known
    // displacement in bytes for the caller's byte_offset spelling.
    if element_width == 0 {
        return None;
    }
    if let OffsetView::Add(inner, tail) = pointer.offset.view()
        && inner != &base.offset
        && let OffsetView::Constant(bytes) = tail.view()
        && bytes < 0
        && bytes % i64::from(element_width) == 0
        && i32::try_from(bytes / i64::from(element_width)).is_ok()
    {
        return None;
    }
    if let Some(index) = pointer.shared_element_index_from_base_with_width(base, element_width) {
        return Some(pointer_indices::SourceIndex::Shared(index));
    }
    match direct_element_displacement(pointer, base)?.view() {
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } if byte_width == i64::from(element_width) => Some(pointer_indices::SourceIndex::Shared(
            pointer_indices::source_index(&index, unsigned),
        )),
        // A backward step no `int32` counts is written as an `int64` one.
        OffsetView::Constant(bytes) if bytes < 0 => {
            let steps = (bytes % i64::from(element_width) == 0)
                .then(|| bytes / i64::from(element_width))?;
            crate::kernel::SharedMachineIntegerTerm::from_shared(
                MachineIntegerType::Int64,
                crate::kernel::KernelTerm::written_machine_literal(
                    MachineIntegerType::Int64,
                    u128::from(steps as u64),
                ),
            )
            .map(pointer_indices::SourceIndex::Shared)
        }
        OffsetView::Constant(_) => pointer
            .shared_wide_element_index_from_base(base, element_width)
            .map(pointer_indices::SourceIndex::Shared),
        _ => None,
    }
}

fn direct_element_displacement<'a>(
    pointer: &'a Address,
    base: &Address,
) -> Option<&'a AddressOffset> {
    if pointer.base != base.base {
        return None;
    }
    match pointer.offset.view() {
        _ if matches!(base.offset.view(), OffsetView::Constant(0)) => Some(&pointer.offset),
        OffsetView::Add(left, right) if left == &base.offset => Some(right),
        OffsetView::Add(left, right) if right == &base.offset => Some(left),
        _ => None,
    }
}

/// Keep pointer additions separate from the arithmetic inside an index.
/// The address's offset tree keeps that distinction for this byte pointer.
fn synthesize_proof_byte_pointer_displacement(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let AddressBase::Symbolic(variable) = &pointer.base else {
        return None;
    };
    if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let origin = pointer.with_offset(AddressOffset::constant(0));
    let (name, width) = if let Some(name) = folds::binder_name(false, *variable) {
        let ty = folds::program_binder_type(*variable)?;
        if !ty.is_character_pointer() {
            return None;
        }
        (name, ty.pointee_width()?)
    } else {
        let name = proof_binder_name(*variable)?;
        let width = PROOF_BINDER_VALUES.with(|slot| {
            let slot = slot.borrow();
            let SyntaxTerm::ProgramExpression(expression) = slot.get(&name)? else {
                return None;
            };
            let held = expression.pointer_literal()?;
            if held.address() != &origin || held.is_wide() {
                return None;
            }
            let pointee = held.program_type().pointee_type()?;
            matches!(pointee, ProgramType::UInt8 | ProgramType::Int8)
                .then_some(pointee.byte_width())
        })?;
        (name, width)
    };
    synthesize_element_additions(
        name.reference(),
        pointer,
        width,
        parameter_binding,
        state,
        bound_variables,
    )
}

/// The concrete byte stride of a typed pointer's pointee, consulting the
/// active function's struct/record layout tables when the pointee is a
/// complete struct (since `ProgramType::Struct` carries only the tag). Zero for
/// a template's `T`, through which Surface has no step.
fn synthesis_pointee_width(spelled_type: ProgramType) -> Option<u32> {
    if spelled_type.pointee_type().is_some_and(has_no_known_size) {
        return Some(0);
    }
    if let Some(width) = spelled_type.pointee_width() {
        return Some(width);
    }
    let mut pointee = spelled_type.pointee_type()?;
    let mut count = 1u32;
    while let ProgramType::Array(element, length) = pointee {
        count = count.checked_mul(length)?;
        pointee = element.get();
    }
    let name = pointee.struct_name()?;
    let element_width = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners.as_ref()?;
        owners
            .structs
            .get(name)
            .or_else(|| owners.prepared_record_layouts.get(name))
            .and_then(|layout| layout.size().bytes())
            .filter(|width| *width != 0)
    })?;
    count.checked_mul(element_width)
}

/// An Add in the address displacement is a sequence of pointer steps.
/// Only arithmetic inside a scaled operand belongs to an integer index.
fn synthesize_element_additions(
    mut expression: SyntaxTerm,
    pointer: &Address,
    width: u32,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let origin = pointer.with_offset(AddressOffset::constant(0));
    let mut offsets = vec![&pointer.offset];
    while let Some(offset) = offsets.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match offset.view() {
            OffsetView::Add(left, right) => offsets.extend([right, left]),
            OffsetView::Constant(0) => {}
            OffsetView::Constant(bytes)
                if (width == 0 || bytes % i64::from(width) != 0)
                    && let Ok(bytes) = u32::try_from(bytes) =>
            {
                expression = synthesize_byte_offset(expression, bytes)?;
            }
            _ => {
                let address = origin.with_offset(offset.clone());
                let index = synthesis_element_index(&address, &origin, width)?;
                let index = raise_displacement_index(
                    &index,
                    Some(offset),
                    parameter_binding,
                    state,
                    bound_variables,
                )?;
                expression = SyntaxTerm::Add(Box::new(expression), Box::new(index));
            }
        }
    }
    Some(expression)
}

fn raise_displacement_index(
    index: &pointer_indices::SourceIndex,
    displacement: Option<&AddressOffset>,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let operand = index.operand_view();
    let scale = displacement.map(AddressOffset::view);
    if matches!(scale, Some(OffsetView::Int64Scaled { unsigned: true, .. }))
        && let Some(read) = pointer_indices::raise_unsigned_wide_read(
            operand,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(read);
    }
    let mut expression =
        pointer_indices::raise(operand, parameter_binding, state, bound_variables)?;
    match scale {
        Some(OffsetView::Int32Scaled { .. }) => {
            spell_signed_low_word_operand(operand, &mut expression);
        }
        // A rewrite can put an unsigned residue in a signed index. Raise
        // the arithmetic at its own format, then restore the interpretation
        // of the displacement. Both wide scales store an int64 coordinate.
        Some(OffsetView::Int64Scaled {
            unsigned: false, ..
        }) if matches!(operand.binary(), Some((MachineIntegerType::UInt64, ..))) => {
            return synthesize_observation_operand(expression, ProgramType::Int64);
        }
        // A name's declaration supplies the interpretation of an index
        // written bare. `p + (k as int64)` for a `uint64` `k` reads the other.
        Some(OffsetView::Int64Scaled {
            unsigned: false, ..
        }) if spelled_declared_type(&expression, parameter_binding, state)
            == Some(ProgramType::UInt64) =>
        {
            return synthesize_observation_operand(expression, ProgramType::Int64);
        }
        _ => {}
    }
    Some(expression)
}

/// The parameter whose argument is a pointer, naming that pointer's
/// address: the parameter itself, or `s.as_ptr()` when the argument is a
/// slice `s`, whose name is the slice and not its data pointer
/// (`design/rust-slice-values.md`, step 3b).
/// `e - p` for two pointer parameters of one element width. A parameter's
/// address keeps its coordinate as an `int32` element index with no name of
/// its own, and C pointer subtraction subtracts the two sign-extended
/// coordinates: the term this spelling lowers back to.
fn parameter_pointer_difference(
    [left, right]: [MachineOperandView<'_>; 2],
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let naming = parameter_binding.naming?;
    let operand = |term: MachineOperandView<'_>| {
        let (MachineCastSpelling::Int64From32, _, _, coordinate) = term.cast()? else {
            return None;
        };
        let pointer = naming.pointer_with_coordinate(*coordinate.variable()?)?;
        let OffsetView::Int32Scaled { byte_width, .. } = pointer.offset.view() else {
            return None;
        };
        let name = synthesize_surface_pointer(pointer, parameter_binding, state, bound_variables)?;
        Some((name, byte_width))
    };
    let (left, left_width) = operand(left)?;
    let (right, right_width) = operand(right)?;
    (left_width == right_width).then(|| {
        SyntaxTerm::ProgramExpression(crate::kernel::program_expression::subtract(left, right))
    })
}

fn parameter_pointer_name(
    parameter: &crate::languages::interface::ImportedParameter,
    argument: &ProgramExpression,
) -> ProgramExpression {
    let name = ProgramExpression::Variable(crate::surface::surface_parameter_binding(
        parameter.binding_name(),
    ));
    if argument
        .pointer_literal()
        .is_some_and(|passed| passed.is_wide())
    {
        ProgramExpression::SliceData(Box::new(name))
    } else {
        name
    }
}

/// The stride of the pointer named by this parameter, after projecting
/// slice data. Only an immediate record needs a declaration's layout.
/// In particular, `struct node **` steps by a pointer even if `node` has
/// only a forward declaration.
fn parameter_element_size(parameter: &ImportedParameter) -> Option<crate::kernel::LayoutSize> {
    let ty = parameter.interface_type().to_kernel_type();
    if ty == ProgramType::Void.ptr() {
        return Some(crate::kernel::LayoutSize::Bytes(1));
    }
    let element = ty.slice_element().or_else(|| ty.subscript_type())?;
    if element.record_name().is_some() {
        return parameter.struct_layout().map(|layout| layout.size());
    }
    if has_no_known_size(element) {
        return None;
    }
    let width = element.byte_width();
    (width != 0).then_some(crate::kernel::LayoutSize::Bytes(width))
}

/// Whether only `sizeof` names this type's size: a template's `T`, whose
/// instances differ, supplies no stride.
fn has_no_known_size(ty: ProgramType) -> bool {
    matches!(ty, ProgramType::Parameter(parameter) if parameter.has_abstract_size())
}

/// A pointer into a parameter's object, `p + k`, at the parameter's element
/// stride. An index only a recorded point names is `p + at(L, i)`.
fn parameter_element_pointer(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    argument: &ProgramExpression,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let base = argument.pointer_literal()?;
    if !parameter_names_its_argument(
        &crate::surface::surface_parameter_binding(parameter.binding_name()),
        argument,
        state,
    ) {
        return None;
    }
    let name = parameter_pointer_name(parameter, argument);
    let element_width = match parameter_element_size(parameter) {
        None if parameter.interface_type().pointee().is_some_and(|pointee| {
            pointee.record_name().is_some() || has_no_known_size(pointee.to_kernel_type())
        }) =>
        {
            // A forward declaration supplies no arithmetic stride, nor does a
            // template's `T`.
            let bytes = pointer
                .shared_element_index_from_base_with_width(base, 1)?
                .operand_view()
                .word32_constant()?;
            let name = SyntaxTerm::ProgramExpression(name);
            return if bytes == 0 {
                Some(name)
            } else if bytes <= i32::MAX as u32 {
                synthesize_byte_offset(name, bytes)
            } else {
                None
            };
        }
        None => return None,
        Some(crate::kernel::LayoutSize::Bytes(size)) => size,
        // A symbolic struct has no element stride; its pointer is
        // spelled at its own address, and a field at a layout term,
        // `p + offsetof(L, f)`, as that field's address, `&p->f`.
        Some(crate::kernel::LayoutSize::Of(layout)) => {
            let at_object = |offset: &AddressOffset| {
                pointer
                    .with_offset(offset.clone())
                    .shared_element_index_from_base_with_width(base, 1)
                    .and_then(|bytes| bytes.operand_view().word32_constant())
                    == Some(0)
            };
            if at_object(&pointer.offset) {
                return Some(SyntaxTerm::ProgramExpression(name));
            }
            let (rest, field_layout, field) =
                crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset)?;
            let start = rest.cloned().unwrap_or_else(|| AddressOffset::constant(0));
            return (field_layout == layout && at_object(&start)).then(|| {
                SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(name),
                    bytes: crate::kernel::LayoutOffset::Field(layout, field),
                })
            });
        }
    };
    // `(*d)[i]` through a pointer to an array steps by the array's element,
    // which a pointer to that element spells.
    let array_element = base
        .program_type()
        .pointee_type()
        .and_then(|pointee| pointee.array_element_type())
        .filter(|element| {
            matches!(pointer.offset.view(), OffsetView::Add(start, step)
                if start == &base.offset
                    && matches!(step.view(),
                        OffsetView::Int32Scaled { byte_width, .. }
                        | OffsetView::Int64Scaled { byte_width, .. }
                            if byte_width == i64::from(element.byte_width())
                                && byte_width != i64::from(element_width)))
        });
    let (name, element_width) = match array_element {
        None => (name, element_width),
        Some(element) => {
            let first =
                synthesize_observation_operand(SyntaxTerm::ProgramExpression(name), element.ptr())?;
            (
                contract_expression_to_program_expression(&first)?,
                element.byte_width(),
            )
        }
    };
    // `p->arr[k]` steps an array member from the member's own start.
    let member_array =
        array_member_at(pointer, parameter, base).filter(|(_, _, size)| *size != element_width);
    let (name, start, element_width) = match member_array {
        None => (name, None, element_width),
        Some((element, offset, size)) => {
            let first = if offset == 0 {
                name
            } else {
                ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(name),
                    bytes: offset.into(),
                }
            };
            let mut first = SyntaxTerm::ProgramExpression(first);
            // A direct cast to a character pointer views the whole
            // allocation; through `Pointer` it keeps the member's view.
            if element.ptr().is_character_pointer() {
                first = synthesize_observation_operand(first, ProgramType::Opaque.ptr())?;
            }
            let first = synthesize_observation_operand(first, element.ptr())?;
            (
                contract_expression_to_program_expression(&first)?,
                Some(base.address().offset_by_bytes(offset)),
                size,
            )
        }
    };
    let expression = named_element_pointer(
        pointer,
        start.as_ref().unwrap_or(base.address()),
        element_width,
        name,
        parameter_binding,
        state,
        bound_variables,
    )?;
    // GNU void pointer arithmetic steps by bytes. Keep its source sum in
    // pointer context, where it lowers with that stride.
    if parameter.interface_type() == InterfaceType::Void.ptr()
        && let SyntaxTerm::ProgramExpression(ProgramExpression::Add(base, index)) = expression
    {
        return Some(SyntaxTerm::Add(
            Box::new(SyntaxTerm::ProgramExpression(*base)),
            Box::new(SyntaxTerm::ProgramExpression(*index)),
        ));
    }
    Some(expression)
}

/// The array inside `parameter`'s struct whose element `pointer` is in: its
/// element type, its offset, and its element's size. The pointer's offset
/// holds the member's start under one scaled step, itself under at most one
/// constant displacement within the element.
fn array_member_at(
    pointer: &Address,
    parameter: &crate::languages::interface::ImportedParameter,
    base: &crate::kernel::Pointer,
) -> Option<(ProgramType, u32, u32)> {
    let OffsetView::Add(outer, last) = pointer.offset.view() else {
        return None;
    };
    let (start, step) = match (outer.view(), last.view()) {
        (OffsetView::Add(start, step), OffsetView::Constant(_)) => (start, step),
        _ => (outer, last),
    };
    let (OffsetView::Int32Scaled { byte_width, .. } | OffsetView::Int64Scaled { byte_width, .. }) =
        step.view()
    else {
        return None;
    };
    let start = pointer.with_offset(start.clone());
    parameter
        .struct_layout()?
        .fields()
        .values()
        .find_map(|field| {
            crate::instrumentation::record_deterministic_work(1);
            let (element, length) = field.interface_type().to_kernel_type().flat_array_parts()?;
            let size = field.byte_width().checked_div(length)?;
            (i64::from(size) == byte_width
                && base.address().offset_by_layout(field.offset()) == start)
                .then_some((element, field.offset().bytes()?, size))
        })
}

/// A pointer into the object `name` names, whose address is `base`, at
/// `element_width`: `name + k`, a member `byte_offset(name + k, c)` inside
/// the element, or an index added to such a pointer, `(name + a) + b`. Each
/// form follows the offset as it was built, one node at a time.
fn named_element_pointer(
    pointer: &Address,
    base: &Address,
    element_width: u32,
    name: ProgramExpression,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    // Naming the pointer itself needs no stride, even when the pointee
    // is a forward-declared record. Preserve the original pointer instead
    // of introducing a byte displacement that would need its layout.
    if pointer == base {
        return Some(SyntaxTerm::ProgramExpression(name));
    }
    let raise_index = |index: &pointer_indices::SourceIndex, displacement| {
        raise_displacement_index(
            index,
            displacement,
            parameter_binding,
            state,
            bound_variables,
        )
    };
    let sum = |base: SyntaxTerm, index: SyntaxTerm| match (base, index) {
        (SyntaxTerm::ProgramExpression(base), index)
            if let Some(index) = contract_expression_to_program_expression(&index) =>
        {
            SyntaxTerm::ProgramExpression(ProgramExpression::Add(Box::new(base), Box::new(index)))
        }
        (base, index) => SyntaxTerm::Add(Box::new(base), Box::new(index)),
    };
    // Keep separately applied pointer additions separate from arithmetic
    // inside one index. Folding this sum changes the stored offset tree.
    // From a base at offset zero, the first addition leaves no sum of its own.
    let nested_addition = matches!(
        pointer.offset.view(),
        OffsetView::Add(inner, _) if inner != &base.offset
            && (matches!(inner.view(), OffsetView::Add(..))
                || matches!(base.offset.view(), OffsetView::Constant(0)))
    );
    let index = (!nested_addition)
        .then(|| synthesis_element_index(pointer, base, element_width))
        .flatten();
    let Some(index) = index else {
        // A constant displacement from the object is `byte_offset(name, c)`.
        if let Some(bytes) = pointer
            .shared_element_index_from_base_with_width(base, 1)
            .and_then(|bytes| bytes.operand_view().word32_constant())
        {
            return (bytes <= i32::MAX as u32).then(|| {
                SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                    pointer: Box::new(name),
                    bytes: bytes.into(),
                })
            });
        }
        if let OffsetView::Add(inner, outer) = pointer.offset.view() {
            let inner_pointer = || {
                named_element_pointer(
                    &pointer.with_offset(inner.clone()),
                    base,
                    element_width,
                    name.clone(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            };
            match outer.view() {
                // A member of an element: the element's pointer, then the
                // member's constant displacement inside it. An element of
                // unknown size has width zero and no step to count by.
                OffsetView::Constant(bytes)
                    if let Ok(bytes) = u32::try_from(bytes)
                        && 0 < bytes
                        && (bytes < element_width || element_width == 0) =>
                {
                    return match inner_pointer()? {
                        SyntaxTerm::ProgramExpression(inner) => Some(
                            SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes {
                                pointer: Box::new(inner),
                                bytes: bytes.into(),
                            }),
                        ),
                        inner => synthesize_byte_offset(inner, bytes),
                    };
                }
                // A constant displacement applied to an indexed pointer.
                OffsetView::Constant(bytes)
                    if bytes != 0
                        && element_width != 0
                        && bytes % i64::from(element_width) == 0
                        && let Ok(count) = i32::try_from(
                            // A sum of byte steps is a byte view, whose
                            // further steps count bytes too.
                            match direct_element_displacement(
                                &pointer.with_offset(inner.clone()),
                                base,
                            )
                            .map(AddressOffset::view)
                            {
                                Some(
                                    OffsetView::Int32Scaled { byte_width: 1, .. }
                                    | OffsetView::Int64Scaled { byte_width: 1, .. },
                                ) => bytes,
                                _ => bytes / i64::from(element_width),
                            },
                        ) =>
                {
                    let count = SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        crate::kernel::int32(count as u32),
                    ));
                    return Some(sum(inner_pointer()?, count));
                }
                // An index added to a pointer that already has one.
                OffsetView::Int32Scaled { index, byte_width }
                    if byte_width == i64::from(element_width) =>
                {
                    let index = pointer_indices::SourceIndex::Shared(index);
                    let index = raise_index(&index, Some(outer))?;
                    return Some(sum(inner_pointer()?, index));
                }
                OffsetView::Int64Scaled {
                    index,
                    byte_width,
                    unsigned,
                } if byte_width == i64::from(element_width) => {
                    let index = pointer_indices::SourceIndex::Shared(
                        pointer_indices::source_index(&index, unsigned),
                    );
                    let index = raise_index(&index, Some(outer))?;
                    return Some(sum(inner_pointer()?, index));
                }
                // The bytes of an element: `((name + i) as (uint8 *)) + k`.
                OffsetView::Int64Scaled {
                    index,
                    byte_width: 1,
                    unsigned,
                } => {
                    let index = pointer_indices::SourceIndex::Shared(
                        pointer_indices::source_index(&index, unsigned),
                    );
                    let index = raise_index(&index, Some(outer))?;
                    let element = inner_pointer()?;
                    let bytes = match spelled_pointer_type(&element, parameter_binding, state).ty {
                        Some(ty) => {
                            synthesize_character_view(element, ty, ProgramType::UInt8.ptr())
                        }
                        None => synthesize_observation_operand(element, ProgramType::UInt8.ptr()),
                    }?;
                    return Some(sum(bytes, index));
                }
                _ => {}
            }
        }
        return None;
    };
    if pointer_indices::literal_bits(index.operand_view()) == Some((MachineIntegerType::Int32, 0)) {
        return Some(SyntaxTerm::ProgramExpression(name));
    }
    let index = raise_index(&index, direct_element_displacement(pointer, base))?;
    Some(sum(SyntaxTerm::ProgramExpression(name), index))
}

/// The pointer local `pointer` was derived from, with its Surface name and
/// stride as [`local_element_name`] gives them. Deriving a pointer from a
/// local's adds a displacement to the local's offset, so the source's
/// address is the pointer itself or an inner sum of its offset, and a
/// pointer formed from its block's start has the block's start. Each of
/// those addresses is one probe of the held-address index, outermost first;
/// the first that a local holds is the derivation, and the first eligible
/// holder there in name order names it. No other local is tried when its
/// spelling fails.
fn derivation_holder<'s>(
    pointer: &Address,
    state: &'s ExecutionState,
) -> Option<(
    ProgramExpression,
    &'s crate::kernel::Pointer,
    Result<u32, Option<ProgramExpression>>,
)> {
    let mut offset = pointer.offset.clone();
    loop {
        crate::instrumentation::record_deterministic_work(1);
        let source = pointer.with_offset(offset.clone());
        let mut holders = state.locals().pointer_objects_at(&source).peekable();
        if holders.peek().is_some() {
            return holders.find_map(|(name, base)| {
                let (name, element_width) = local_element_name(pointer, name, base)?;
                Some((name, base, element_width))
            });
        }
        offset = match offset.view() {
            OffsetView::Add(inner, _) => inner.clone(),
            OffsetView::Constant(0) => return None,
            _ => AddressOffset::constant(0),
        };
    }
}

/// How a pointer local names pointers into its block: its Surface name and
/// element stride, or, for a symbolic struct with no stride, the spelling
/// at its own address (`Err`).
fn local_element_name(
    pointer: &Address,
    name: &crate::kernel::BindingName,
    base: &crate::kernel::Pointer,
) -> Option<(ProgramExpression, Result<u32, Option<ProgramExpression>>)> {
    if !can_name_pointer_local(name) {
        return None;
    }
    // A slice local names pointers into its data through its data
    // pointer, `local.as_ptr() + k`, never as the slice itself
    // (`design/rust-slice-values.md`, step 4b).
    let slice_element = base.program_type().slice_element();
    let element_width = match slice_element {
        Some(element) => element.byte_width(),
        None => match base.program_type().pointee_type() {
            Some(pointee) if has_no_known_size(pointee) => 0,
            Some(pointee) => pointee.byte_width(),
            // A `void *` local has no element stride; it names exactly its
            // own value.
            None => {
                let at_base = pointer
                    .shared_element_index_from_base_with_width(base, 1)?
                    .operand_view()
                    .word32_constant()
                    == Some(0);
                let surface = ProgramExpression::Variable(surface_local_name(name));
                return Some((surface.clone(), Err(at_base.then_some(surface))));
            }
        },
    };
    // C pointer arithmetic on the local steps by its declared struct
    // (`binding_pointer_type`), whatever its value's carrier, and a field
    // of that struct is spelled as the field.
    let declared_struct = declared_struct_pointer(name);
    let size = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        let owners = slot.borrow();
        let owners = owners.as_ref()?;
        declared_struct
            .and_then(|tag| owners.structs.get(tag))
            .or_else(|| owners.locals.get(name))
            .map(crate::languages::interface::RecordLayout::size)
    });
    let field = declared_struct.and_then(|tag| {
        let bytes = pointer
            .shared_element_index_from_base_with_width(base, 1)?
            .operand_view()
            .word32_constant()?;
        struct_field_at(tag, i64::from(bytes)).filter(|_| bytes != 0)
    });
    let surface = ProgramExpression::Variable(surface_local_name(name));
    if let Some((field_name, field)) = field {
        let address = field_address_expression(surface.clone(), &field_name, &field);
        return Some((surface, Err(address)));
    }
    let surface = if slice_element.is_some() {
        ProgramExpression::SliceData(Box::new(surface))
    } else {
        surface
    };
    let element_width = match size {
        None => element_width,
        Some(crate::kernel::LayoutSize::Bytes(size)) => size,
        // A symbolic struct has no element stride; its pointer is
        // spelled only at its own address.
        Some(crate::kernel::LayoutSize::Of(_)) => {
            let at_base = pointer
                .shared_element_index_from_base_with_width(base, 1)?
                .operand_view()
                .word32_constant()
                == Some(0);
            return Some((surface.clone(), Err(at_base.then_some(surface))));
        }
    };
    // A retained byte index steps the representation of the object. Cast
    // the named base before raising the addition so it uses that stride.
    if element_width != 1
        && matches!(
            direct_element_displacement(pointer, base.address()).map(|offset| offset.view()),
            Some(
                OffsetView::Int32Scaled { byte_width: 1, .. }
                    | OffsetView::Int64Scaled { byte_width: 1, .. }
            )
        )
    {
        use crate::kernel::program_expression::cast;
        // As in `synthesize_character_view`.
        let holds_pointers = base
            .program_type()
            .pointee_type()
            .is_some_and(ProgramType::is_pointer);
        let surface = if holds_pointers {
            cast(surface, ProgramType::Opaque.ptr())
        } else {
            surface
        };
        return Some((cast(surface, ProgramType::UInt8.ptr()), Ok(1)));
    }
    Some((surface, Ok(element_width)))
}

fn synthesize_surface_pointer(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ProgramExpression> {
    let _pointer_frame =
        SurfacePointerFrame::enter(pointer, parameter_binding, state, bound_variables)?;
    synthesize_surface_pointer_in_frame(pointer, parameter_binding, state, bound_variables)
}

/// [`synthesize_surface_pointer`] for a caller that already holds
/// `pointer`'s [`SurfacePointerFrame`].
fn synthesize_surface_pointer_in_frame(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<ProgramExpression> {
    let _frame = SurfaceSynthesisFrame::enter("pointer")?;
    if pointer == &Address::null() {
        return Some(ProgramExpression::value(int32(0)));
    }
    if is_materialized_address(pointer) {
        return None;
    }
    // An automatic array's storage is the array's own name, as C spells
    // the array decayed to a pointer to its first element, and an address
    // of its element is `&a[i]`.
    if let Some(name) = local_array_at_storage(pointer, state) {
        return Some(ProgramExpression::Variable(surface_local_name(name)));
    }
    if let [(name, element_type, _)] = state
        .locals()
        .array_objects_with_slot_in(&pointer.base)
        .as_slice()
        && (in_declared_scalar_array(pointer, *element_type)
            || (pointer.base.is_static_storage_block()
                && matches!(
                    pointer.offset.view(),
                    OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
                )
                && SYNTHESIS_STRUCT_OWNERS.with(|slot| {
                    slot.borrow().as_ref().is_some_and(|owners| {
                        owners.storage_arrays.get(*name).is_some_and(|ty| {
                            !matches!(ty.array_element_type(), Some(ProgramType::Array(..)))
                        })
                    })
                })))
        && let Some(SyntaxTerm::ProgramExpression(element)) = synthesize_local_array_element_address(
            pointer,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(element);
    }
    if matches!(
        pointer.base,
        AddressBase::ContractResult
            | AddressBase::ContractException
            | AddressBase::AggregateReturn { .. }
            | AddressBase::StringLiteral { .. }
            | AddressBase::AutomaticLocal { .. }
            | AddressBase::ReferenceCarrier { .. }
            | AddressBase::StaticObject { .. }
    ) {
        // A constant byte offset prints as `byte_offset` of the storage; an
        // element index is raised (`synthesize_storage_element_pointer`).
        if !matches!(pointer.offset.view(), OffsetView::Constant(_)) {
            let element = synthesize_storage_element_pointer(
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )?;
            return Some(crate::kernel::program_expression::cast(
                element,
                ProgramType::UInt8.ptr(),
            ));
        }
        return Some(ProgramExpression::value(ProgramValue::typed_pointer(
            pointer.clone(),
            ProgramType::UInt8.ptr(),
        )));
    }
    // A function's address spells as the function's name.
    if let (AddressBase::Function(function), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
    {
        return Some(ProgramExpression::FunctionAddress(function.clone()));
    }
    // A pointer a proof binder names, such as a match arm's payload.
    if let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && let Some(name) =
            folds::binder_name(false, *variable).or_else(|| bound_variables.get(variable).cloned())
    {
        return Some(ProgramExpression::Variable((name.clone()).into()));
    }
    // Exact parameter addresses retain their source identity at proof entry.
    // Naming a stored pointer must not enumerate all earlier parameters.
    if let Some((parameter, argument)) = parameter_binding
        .naming
        .and_then(|names| names.pointer_source(pointer))
        && parameter_names_its_argument(
            &crate::surface::surface_parameter_binding(parameter.binding_name()),
            argument,
            state,
        )
    {
        return Some(parameter_pointer_name(parameter, argument));
    }
    if let Some(expression) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            match parameter_element_pointer(
                pointer,
                parameter,
                argument,
                parameter_binding,
                state,
                bound_variables,
            )? {
                SyntaxTerm::ProgramExpression(expression) => Some(expression),
                _ => None,
            }
        })
    {
        return Some(expression);
    }
    // The local the pointer was derived from names it: one decision, from
    // the pointer's own offset, never a trial of each local in its block.
    if let Some((name, base, element_width)) = derivation_holder(pointer, state)
        && let Some(expression) = match element_width {
            Ok(width) => match named_element_pointer(
                pointer,
                base.address(),
                width,
                name,
                parameter_binding,
                state,
                bound_variables,
            ) {
                Some(SyntaxTerm::ProgramExpression(expression)) => Some(expression),
                _ => None,
            },
            Err(spelled) => spelled,
        }
    {
        return Some(expression);
    }
    // Static and concrete local scalar/aggregate storage has an indexed source
    // slot too. Name a displaced address from that slot, without scanning
    // objects or pretending the aggregate itself is an array pointer.
    if (pointer.base.is_static_storage_block()
        || (matches!(pointer.base, AddressBase::Concrete(_)) && pointer.base.is_local_block()))
        && let OffsetView::Constant(bytes) = pointer.offset.view()
        && let Ok(bytes) = u32::try_from(bytes)
        && let Some(name) = state
            .locals()
            .name_for_slot(&pointer.with_offset(AddressOffset::constant(0)))
        && name.local_id().is_none_or(|id| !id.is_temporary())
        && (state.locals().aggregate_layout(name).is_some()
            || state.locals().scalar_object_type(name).is_some()
            || state.global_object_type(name).is_some())
    {
        let base = ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable(
            surface_local_name(name),
        )));
        return Some(if bytes == 0 {
            base
        } else {
            ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(base),
                bytes: bytes.into(),
            }
        });
    }
    // A pointer into a global or static array, at a constant byte offset
    // from the array's slot: the array's name, displaced by those bytes.
    if pointer.base.is_static_storage_block()
        && let Some(expression) = state
            .locals()
            .array_objects_with_slot_in(&pointer.base)
            .into_iter()
            .find_map(|(name, element_type, slot)| {
                crate::instrumentation::record_deterministic_work(1);
                let (OffsetView::Constant(at), OffsetView::Constant(start)) =
                    (pointer.offset.view(), slot.offset.view())
                else {
                    return None;
                };
                let bytes = u32::try_from(at.checked_sub(start)?).ok()?;
                let base = ProgramExpression::Variable(surface_local_name(name));
                // A whole element past the array's start is that element's
                // index past the array name, as the source spells it.
                let width = element_type.byte_width();
                Some(if bytes == 0 {
                    base
                } else if width > 0
                    && bytes % width == 0
                    && state.locals().declares_scalar_array(name)
                {
                    // The slot counts scalar cells, while a multidimensional
                    // name steps by rows. Use the parser's flat cell view
                    // before displacing it by a scalar index.
                    let array_type = SYNTHESIS_STRUCT_OWNERS
                        .with(|owners| owners.borrow().as_ref()?.storage_arrays.get(name).copied());
                    let base = match array_type {
                        Some(ty) => crate::surface::parser::flattened_array_base(base, ty),
                        None => base,
                    };
                    ProgramExpression::Add(
                        Box::new(base),
                        Box::new(ProgramExpression::value(int32(bytes / width))),
                    )
                } else {
                    ProgramExpression::PointerOffsetBytes {
                        pointer: Box::new(base),
                        bytes: bytes.into(),
                    }
                })
            })
    {
        return Some(expression);
    }
    if let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && let Some(name) = proof_binder_name(*variable)
    {
        return Some(ProgramExpression::Variable((name).into()));
    }
    if let Some(field) = synthesize_owned_pointer_field(pointer, state) {
        return contract_expression_to_program_expression(&field);
    }
    // A pointer read from a struct field spells as that field.
    if let Some(read) = pointer.as_loaded_value() {
        if let OffsetView::Constant(bytes) = read.displacement.view()
            && bytes != 0
        {
            let base = pointer.with_offset(AddressOffset::constant(0));
            return Some(ProgramExpression::PointerOffsetBytes {
                pointer: Box::new(synthesize_surface_pointer(
                    &base,
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
                bytes: u32::try_from(bytes).ok()?.into(),
            });
        }
        if !matches!(read.displacement.view(), OffsetView::Constant(0)) {
            return None;
        }
        // A field spelling reads this state; historical reads need their
        // recorded selector before entering this C-only source fragment.
        let defining_address = pointer_read_address_in_state(pointer, state)?;
        // A pointer loaded from a static scalar slot has the declared name
        // and type of that very slot, including its original pointee type.
        if let Some(name) = state.locals().name_for_slot(&defining_address)
            && state
                .global_object_type(name)
                .is_some_and(ProgramType::is_object_pointer)
        {
            return Some(ProgramExpression::Variable(name.clone()));
        }
        // A resource retains an address, not its source pointer type. Recover
        // that type from the field declaration instead of assuming int32*;
        // byte pointers must round-trip through their actual field load.
        let field = synthesize_parameter_field_load_matching(
            &read.defining_address,
            None,
            parameter_binding,
            state,
        )
        .or_else(|| {
            synthesize_local_field_load_matching(
                &read.defining_address,
                None,
                parameter_binding,
                state,
            )
        })
        .or_else(|| {
            Some(SyntaxTerm::ProgramExpression(
                ProgramExpression::TypedLoad {
                    pointer: Box::new(synthesize_surface_pointer(
                        &read.defining_address,
                        parameter_binding,
                        state,
                        bound_variables,
                    )?),
                    value_type: ProgramType::Opaque.ptr(),
                    volatile: false,
                    pointee_constant: false,
                    access_class: None,
                    source: Default::default(),
                },
            ))
        })?;
        return contract_expression_to_program_expression(&field);
    }
    if !parameter_binding.arguments.iter().any(|argument| {
        argument
            .pointer_literal()
            .is_some_and(|base| base.base == pointer.base)
    }) {
        return None;
    }
    // A pointer read from a struct field spells as that field, possibly
    // displaced; the C expression it denotes is the field's lowered load.
    contract_expression_to_program_expression(&synthesize_surface_pointer_offset(
        &pointer.offset,
        parameter_binding,
        state,
        bound_variables,
    )?)
}

/// `<call>.result` for the result of one of the running statement's call
/// steps that `matches`: the state holds only that statement's calls.
/// The call step whose result `matches` accepts, among the candidates an
/// index bucket of the running statement's step results selected.
///
/// The outer `None` means no step holds the value. Once a step does, its
/// spelling is final: a step with none is refused, not left to a later
/// naming route.
fn state_call_result<'s>(
    mut candidates: impl Iterator<Item = (u32, &'s crate::kernel::StoredExecutionValue)>,
    matches: impl Fn(&crate::kernel::ExecutionValue) -> bool,
) -> Option<Option<SyntaxTerm>> {
    let (step, _) = candidates.find(|(_, value)| matches(value))?;
    Some(call_step_result(step))
}

/// Keep the cell address in scope while reading the complete representation
/// at its recorded point. The cast restores the declared struct pointer type.
fn synthesize_bound_nominal_cast_source(
    value: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let origin = value.complete_word_read_origin()?;
    if !matches!(origin.displacement.view(), OffsetView::Constant(0)) {
        return None;
    }
    let cell = synthesize_surface_pointer_expression(
        &origin.defining_address,
        parameter_binding,
        state,
        bound_variables,
    )?;
    let cell_name = "cast_cell";
    let source_name = "cast_source";
    let read = synthesize_at_read_origin(&origin.point, state, |selected| {
        let read = synthesize_memory_load(
            SyntaxTerm::Binding(cell_name.into()),
            ProgramType::Opaque.ptr(),
        );
        let point = selected.program_point();
        let use_exact = point
            .ordinary_typed_version(&origin.defining_address, ProgramType::Opaque.ptr())
            .as_ref()
            != Some(&origin.point)
            && point.names_exact_read(&origin.point);
        Some(if use_exact {
            SyntaxTerm::Exact(Box::new(read))
        } else {
            read
        })
    })?;
    let cast = synthesize_integer_pointer_cast(
        SyntaxTerm::Binding(source_name.into()),
        value.program_type(),
        None,
        None,
        false,
    )?;
    Some(SyntaxTerm::Let {
        name: cell_name.into(),
        click_type: Some(ClickType::Program(InterfaceType::Opaque.ptr())),
        value: Box::new(cell),
        body: Box::new(SyntaxTerm::Let {
            name: source_name.into(),
            click_type: Some(ClickType::Program(InterfaceType::Opaque.ptr())),
            value: Box::new(read),
            body: Box::new(cast),
        }),
    })
}

/// Name the domain of the complete pointer read independently of the word
/// used as the address. The source type is the pointer cast's target type.
fn synthesize_complete_pointer_read_domain(
    origin: &crate::kernel::LoadedPointerView,
    target_type: ProgramType,
    exact: bool,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    synthesize_at_read_origin(&origin.point, state, |selected| {
        let (source, _) = synthesize_cell_place(
            &origin.defining_address,
            ProgramType::Opaque.ptr(),
            parameter_binding,
            selected,
            bound_variables,
        )?;
        let source = if exact && selected.program_point().names_exact_read(&origin.point) {
            SyntaxTerm::Exact(Box::new(source))
        } else {
            source
        };
        synthesize_raw_pointer_view(source, target_type)
    })
}

/// A pointer equality already fixes its operands' types. Preserve that type
/// for arithmetic source operands, whose bare C `Add` otherwise carries no
/// type for its named base and can be misprinted as integer arithmetic.
/// Keep this at the value-comparison boundary: resource addresses retain
/// their existing source places and frontend layout information.
fn synthesize_pointer_equality_operand(
    value: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
    allow_saved_address: bool,
) -> Option<SyntaxTerm> {
    if value.is_wide() {
        return slices::raise_slice(value, parameter_binding, state, bound_variables);
    }
    let with_root_bounds = |expression| {
        spelled_with_checked_root_bounds(
            expression,
            value.address(),
            value.program_type(),
            value.bounds_are_known() && value.bounds().is_none(),
        )
    };
    if let Some(name) = pointer_names::native_name(&ProgramValue::Pointer(value.clone())) {
        return Some(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
            name.into(),
        )));
    }
    if let Some(result) =
        function_result_pointer_name(|result| result.shared().same_source_payload(value.shared()))
    {
        return Some(result);
    }
    if let Some(member) = synthesize_binder_member_address(value, bound_variables) {
        return Some(member);
    }
    let binder_addressed = binder_addressed_pointer(value, bound_variables);
    match binder_addressed {
        Some(BinderAddressed::Own(binder)) => {
            // The binder can name a different record type. Keep the
            // void view that made the two pointer operands compatible.
            let name = SyntaxTerm::ProgramExpression(binder);
            let name = if value.program_type() == ProgramType::Void.ptr() {
                synthesize_observation_operand(name, value.program_type())?
            } else {
                name
            };
            return with_root_bounds(name);
        }
        // A C local can hold exactly this value, such as the read a
        // binder's address was recovered for.
        Some(BinderAddressed::Foreign | BinderAddressed::UnnamedOwn) => {
            if let Some(local) = state
                .locals()
                .pointer_objects_in_block(&value.base)
                .find_map(|(name, held)| {
                    crate::instrumentation::record_deterministic_work(1);
                    (held == value && can_name_pointer_local(name))
                        .then(|| ProgramExpression::Variable(surface_local_name(name)))
                })
            {
                return Some(SyntaxTerm::ProgramExpression(local));
            }
        }
        None => {}
    }
    if let Some(witness) = synthesize_open_witness(value.address(), Some(value), state) {
        return Some(witness);
    }
    if let Some(field) = synthesize_pointer_model_field(value.address(), Some(value), state) {
        return Some(field);
    }
    // A rewrite can move an opaque pointer to a separate address. A proof
    // binder or a pure pointer call can name the retained domain itself.
    if !value.bounds_are_known()
        && value.shared().node().qualifiers.is_none()
        && value.shared().node().array.owner() == Some(value.provenance().shared())
        && value.address() != value.provenance()
        && match &value.provenance().base {
            AddressBase::Symbolic(variable) => variable.algebraic_binder_index().is_some(),
            AddressBase::PureFunctionApplication(application) => {
                application.name() != "$integer-address"
            }
            AddressBase::Match(_) => true,
            _ => false,
        }
        && let Some(source) = synthesize_surface_pointer_expression(
            value.provenance(),
            parameter_binding,
            state,
            bound_variables,
        )
        .and_then(|source| synthesize_raw_pointer_view(source, value.program_type()))
    {
        let word = if let Some(operand) = value.integer_cast_root() {
            raise_written_word(
                MachineOperandView::Shared(operand),
                parameter_binding,
                state,
                bound_variables,
            )
        } else {
            raise_integer_address(value.address(), parameter_binding, state, bound_variables)
        };
        if let Some(word) = word {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
    }
    // A pointer converted from an integer word is the written conversion,
    // `(word) as (T *)`, unless a C local holds exactly this conversion: the
    // assignment that made it retains that local's name for it.
    if let Some((root, target_type)) = crate::surface::diagnostics::integer_pointer_cast(value) {
        // The target says which type the cast produces. Separately, a
        // pointer with a checked C record class needs the view that
        // supplied that evidence. A word carrying only a load's provenance
        // must keep that exact load, even when cast to a record pointer.
        let has_record_evidence = matches!(
            value.object_class(),
            Some(crate::kernel::effective_type::CAccessClass::Struct(_))
        );
        if let Some(local) = state
            .locals()
            .pointer_objects_in_block(&value.base)
            .find_map(|(name, held)| {
                crate::instrumentation::record_deterministic_work(1);
                (held == value && can_name_pointer_local(name))
                    .then(|| ProgramExpression::Variable(surface_local_name(name)))
            })
        {
            return Some(SyntaxTerm::ProgramExpression(local));
        }
        use crate::surface::proof::raise_lower_audit::note_reason;
        // The word is unsigned; spelled from its bare bits, a 64-bit read
        // would default to `int64` and lower with a conversion.
        let bits = MachineOperandView::Shared(root);
        let (read, format, mask_on_left) = match bits.binary() {
            Some((format, MachineBinaryOp::BitwiseAnd, [left, right]))
                if left.written_literal_bits().is_some()
                    && right.written_read_point().is_some() =>
            {
                (right.written_read_point(), format, Some(true))
            }
            Some((format, MachineBinaryOp::BitwiseAnd, [left, right]))
                if right.written_literal_bits().is_some()
                    && left.written_read_point().is_some() =>
            {
                (left.written_read_point(), format, Some(false))
            }
            _ => (bits.written_read_point(), MachineIntegerType::UInt64, None),
        };
        let read_origin = value.complete_word_read_origin();
        let computed_word = read.is_none()
            && matches!(
                bits.binary(),
                Some((MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, _))
            );
        // A nominal cast can keep a proof binder's domain while its address
        // comes from an entry read or a masked calculation.
        let entry_word = mask_on_left.is_none()
            && read
                .as_ref()
                .is_some_and(|(numeric, _, _)| numeric.is_entry_read());
        if has_record_evidence
            && (entry_word || computed_word)
            && !value.bounds_are_known()
            && value.shared().node().array.owner() == Some(value.provenance().shared())
            && let Some(BinderAddressed::Own(pointer)) =
                binder_addressed_pointer_at_address(value.provenance(), || true, bound_variables)
            && let Some(word) = raise_kernel_term(root, parameter_binding, state, bound_variables)
        {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![SyntaxTerm::ProgramExpression(pointer), word].into(),
            });
        }
        let cast_reads = read.as_ref().and_then(|(numeric, cell, kind)| {
            let origin = read_origin.as_ref()?;
            (matches!(origin.displacement.view(), OffsetView::Constant(0))
                && matches!(
                    format,
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64
                )
                && Some(*kind) == crate::kernel::LoadKind::of_type(format.program_type()))
            .then_some((origin, *numeric, cell))
        });
        // The numeric read can name bytes from a different version of the
        // cell whose complete pointer representation the cast uses.
        let split_origin = cast_reads.and_then(|(origin, numeric, cell)| {
            (origin.defining_address == *cell
                && (!numeric.is_exact_read() || numeric.is_cell_version())
                && origin.point != *numeric)
                .then_some(origin)
        });
        // An exact numeric read can also come from a separate cell at the
        // same program point as the complete pointer read.
        let distinct_cell_origin = cast_reads.and_then(|(origin, numeric, cell)| {
            (origin.defining_address != *cell
                && numeric.is_exact_read()
                && origin.point.id().is_some_and(|id| numeric.id() == Some(id)))
            .then_some(origin)
        });
        let cast_at = |selected: &ExecutionState, cell: Option<(&Address, bool)>| {
            let Some(word) = raise_kernel_term(root, parameter_binding, selected, bound_variables)
            else {
                note_reason(|| "integer-converted pointer: its word has no spelling".into());
                return None;
            };
            let read_at_cast = if let Some((cell, exact)) = cell {
                let (place, _) = synthesize_cell_place(
                    cell,
                    format.program_type(),
                    parameter_binding,
                    selected,
                    bound_variables,
                )?;
                Some(if exact {
                    SyntaxTerm::Exact(Box::new(place))
                } else {
                    place
                })
            } else {
                None
            };
            // A scalar can carry a complete pointer word too. Keep the
            // literal mask at the scalar's point, just as for a cell read.
            let mask_on_left = mask_on_left.or_else(|| match bits.binary()? {
                (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, _])
                    if left.written_literal_bits().is_some() =>
                {
                    Some(true)
                }
                (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [_, right])
                    if right.written_literal_bits().is_some() =>
                {
                    Some(false)
                }
                _ => None,
            });
            synthesize_integer_pointer_cast(
                word,
                target_type,
                mask_on_left,
                read_at_cast,
                allow_saved_address,
            )
        };
        // A nested typed load inside a word cast can select an earlier cell
        // version. When the word and its complete read name the same point,
        // `exact` keeps that version inside the cast.
        if !has_record_evidence
            && mask_on_left.is_some()
            && let Some((numeric, cell, kind)) = read.as_ref()
            && numeric.is_cell_version()
            && matches!(cell.base, AddressBase::Load(_))
            && Some(*kind) == crate::kernel::LoadKind::of_type(format.program_type())
            && read_origin.as_ref().is_some_and(|origin| {
                origin.point == **numeric
                    && origin.defining_address == *cell
                    && matches!(origin.displacement.view(), OffsetView::Constant(0))
            })
            && let Some(cast) = synthesize_at_read_origin(numeric, state, |selected| {
                cast_at(selected, Some((cell, true)))
            })
        {
            return Some(cast);
        }
        // Spell the cast's provenance and bounds from the complete read,
        // and its rewritten address from the numeric read.
        if let Some(origin) = split_origin.or(distinct_cell_origin)
            && let Some(source) = synthesize_at_read_origin(&origin.point, state, |selected| {
                cast_at(selected, Some((&origin.defining_address, false)))
            })
            && let Some(source) = with_root_bounds(source)
            && let Some(word) = raise_kernel_term(root, parameter_binding, state, bound_variables)
        {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
        let exact_nested_word = !has_record_evidence
            && read.as_ref().is_some_and(|(numeric, cell, kind)| {
                numeric.is_exact_read()
                    && matches!(cell.base, AddressBase::Load(_))
                    && Some(*kind) == crate::kernel::LoadKind::of_type(format.program_type())
                    && read_origin
                        .as_ref()
                        .is_some_and(|origin| origin.defining_address == *cell)
            });
        // Decode the complete read for the domain and use the numeric word
        // that the cast retained, preserving each read's selection.
        // In a nested load, the address itself can be a saved value.
        // Take the pointer's domain directly from its original read so
        // the saved address and the read need not be one C expression.
        if (computed_word || exact_nested_word)
            && let Some(origin) = &read_origin
            && matches!(origin.displacement.view(), OffsetView::Constant(0))
            && let Some(source) = if exact_nested_word {
                synthesize_complete_pointer_read_domain(
                    origin,
                    target_type,
                    origin.point.is_exact_read(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            } else {
                synthesize_point_read(
                    &origin.point,
                    &origin.defining_address,
                    format.program_type(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
                .and_then(|word| {
                    synthesize_integer_pointer_cast(word, target_type, None, None, false)
                })
            }
            && let Some(word) = raise_kernel_term(root, parameter_binding, state, bound_variables)
        {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
        if mask_on_left.is_none()
            && has_record_evidence
            && let Some(source) = synthesize_bound_nominal_cast_source(
                value,
                parameter_binding,
                state,
                bound_variables,
            )
            && let Some(word) = raise_kernel_term(root, parameter_binding, state, bound_variables)
        {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
        // A masked cast can retain a complete read from a different cell.
        // Its domain may come from a different point or an exact read at
        // the point that supplied the ordinary numeric read.
        if !has_record_evidence
            && mask_on_left.is_some()
            && let Some((origin, numeric, numeric_cell)) = cast_reads
            && origin.defining_address != *numeric_cell
            && (origin.point.id() != numeric.id() || origin.point.is_exact_read())
            && let Some(source) = synthesize_complete_pointer_read_domain(
                origin,
                target_type,
                origin.point.is_exact_read(),
                parameter_binding,
                state,
                bound_variables,
            )
            && let Some(word) = raise_kernel_term(root, parameter_binding, state, bound_variables)
        {
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
        let cast = if let Some(origin) = &split_origin
            && state
                .program_point()
                .pointer_read_point(&origin.defining_address)
                != origin.point
        {
            synthesize_at_read_origin(&origin.point, state, |selected| {
                cast_at(selected, Some((&origin.defining_address, false)))
            })
        } else {
            cast_at(
                state,
                split_origin.map(|origin| (&origin.defining_address, false)),
            )
            .or_else(|| {
                // Equal bytes can outlive the C name that reads them.
                // Scope the entire cast at the retained origin, where its
                // C place still names the recorded numeric word.
                let (numeric, cell, kind) = read.as_ref()?;
                let point = split_origin
                    .as_ref()
                    .map_or(*numeric, |origin| &origin.point);
                synthesize_at_read_origin(point, state, |selected| {
                    let selected_point = selected.program_point();
                    if selected_point.point_for_read(cell, *kind).as_ref() == Some(*numeric)
                        || selected_point.names_exact_read(numeric)
                    {
                        cast_at(selected, Some((cell, false)))
                    } else {
                        None
                    }
                })
            })
        };
        if cast.is_none() {
            note_reason(|| {
                "integer-converted pointer: its word is not a C expression at one point".into()
            });
        }
        return cast.and_then(with_root_bounds);
    }
    if matches!(
        value.address().base,
        AddressBase::Symbolic(_) | AddressBase::ExternalArgument
    ) && let Some(crate::kernel::effective_type::CAccessClass::Struct(class)) =
        value.object_class()
        && value
            .program_type()
            .pointee()
            .and_then(ProgramType::struct_name)
            == Some(class.tag())
        && let Some(source) =
            synthesize_bound_nominal_cast_source(value, parameter_binding, state, bound_variables)
        && let Some(address) =
            raise_integer_address(value.address(), parameter_binding, state, bound_variables)
    {
        return Some(SyntaxTerm::Call {
            name: crate::surface::WITH_ADDRESS.into(),
            arguments: vec![source, address].into(),
        });
    }
    // A parameter, binder or pure call can name the rewritten address of a
    // pointer whose domain still comes from a complete memory read.
    if matches!(
        value.address().base,
        AddressBase::PureFunctionApplication(_)
            | AddressBase::Match(_)
            | AddressBase::Symbolic(_)
            | AddressBase::ExternalArgument
            | AddressBase::ExternalObject(_)
    ) && value.shared().node().qualifiers.is_none()
        && let Some(origin) = value.complete_word_read_origin()
        && matches!(origin.displacement.view(), OffsetView::Constant(0))
        && let Some(word) =
            raise_integer_address(value.address(), parameter_binding, state, bound_variables)
        && let Some(source) = synthesize_complete_pointer_read_domain(
            &origin,
            value.program_type(),
            false,
            parameter_binding,
            state,
            bound_variables,
        )
    {
        return Some(SyntaxTerm::Call {
            name: crate::surface::WITH_ADDRESS.into(),
            arguments: vec![source, word].into(),
        });
    }
    let address_read = value
        .address()
        .as_loaded_value()
        .filter(|read| matches!(read.displacement.view(), OffsetView::Constant(0)));
    // A load is one load at every pointer type; the value being raised is
    // this decoding of it, at the type it was decoded at.
    if let Some(read) = address_read {
        if let Some(holder) = exact_pointer_holder(value, state) {
            return Some(program_operand(holder));
        }
        // An initial member shares its parent's loaded address. Spell the
        // member's own domain before using the load that supplied the parent.
        if matches!(
            value.shared().node().array,
            crate::kernel::KernelArrayObject::Member(_)
        ) && let Some(member) = synthesize_bounded_member_pointer(
            value.shared(),
            value.address(),
            parameter_binding,
            state,
            bound_variables,
        ) {
            return Some(member);
        }
        let loaded = synthesize_point_read(
            &read.point,
            &read.defining_address,
            value.program_type(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        // A rewrite can preserve a parameter's provenance while replacing
        // its address with a loaded word. Name both parts of that pointer.
        if let AddressBase::ExternalObject(variable) = value.provenance().base
            && !value.bounds_are_known()
            && value.shared().node().array.owner() == Some(value.provenance().shared())
            && value.shared().node().qualifiers.is_none()
        {
            let parameter = parameter_binding
                .naming?
                .pointer_with_coordinate(variable)?;
            let source = synthesize_pointer_equality_address(
                parameter,
                value.program_type(),
                parameter_binding,
                state,
                bound_variables,
            )?;
            let word = crate::surface::lowering::click_cast_term(
                loaded,
                ProgramType::UInt64,
                false,
                false,
            );
            return Some(SyntaxTerm::Call {
                name: crate::surface::WITH_ADDRESS.into(),
                arguments: vec![source, word].into(),
            });
        }
        return Some(loaded);
    }
    // The address routes would name the binder, whose name lowers to the
    // binder's own pointer.
    match binder_addressed {
        Some(BinderAddressed::Foreign) => {
            // The binder names the address. A complete read can name the
            // separate opaque domain that supplied the pointer's provenance.
            if !value.bounds_are_known()
                && value.shared().node().array.owner() == Some(value.provenance().shared())
                && value.shared().node().qualifiers.is_none()
                && let Some(read) = value.provenance().as_loaded_value()
                && matches!(read.displacement.view(), OffsetView::Constant(0))
                && let Some(pointer) = synthesize_point_read(
                    &read.point,
                    &read.defining_address,
                    value.program_type(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
                && let Some(address) = synthesize_surface_pointer_expression(
                    value.address(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            {
                return Some(SyntaxTerm::Call {
                    name: crate::surface::WITH_ADDRESS.into(),
                    arguments: vec![
                        pointer,
                        crate::surface::lowering::click_cast_term(
                            address,
                            ProgramType::UInt64,
                            false,
                            false,
                        ),
                    ]
                    .into(),
                });
            }
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "pointer at a proof binder's address with another provenance: no retained form spells it"
                    .into()
            });
            return None;
        }
        Some(BinderAddressed::UnnamedOwn) => {
            crate::surface::proof::raise_lower_audit::note_reason(|| {
                "proof binder's own pointer: no live name holds it".into()
            });
            return None;
        }
        _ => {}
    }
    if let Some(local) = exact_pointer_holder(value, state) {
        return Some(SyntaxTerm::ProgramExpression(local));
    }
    if let Some(member) = synthesize_bounded_member_pointer(
        value.shared(),
        value.address(),
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(member);
    }
    if let Some(member) = raise_member_byte_view(
        value,
        value.program_type(),
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(member);
    }
    let mut expression = synthesize_pointer_equality_address(
        value.address(),
        value.program_type(),
        parameter_binding,
        state,
        bound_variables,
    )?;
    expression = spelled_with_kept_bounds(
        expression,
        value.program_type(),
        &value.shared().node().array,
        parameter_binding,
        state,
    )?;
    expression = with_root_bounds(expression)?;
    // A literal can carry the complete admitted pointer. Rebuilding it from
    // the address alone discards its declaration's qualifiers and domain.
    if let SyntaxTerm::ProgramExpression(ProgramExpression::Value(held)) = &mut expression
        && held
            .value()
            .pointer()
            .is_some_and(|p| p.address() == value.address())
    {
        *held = ProgramValue::Pointer(value.clone()).into();
    }
    Some(expression)
}

/// Keep the word read in the C cast operand. A historical word read scopes
/// the cast. A masked read through a historical address can bind that
/// address and read the tag word at the cast's point.
fn synthesize_integer_pointer_cast(
    word: SyntaxTerm,
    target_type: ProgramType,
    mask_on_left: Option<bool>,
    read_at_cast: Option<SyntaxTerm>,
    allow_saved_address: bool,
) -> Option<SyntaxTerm> {
    // A call result carries its pointer domain. Cast that result
    // directly and supply the masked numeric address separately.
    if let (SyntaxTerm::BitwiseAnd(left, right), Some(on_left)) = (&word, mask_on_left)
        && read_at_cast.is_none()
        && let source @ SyntaxTerm::RegionResult(_) = if on_left {
            right.as_ref()
        } else {
            left.as_ref()
        }
    {
        let pointer = synthesize_observation_operand(source.clone(), target_type)?;
        return Some(SyntaxTerm::Call {
            name: crate::surface::WITH_ADDRESS.into(),
            arguments: vec![pointer, word].into(),
        });
    }
    let (read, mask) = match (word, mask_on_left) {
        (SyntaxTerm::BitwiseAnd(left, right), Some(true)) => (*right, Some((left, true))),
        (SyntaxTerm::BitwiseAnd(left, right), Some(false)) => (*left, Some((right, false))),
        (word, _) => (word, None),
    };
    if read_at_cast.is_some() && mask_on_left.is_some() && mask.is_none() {
        return None;
    }
    let struct_target = matches!(target_type.pointee(), Some(ProgramType::Struct(_)));
    let cast = |mut read: SyntaxTerm| {
        // The parser refuses a pointer cast of a word read through another
        // point's address, so that address is bound first.
        let bind_address = allow_saved_address && mask.is_some()
            || crate::surface::parser::cast_operand_reads_another_point(&read);
        let name = "saved_pointer";
        let mut place = &mut read;
        let mut saved_pointer = None;
        // Comparisons of two pointers at the same address can distinguish
        // their complete C representations. They require the cast's
        // original read and keep the existing spelling path.
        if bind_address {
            loop {
                let pointer = match place {
                    SyntaxTerm::MemoryLoad { pointer, .. } => pointer,
                    SyntaxTerm::CUnary {
                        operand,
                        op: CUnaryOp::TypedLoad(_) | CUnaryOp::Load,
                    } => operand,
                    _ => break,
                };
                if crate::surface::lowering::contract_expression_as_program_expression(pointer)
                    .is_none()
                {
                    saved_pointer = Some(std::mem::replace(
                        pointer.as_mut(),
                        SyntaxTerm::Binding(name.into()),
                    ));
                    break;
                }
                place = pointer.as_mut();
            }
        }
        let word = match mask {
            Some((mask, true)) => SyntaxTerm::BitwiseAnd(mask, Box::new(read)),
            Some((mask, false)) => SyntaxTerm::BitwiseAnd(Box::new(read), mask),
            None => read,
        };
        // The node the parser builds for the written cast, so the raised
        // cast lowers as the written one does.
        let cast = if struct_target
            && let Some(operand) =
                crate::surface::lowering::contract_expression_as_program_expression(&word)
        {
            crate::surface::lowering::contract_c_unary(
                word,
                ProgramExpression::Cast {
                    expression: Box::new(operand),
                    target_type,
                    integer_mode: crate::kernel::IntegerCastMode::Standard,
                    pointee_struct_size: None,
                    pointee_volatile: false,
                    pointee_constant: false,
                    explicit_qualification: false,
                },
            )
        } else if struct_target && crate::surface::parser::cast_operand_reads_another_point(&word) {
            return None;
        } else {
            crate::surface::lowering::click_cast_term(word, target_type, false, false)
        };
        Some(match saved_pointer {
            Some(value) => SyntaxTerm::Let {
                name: name.into(),
                click_type: Some(ClickType::Program(InterfaceType::Opaque.ptr())),
                value: Box::new(value),
                body: Box::new(cast),
            },
            None => cast,
        })
    };
    if let Some(read_at_cast) = read_at_cast {
        return cast(read_at_cast);
    }
    match read {
        SyntaxTerm::At {
            selector,
            expression,
        } => Some(SyntaxTerm::At {
            selector,
            expression: Box::new(cast(*expression)?),
        }),
        SyntaxTerm::Old(expression) => Some(SyntaxTerm::Old(Box::new(cast(*expression)?))),
        read => cast(read),
    }
}

/// A returned record has no C local. Bind its result before selecting the
/// array: casting the record address to the element type loses member bounds.
fn returned_array_member(
    address: &Address,
    width: u32,
    pointer_type: ProgramType,
) -> Option<SyntaxTerm> {
    let OffsetView::Constant(offset) = address.offset.view() else {
        return None;
    };
    let offset = u32::try_from(offset).ok()?;
    let base = address.with_offset(AddressOffset::constant(0));
    let (region, ty) = SYNTHESIS_RECORDED_POINTS.with(|points| {
        let points = points.borrow();
        let points = points.as_ref()?;
        let region = points.call_result_naming_pointer(&base)?;
        let result = points.region_result_value(&region).ok()?;
        Some((region, result.value().program_type()))
    })?;
    let tag = ty.pointee()?.struct_name()?;
    SYNTHESIS_STRUCT_OWNERS.with(|owners| {
        let owners = owners.borrow();
        let structs = &owners.as_ref()?.structs;
        let mut layout = structs.get(tag)?;
        // The array may lie inside structs embedded in the record. Follow
        // the one that contains it, extending the member's path.
        let (mut path, mut inner_offset) = (String::new(), offset);
        let field = loop {
            if let Some((name, field)) = layout.fields_from_byte_offset(inner_offset).next()
                && field.offset() == inner_offset.into()
                && field.byte_width() == width
                && scalar_array_field_element_type(field).map(ProgramType::ptr)
                    == Some(pointer_type)
            {
                path.push_str(name);
                break field;
            }
            let (name, embedded) = layout.embedded_struct_at(inner_offset)?;
            path.push_str(name);
            path.push('.');
            inner_offset -= embedded.offset().bytes()?;
            layout = structs.get(embedded.struct_name()?)?;
        };
        let name = "returned_record";
        let base = ProgramExpression::Variable(name.into());
        let (_, member) = scalar_array_member_place(&base, &path, field, offset.into());
        Some(SyntaxTerm::Let {
            name: name.into(),
            click_type: Some(ClickType::Program(InterfaceType::struct_type(tag).ptr())),
            value: Box::new(SyntaxTerm::RegionResult(region)),
            body: Box::new(member),
        })
    })
}

/// Spell a scalar member pointer through the member that supplies its bounds.
/// A one-past pointer keeps that member even at the next member's address.
fn synthesize_bounded_member_pointer(
    pointer: &crate::kernel::SharedPointer,
    address: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let value = pointer.node();
    let bounds = value.array.bounds()?;
    let width = bounds.written_width().word32_constant()?;
    if bounds.start == value.address {
        if matches!(address.base, AddressBase::Temporary(_))
            && let Some(member) = returned_array_member(address, width, value.program_type)
        {
            return Some(member);
        }
        return synthesize_member_subobject_address(
            address,
            width,
            value.program_type,
            parameter_binding,
            state,
        )
        .or_else(|| {
            synthesize_cast_member_address(
                pointer,
                address,
                width,
                parameter_binding,
                state,
                bound_variables,
            )
        });
    }
    let start = bounds.start.export().ok()?;
    if value.program_type.pointee_width()? != width
        || address
            .shared_element_index_from_base_with_width(&start, width)?
            .operand_view()
            .word32_constant()
            != Some(1)
    {
        return None;
    }
    let member = synthesize_member_address_in(&start, width, value.program_type, || {
        range_struct_owners(parameter_binding, state)
            .into_iter()
            .filter(|owner| {
                let pointer = owner.pointer.shared().node();
                pointer.provenance == value.provenance
                    && pointer.array.owner() == value.array.owner()
            })
    })?;
    Some(SyntaxTerm::Add(
        Box::new(member),
        Box::new(program_operand(
            crate::kernel::program_expression::int32_literal(1),
        )),
    ))
}

/// A member subobject pointer whose bounds cover one scalar or pointer leaf of
/// a named struct owner: `&p->child.value`, retaining both the pointee type and
/// the subobject domain that `byte_offset(p, k)` discards.
fn synthesize_member_subobject_address(
    pointer: &Address,
    width: u32,
    program_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    synthesize_member_address_in(pointer, width, program_type, || {
        range_struct_owners(parameter_binding, state)
    })
}

/// The exact loaded owner may have acquired its field layout through a cast.
/// Use the written cast to select the declared member and its own bounds.
fn synthesize_cast_member_address(
    pointer: &crate::kernel::SharedPointer,
    address: &Address,
    width: u32,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let value = pointer.node();
    let source = value.qualifiers.as_ref()?.member_cast.as_ref()?;
    let base = value.provenance.export().ok()?;
    if !matches!(base.base, AddressBase::Load(_))
        || !matches!(base.offset.view(), OffsetView::Constant(0))
    {
        return None;
    }
    let expression =
        synthesize_surface_pointer_expression(&base, parameter_binding, state, bound_variables)?;
    let character = synthesize_observation_operand(expression, source.character_view)?;
    let character =
        crate::surface::lowering::contract_expression_as_program_expression(&character)?;
    let layout = SYNTHESIS_STRUCT_OWNERS.with(|slot| {
        slot.borrow()
            .as_ref()?
            .structs
            .get(source.tag.as_ref())
            .cloned()
    })?;
    let owner = StructOwner {
        base: ProgramExpression::Cast {
            expression: Box::new(character),
            target_type: ProgramType::struct_type(source.tag.as_ref()).ptr(),
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct_size: source.size,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        },
        pointer: crate::kernel::Pointer::new(
            base,
            ProgramType::struct_type(source.tag.as_ref()).ptr(),
        ),
        layout,
    };
    synthesize_member_address_in(address, width, value.program_type, || [owner])
}

/// Name a member through the proof binder whose pointer supplied its domain.
fn synthesize_binder_member_address(
    value: &crate::kernel::Pointer,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let node = value.shared().node();
    if !matches!(node.array, crate::kernel::KernelArrayObject::Member(_)) {
        return None;
    }
    let bounds = node.array.bounds()?;
    if bounds.start != node.address {
        return None;
    }
    let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&value.provenance().base, value.provenance().offset.view())
    else {
        return None;
    };
    let name = folds::binder_name(false, *variable)
        .or_else(|| bound_variables.get(variable).cloned())
        .or_else(|| proof_binder_name(*variable))?;
    let width = bounds.written_width().word32_constant()?;
    let held = PROOF_BINDER_VALUES.with(|slot| {
        let slot = slot.borrow();
        let SyntaxTerm::ProgramExpression(expression) = slot.get(&name)? else {
            return None;
        };
        Some(expression.pointer_literal()?.clone())
    })?;
    if held.provenance() != value.provenance() {
        return None;
    }
    let crate::kernel::effective_type::CAccessClass::Struct(record) = held.object_class()? else {
        return None;
    };
    let layout = SYNTHESIS_STRUCT_OWNERS
        .with(|slot| slot.borrow().as_ref()?.structs.get(record.tag()).cloned())?;
    synthesize_member_address_in(value.address(), width, value.program_type(), || {
        [StructOwner {
            base: ProgramExpression::Variable(name.into()),
            pointer: held,
            layout,
        }]
    })
}

fn synthesize_member_address_in<Owners: IntoIterator<Item = StructOwner>>(
    pointer: &Address,
    width: u32,
    program_type: ProgramType,
    owners: impl FnOnce() -> Owners,
) -> Option<SyntaxTerm> {
    // A record member is itself an addressable place. Its scalar leaves
    // can share the same offset and extent but have different types.
    if let Some(record @ ProgramType::Struct(name)) = program_type.pointee() {
        return owners().into_iter().find_map(|owner| {
            let offset = pointer
                .shared_element_index_from_base_with_width(&owner.pointer, 1)?
                .operand_view()
                .word32_constant()?;
            let field = owner.layout.embedded_struct_field(offset, name.name())?;
            if owner.layout.field(field)?.byte_width() != width {
                return None;
            }
            let place = SyntaxTerm::Field {
                base: Box::new(program_operand(owner.base.clone())),
                field: field.to_owned(),
                field_type: None,
                lowered: crate::kernel::program_expression::pointer_offset_bytes(
                    owner.base, offset,
                ),
                offset_bytes: offset.into(),
            };
            Some(SyntaxTerm::CUnary {
                operand: Box::new(place),
                op: CUnaryOp::Subobject {
                    width,
                    record: Some(record),
                },
            })
        });
    }
    let pointee = program_type.pointee_type();
    let void_view = program_type == ProgramType::Void.ptr();
    if !void_view && pointee.is_none_or(|ty| ty.byte_width() != width) {
        return None;
    }
    for owner in owners() {
        let bytes = pointer
            .shared_element_index_from_base_with_width(&owner.pointer, 1)
            .and_then(|index| index.operand_view().word32_constant());
        let mut matches = owner
            .layout
            .typed_leaf_fields()
            .filter(|(_, field_offset, ty)| {
                let field = ty.to_kernel_type();
                let here = match field_offset.bytes() {
                    Some(field_bytes) => bytes == Some(field_bytes),
                    None => owner.pointer.offset_by_layout(*field_offset) == *pointer,
                };
                here && field.byte_width() == width && (void_view || Some(field) == pointee)
            });
        let (Some((field_path, offset, interface_type)), None) = (matches.next(), matches.next())
        else {
            continue;
        };
        let field_pointer = ProgramExpression::Subobject {
            pointer: Box::new(owner_field_pointer(&owner.base, offset)),
            width,
        };
        let read = ProgramExpression::TypedLoad {
            pointer: Box::new(field_pointer),
            value_type: interface_type.to_kernel_type(),
            volatile: false,
            pointee_constant: false,
            access_class: None,
            source: Default::default(),
        };
        let field_term = SyntaxTerm::Field {
            base: Box::new(program_operand(owner.base)),
            field: field_path.to_owned(),
            field_type: Some(interface_type),
            lowered: read.clone(),
            offset_bytes: offset,
        };
        let member = SyntaxTerm::CUnary {
            operand: Box::new(field_term),
            op: CUnaryOp::split(&ProgramExpression::AddressOf(Box::new(read)))?.0,
        };
        return Some(if void_view {
            // Implicit object-pointer conversion preserves the member's
            // bounds and can be printed as a void-typed binding.
            SyntaxTerm::CUnary {
                operand: Box::new(member),
                op: CUnaryOp::Cast(CastShape::new(
                    ProgramType::Void.ptr(),
                    crate::kernel::IntegerCastMode::PointerCoercion,
                )),
            }
        } else {
            member
        });
    }
    None
}

/// A pointer with checked whole-allocation bounds (`ArrayObject::allocation()`)
/// on a base whose bare address has opaque bounds (such as a symbolic parameter
/// cast via `node as (uint8 *) as (struct rb_node *)`) loses its byte-view root
/// bounds if spelled bare. Restore the character-view cast (and retag to
/// `program_type` when non-character) so the spelling lowers back to the exact
/// pointer.
fn spelled_with_checked_root_bounds(
    expression: SyntaxTerm,
    address: &Address,
    program_type: ProgramType,
    checked_root_bounds: bool,
) -> Option<SyntaxTerm> {
    if !checked_root_bounds
        || program_type == ProgramType::Opaque.ptr()
        || *address == Address::null()
        || address.base.is_function()
        || matches!(
            program_type,
            ProgramType::Pointer(interned!(ProgramType::Function(_)))
        )
        || crate::kernel::Pointer::new(address.clone(), program_type).bounds_are_known()
    {
        return Some(expression);
    }
    if program_type.is_character_pointer() {
        let mut inner = &expression;
        while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = inner {
            inner = expression;
        }
        let already_cast = matches!(
            inner,
            SyntaxTerm::CUnary {
                op: CUnaryOp::Cast(shape),
                ..
            } if shape.target_type == program_type
        );
        if already_cast {
            Some(expression)
        } else {
            synthesize_observation_operand(expression, program_type)
        }
    } else {
        let byte_view = synthesize_observation_operand(expression, ProgramType::UInt8.ptr())?;
        synthesize_observation_operand(byte_view, program_type)
    }
}

/// The opposite case: a character pointer that kept the bounds of the object
/// pointer it was converted from, as `memcpy(d, ...)` keeps those of `int *d`.
/// `d as (uint8 *)` would form the whole allocation's byte view, so the
/// conversion goes through Click's untyped pointer, which keeps the value:
/// `(d as Pointer) as (uint8 *)`.
fn spelled_with_kept_bounds(
    expression: SyntaxTerm,
    program_type: ProgramType,
    array: &crate::kernel::KernelArrayObject,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    if !program_type.is_character_pointer() {
        return Some(expression);
    }
    let whole_allocation = matches!(array, crate::kernel::KernelArrayObject::Allocation);
    let mut inner = &expression;
    while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = inner {
        inner = expression;
    }
    let source = match inner {
        SyntaxTerm::CUnary {
            operand,
            op: CUnaryOp::Cast(shape),
        } if shape.target_type == program_type => operand,
        _ => inner,
    };
    let spelled = spelled_pointer_type(source, parameter_binding, state);
    if !spelled.ty.is_some_and(|ty| {
        ty.is_thin_pointer() && !ty.is_character_pointer() && ty != ProgramType::Opaque.ptr()
    }) {
        return Some(expression);
    }
    let mut kept = if whole_allocation {
        // A plain pointer name already has its allocation's view here, unless
        // it points to pointers, whose direct byte view Click refuses.
        let holds_pointers = spelled
            .ty
            .and_then(ProgramType::pointee_type)
            .is_some_and(ProgramType::is_pointer);
        if !spelled.displaced && !spelled.names_object && !holds_pointers {
            return Some(expression);
        }
        synthesize_allocation_byte_view(source.clone(), program_type)?
    } else {
        synthesize_observation_operand(
            synthesize_observation_operand(source.clone(), ProgramType::Opaque.ptr())?,
            program_type,
        )?
    };
    // Put the conversion back inside the selectors the source was read at.
    let mut selectors = Vec::new();
    let mut outer = &expression;
    while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = outer {
        selectors.push(outer);
        outer = expression;
    }
    for selector in selectors.into_iter().rev() {
        kept = match selector {
            SyntaxTerm::At { selector, .. } => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(kept),
            },
            _ => SyntaxTerm::Old(Box::new(kept)),
        };
    }
    Some(kept)
}

/// What [`spelled_pointer_type`] reads off a raised pointer spelling.
struct SpelledPointer {
    ty: Option<ProgramType>,
    /// The spelling is an offset from the pointer it names.
    displaced: bool,
    /// The spelling names an array or struct local, not a pointer value.
    names_object: bool,
}

/// The type a raised pointer spelling has. `p + k`, `&p[k]` and
/// `byte_offset(p, k)` keep the type of `p`; an array names its first element
/// and a struct local its own object. This follows only the written spine to
/// its one name.
fn spelled_pointer_type(
    spelled: &SyntaxTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> SpelledPointer {
    let mut term = spelled;
    let mut displaced = false;
    loop {
        term = match term {
            SyntaxTerm::Add(pointer, _) | SyntaxTerm::Subtract(pointer, _) => pointer,
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::PointerOffsetBytes(_),
            } => operand,
            _ => break,
        };
        displaced = true;
    }
    let mut result = SpelledPointer {
        ty: spelled_declared_type(term, parameter_binding, state),
        displaced,
        names_object: false,
    };
    let Some(mut expression) = contract_expression_to_program_expression(term) else {
        return result;
    };
    loop {
        expression = match expression {
            ProgramExpression::Add(pointer, _)
            | ProgramExpression::Subtract(pointer, _)
            | ProgramExpression::PointerOffsetBytes { pointer, .. } => *pointer,
            ProgramExpression::AddressOf(place) => match *place {
                ProgramExpression::Index(pointer, _) => *pointer,
                _ => return result,
            },
            _ => break,
        };
        result.displaced = true;
    }
    if let ProgramExpression::Variable(name) = &expression
        && let Some(object) = state.locals().array_object_element_type(name).or_else(|| {
            state.locals().aggregate_layout(name)?;
            name.struct_name().map(ProgramType::struct_type)
        })
    {
        result.ty = Some(object.ptr());
        result.names_object = true;
    } else {
        result.ty = spelled_declared_type(
            &SyntaxTerm::ProgramExpression(expression),
            parameter_binding,
            state,
        );
    }
    result
}

/// The element `a + i` of a struct array whose member starts at `start`, where
/// `i` is not constant: `start`'s offset is the element's own scaled step, then
/// the member's constant displacement. `None` when `start` is a constant
/// distance from its base, which the named struct owners cover.
fn raise_struct_element_owner(
    start: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<StructOwner> {
    let object = match start.offset.view() {
        OffsetView::Add(object, member) if matches!(member.view(), OffsetView::Constant(_)) => {
            start.with_offset(object.clone())
        }
        _ => start.clone(),
    };
    let owner = range_struct_owners(parameter_binding, state)
        .into_iter()
        .find(|owner| {
            crate::instrumentation::record_deterministic_work(1);
            direct_element_displacement(&object, owner.pointer.address()).is_some_and(|step| {
                matches!(
                    step.view(),
                    OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
                )
            })
        })?;
    let struct_pointer = owner.pointer.program_type();
    let element =
        synthesize_surface_pointer_expression(&object, parameter_binding, state, bound_variables)?;
    let element =
        if spelled_pointer_type(&element, parameter_binding, state).ty == Some(struct_pointer) {
            element
        } else {
            synthesize_observation_operand(element, struct_pointer)?
        };
    Some(StructOwner {
        base: contract_expression_to_program_expression(&element)?,
        pointer: crate::kernel::Pointer::new(object, struct_pointer),
        layout: owner.layout,
    })
}

/// The element of the array `owner` points into that contains `start`, a
/// constant distance after it: `owner + k`. Otherwise `owner` itself.
fn struct_element_containing(owner: StructOwner, start: &Address) -> StructOwner {
    let element = (|| {
        let stride = owner.layout.size().bytes()?;
        let distance = start
            .shared_element_index_from_base_with_width(&owner.pointer, 1)?
            .operand_view()
            .word32_constant()?;
        // A distance before `owner` is no element of the array.
        i32::try_from(distance).ok()?;
        distance.checked_div(stride)
    })();
    let Some(element) = element.filter(|element| *element != 0) else {
        return owner;
    };
    let stride = owner.layout.size().bytes().unwrap_or_default();
    StructOwner {
        base: ProgramExpression::Add(
            Box::new(owner.base),
            Box::new(crate::kernel::program_expression::int32_literal(element)),
        ),
        pointer: crate::kernel::Pointer::new(
            owner.pointer.offset_by_bytes(element * stride),
            owner.pointer.program_type(),
        ),
        layout: owner.layout,
    }
}

/// The struct local, or the local array of structs, that `start` lies in,
/// found by the local's slot.
fn raise_local_struct_owner(start: &Address, state: &ExecutionState) -> Option<StructOwner> {
    let locals = state.locals();
    let slot = start.with_offset(AddressOffset::constant(0));
    let binding = locals
        .name_for_slot(&slot)
        .filter(|binding| binding.source_spelling().is_some())?;
    let aggregate = locals.aggregate_object_pointer(binding).is_some();
    let struct_name = if aggregate {
        binding.struct_name()?
    } else {
        locals.array_object_element_type(binding)?.struct_name()?
    };
    let layout = SYNTHESIS_STRUCT_OWNERS
        .with(|slot| slot.borrow().as_ref()?.structs.get(struct_name).cloned())?;
    let struct_pointer = layout.record_type()?.to_kernel_type().ptr();
    let object = ProgramExpression::Variable(surface_local_name(binding));
    Some(StructOwner {
        base: if aggregate {
            ProgramExpression::AddressOf(Box::new(object))
        } else {
            object
        },
        pointer: crate::kernel::Pointer::new(slot, struct_pointer),
        layout,
    })
}

/// The bytes of one struct member, as `decode_signed(&s->y)` reads them, or a
/// position inside them, as `memmove(s->x, s->x + 1, n)` passes. The
/// pointer's bounds are the member's extent, so they select the member, and
/// `s` or an offset from it would name wider bounds. `None` when the bounds
/// are not a declared member's, the member already has the view's type, or
/// the position in it is not constant.
fn raise_member_byte_view(
    pointer: &crate::kernel::Pointer,
    view: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if !view.is_character_pointer() {
        return None;
    }
    let bounds = pointer.bounds()?;
    let start = bounds.start();
    let width = bounds.constant_width()?;
    let position = if start == pointer.address() {
        0
    } else {
        pointer
            .address()
            .shared_element_index_from_base_with_width(start, 1)?
            .operand_view()
            .word32_constant()
            .filter(|position| *position <= width)?
    };
    let element = raise_local_struct_owner(start, state)
        .or_else(|| raise_struct_element_owner(start, parameter_binding, state, bound_variables))
        .map(|owner| struct_element_containing(owner, start));
    let member = |program_type| {
        synthesize_member_address_in(start, width, program_type, || match &element {
            Some(element) => vec![element.clone()],
            None => range_struct_owners(parameter_binding, state)
                .into_iter()
                .map(|owner| struct_element_containing(owner, start))
                .collect(),
        })
    };
    if member(view).is_some() {
        return None;
    }
    // The lookup at `void *` finds the member whatever its type, and writes
    // that conversion around it.
    let SyntaxTerm::CUnary {
        operand,
        op: CUnaryOp::Cast(_),
    } = member(ProgramType::Void.ptr())?
    else {
        return None;
    };
    let bytes = synthesize_observation_operand(
        synthesize_observation_operand(*operand, ProgramType::Opaque.ptr())?,
        view,
    )?;
    if position == 0 {
        Some(bytes)
    } else {
        synthesize_byte_offset(bytes, position)
    }
}

fn synthesize_pointer_equality_address(
    pointer: &Address,
    program_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, state, bound_variables)?;
    // Storage alone has the unsigned byte view. A full pointer pair
    // also retains the view of each operand at the comparison.
    if program_type.is_character_pointer()
        && matches!(pointer.base, AddressBase::StringLiteral { .. })
        && let SyntaxTerm::ProgramExpression(ProgramExpression::Value(held)) = &expression
        && let Some(literal) = held.value().pointer()
    {
        return Some(program_operand(ProgramExpression::value(
            ProgramValue::Pointer(literal.clone().with_type(program_type)),
        )));
    }
    // A local or a saved call result can name the right address through
    // a different pointer type. Inspect the name at the selected point,
    // then put the conversion inside the original point selectors.
    let mut inner = &expression;
    while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = inner {
        inner = expression;
    }
    let declared = match inner {
        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name)) => state
            .locals()
            .array_object_element_type(name)
            .map(ProgramType::ptr)
            .or_else(|| name.program_type())
            .or_else(|| {
                let (parameter, _) = parameter_binding.naming?.pointer_source(pointer)?;
                (crate::surface::surface_parameter_binding(parameter.binding_name()) == *name)
                    .then(|| parameter.interface_type().to_kernel_type())
            }),
        SyntaxTerm::RegionResult(region) => SYNTHESIS_RECORDED_POINTS.with(|points| {
            let value = points.borrow().as_ref()?.region_result_value(region).ok()?;
            Some(value.value().program_type())
        }),
        // A pointer to a C++ base class can hold the address of a derived
        // object, whose name gives the derived type.
        SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(object))
            if let ProgramExpression::Variable(name) = object.as_ref() =>
        {
            let base = program_type.pointee().and_then(ProgramType::struct_name);
            let object = state
                .locals()
                .aggregate_layout(name.clone())
                .and_then(|layout| layout.program_type().struct_name());
            if let (Some(base), Some(object)) = (base, object)
                && base != object
            {
                return synthesize_observation_operand(expression, program_type);
            }
            None
        }
        _ => None,
    };
    // A byte displacement keeps the base's type, even when it
    // names a field whose address was taken at a different type.
    if matches!(
        inner,
        SyntaxTerm::CUnary {
            op: CUnaryOp::PointerOffsetBytes(_),
            ..
        } | SyntaxTerm::ProgramExpression(ProgramExpression::PointerOffsetBytes { .. })
    ) || declared.is_some_and(|ty| ty.is_thin_pointer() && ty != program_type)
    {
        return synthesize_observation_operand(expression, program_type);
    }
    if matches!(
        inner,
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(..) | ProgramExpression::Subtract(..))
            | SyntaxTerm::Add(..)
            | SyntaxTerm::Subtract(..)
    ) {
        retype_pointer_arithmetic(
            expression,
            program_type,
            pointer,
            parameter_binding,
            state,
            bound_variables,
        )
    } else {
        spelled_at_character_view(expression, pointer, state, program_type)
    }
}

/// `expression`, raised for `pointer`, written at `program_type`. An
/// expression that reads no other point is cast whole,
/// `(p + i) as (int32 *)`. The parser refuses a pointer cast of an operand
/// that reads another point, so one that does is written from `pointer`'s
/// undisplaced base, cast inside its own point, and the element index at
/// `program_type`'s width: `old(p as (int32 *)) + i`. That index is the one
/// whose scaled width reaches `pointer` from that base.
fn retype_pointer_arithmetic(
    expression: SyntaxTerm,
    program_type: ProgramType,
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    use crate::surface::parser::cast_operand_reads_another_point;
    use crate::surface::proof::raise_lower_audit::note_reason;
    // A selector around the sum does not make an inner read current.
    // In old(p + (n - at(head, n))) the cast must still go on p.
    let mut sum = &expression;
    while let SyntaxTerm::Old(inner)
    | SyntaxTerm::At {
        expression: inner, ..
    } = sum
    {
        sum = inner;
    }
    if !cast_operand_reads_another_point(sum) {
        return synthesize_observation_operand(expression, program_type);
    }
    let width = program_type.pointee_width()?;
    let base_in_its_point = |base: &SyntaxTerm| {
        !cast_operand_reads_another_point(base)
            || matches!(base, SyntaxTerm::Old(_) | SyntaxTerm::At { .. })
    };
    // A byte view of a sum whose every scaled term steps one byte: the sum,
    // and each sum nested in its base, already steps bytes, so its innermost
    // base cast to the view is the same pointer.
    fn cast_innermost_base(
        expression: &SyntaxTerm,
        program_type: ProgramType,
        base_in_its_point: &dyn Fn(&SyntaxTerm) -> bool,
    ) -> Option<SyntaxTerm> {
        match expression {
            SyntaxTerm::Old(inner) => Some(SyntaxTerm::Old(Box::new(cast_innermost_base(
                inner,
                program_type,
                base_in_its_point,
            )?))),
            SyntaxTerm::At {
                selector,
                expression,
            } => Some(SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(cast_innermost_base(
                    expression,
                    program_type,
                    base_in_its_point,
                )?),
            }),
            SyntaxTerm::Add(base, index) => Some(SyntaxTerm::Add(
                Box::new(cast_innermost_base(base, program_type, base_in_its_point)?),
                index.clone(),
            )),
            base if base_in_its_point(base) => {
                synthesize_observation_operand(base.clone(), program_type)
            }
            _ => None,
        }
    }
    if width == 1
        && byte_stepped(&pointer.offset)
        && matches!(sum, SyntaxTerm::Add(..))
        && let Some(cast) = cast_innermost_base(&expression, program_type, &base_in_its_point)
    {
        return Some(cast);
    }
    let origin = pointer.with_offset(AddressOffset::constant(0));
    let Some(index) = synthesis_element_index(pointer, &origin, width) else {
        note_reason(|| {
            let variant = |text: String| {
                text.split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string()
            };
            format!(
                "pointer arithmetic reading another point: no index of width {width} reaches it \
                 from its base (base {}, offset {})",
                variant(format!("{:?}", pointer.base)),
                variant(format!("{:?}", pointer.offset))
            )
        });
        return None;
    };
    let base =
        synthesize_surface_pointer_expression(&origin, parameter_binding, state, bound_variables)?;
    if !base_in_its_point(&base) {
        note_reason(|| {
            "pointer arithmetic reading another point: its base reads more than one point".into()
        });
        return None;
    }
    let index = pointer_indices::raise(
        index.operand_view(),
        parameter_binding,
        state,
        bound_variables,
    )?;
    Some(SyntaxTerm::Add(
        Box::new(synthesize_observation_operand(base, program_type)?),
        Box::new(index),
    ))
}

/// Whether `offset` has a scaled term and every one steps one byte, so no
/// element width but one reaches it.
fn byte_stepped(offset: &AddressOffset) -> bool {
    fn walk(offset: &AddressOffset, scaled: &mut bool) -> bool {
        match offset.view() {
            OffsetView::Add(left, right) => walk(left, scaled) && walk(right, scaled),
            OffsetView::Int32Scaled { byte_width, .. }
            | OffsetView::Int64Scaled { byte_width, .. } => {
                *scaled = true;
                byte_width == 1
            }
            OffsetView::Constant(_) => true,
            _ => false,
        }
    }
    let mut scaled = false;
    walk(offset, &mut scaled) && scaled
}

fn is_materialized_address(pointer: &Address) -> bool {
    matches!(&pointer.base, AddressBase::AutomaticLocal { binding, .. } if binding.is_temporary())
}

fn synthesize_materialized_result(pointer: &Address) -> Option<SyntaxTerm> {
    SYNTHESIS_RECORDED_POINTS.with(|points| {
        points
            .borrow()
            .as_ref()?
            .produced_address_expression(pointer)
    })
}

/// `byte_offset(expression, bytes)`, inside any program point selector,
/// as the parser builds it.
fn synthesize_byte_offset(expression: SyntaxTerm, bytes: u32) -> Option<SyntaxTerm> {
    Some(match expression {
        SyntaxTerm::At {
            selector,
            expression,
        } => SyntaxTerm::At {
            selector,
            expression: Box::new(synthesize_byte_offset(*expression, bytes)?),
        },
        SyntaxTerm::Old(expression) => {
            SyntaxTerm::Old(Box::new(synthesize_byte_offset(*expression, bytes)?))
        }
        expression => crate::surface::lowering::byte_offset_term(expression, bytes),
    })
}

fn synthesize_surface_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("pointer", &pointer),
        || {
            synthesize_surface_pointer_expression_unaudited(
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )
        },
    )
}

fn synthesize_surface_pointer_expression_unaudited(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let raised = synthesize_surface_pointer_expression_routes(
        pointer,
        parameter_binding,
        state,
        bound_variables,
    );
    if raised.is_none() {
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            let variant = |text: String| {
                text.split(|c: char| !c.is_alphanumeric())
                    .next()
                    .unwrap_or("")
                    .to_string()
            };
            format!(
                "pointer unspelled: base {}, offset {}",
                variant(format!("{:?}", pointer.base)),
                variant(format!("{:?}", pointer.offset))
            )
        });
    }
    if raised.is_none()
        && let Some(read) = pointer.as_loaded_value()
    {
        // Audit only: say what kind of loaded pointer no route spelled.
        crate::surface::proof::raise_lower_audit::note_reason(|| {
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let slot = slot.borrow();
                let points = slot.as_ref();
                if let Some(id) = read.point.read_version_id() {
                    let named = points.is_some_and(|points| points.point_name(id).is_some());
                    return format!(
                        "pointer load at a point: {}",
                        if named {
                            "its point is named, no route spelled it"
                        } else {
                            "its version point has no name"
                        }
                    );
                }
                let recorded =
                    points.is_some_and(|points| points.point_naming_read(&read.point).is_some());
                format!(
                    "pointer load at a snapshot: memory matches {} recorded point (read site: {})",
                    if recorded { "a" } else { "no" },
                    if read.point.read_site().is_some() {
                        "yes"
                    } else {
                        "no"
                    }
                )
            })
        });
    }
    raised
}

/// The address of a global or static object, or of a byte of it, where a local
/// of the same name hides it: `old(&g)`. The function's entry has no local of
/// its own yet, and an object's address does not change.
fn hidden_static_object_address(pointer: &Address, state: &ExecutionState) -> Option<SyntaxTerm> {
    if !pointer.base.is_static_storage_block() {
        return None;
    }
    let OffsetView::Constant(bytes) = pointer.offset.view() else {
        return None;
    };
    let object = pointer.with_offset(AddressOffset::constant(0));
    state.locals().hidden_static_object(&object)?;
    let entry = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())?;
    let entry_name = entry.locals().name_for_slot(&object)?;
    let address = SyntaxTerm::At {
        selector: ProgramPointSelector::from(ProgramPointRef {
            region: CodeRegionRef::Function,
            kind: ProgramPointKind::Entry,
        }),
        expression: Box::new(program_operand(ProgramExpression::AddressOf(Box::new(
            ProgramExpression::Variable(surface_local_name(entry_name)),
        )))),
    };
    match u32::try_from(bytes).ok()? {
        0 => Some(address),
        bytes => synthesize_byte_offset(address, bytes),
    }
}

fn synthesize_surface_pointer_expression_routes(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    if let (AddressBase::Function(function), OffsetView::Constant(0)) =
        (&pointer.base, pointer.offset.view())
        && let Some(ProgramType::Pointer(interned!(ProgramType::Function(signature)))) =
            SYNTHESIS_PROGRAM_FUNCTIONS.with(|slot| {
                Some(
                    slot.borrow()
                        .as_ref()?
                        .get_function(function)?
                        .function_pointer_type(),
                )
            })
    {
        return Some(SyntaxTerm::CUnary {
            operand: Box::new(SyntaxTerm::Binding(function.clone())),
            op: CUnaryOp::FunctionAddress {
                key: function.clone(),
                signature: *signature,
            },
        });
    }
    // One frame per pointer across both pointer routes: an offset that
    // asks for this pointer again, through either route, is refused.
    let _pointer_frame =
        SurfacePointerFrame::enter(pointer, parameter_binding, state, bound_variables)?;
    let _frame = SurfaceSynthesisFrame::enter("pointer-expression")?;
    // A slice's data pointer is `s.as_ptr()` of the slice that names it.
    if let Some(data) =
        slices::slice_data_pointer(pointer, parameter_binding, state, bound_variables)
    {
        return Some(data);
    }
    // A call's prepared parameter object is `R.parameter(name)`, which
    // lowers to the object's address as an aggregate local does.
    if let Some(object) = prepared_parameter_place(pointer) {
        return Some(object);
    }
    if let Some(object) = hidden_static_object_address(pointer, state) {
        return Some(object);
    }
    // A construction return binds its destination before the constructor
    // runs. Its address is already available as `&result`.
    if matches!(pointer.base, AddressBase::ExternalObject(_))
        && let Some(destination) = state
            .locals()
            .aggregate_object_pointer(crate::kernel::CONTRACT_RESULT)
        && let Some(displacement) = pointer.offset_from_base(destination)
        && let OffsetView::Constant(bytes) = displacement.view()
        && let Ok(bytes) = u32::try_from(bytes)
    {
        let base = program_operand(ProgramExpression::AddressOf(Box::new(
            ProgramExpression::Variable(crate::kernel::CONTRACT_RESULT),
        )));
        return if bytes == 0 {
            Some(base)
        } else {
            synthesize_byte_offset(base, bytes)
        };
    }
    // The returned object names its own fields in byte coordinates even
    // when the result's scalar carrier steps by more than a byte.
    if matches!(pointer.base, AddressBase::ExternalObject(_))
        && let Some(bytes) = SYNTHESIS_RESULT_POINTER.with(|slot| {
            let slot = slot.borrow();
            let result = slot.as_ref()?;
            let displacement = pointer.offset_from_base(result.address())?;
            let OffsetView::Constant(bytes) = displacement.view() else {
                return None;
            };
            u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)
        })
        && let Some(result) = function_result_pointer_name(|_| true)
    {
        return synthesize_byte_offset(result, bytes);
    }
    if let Some(witness) = synthesize_open_witness(pointer, None, state) {
        return Some(witness);
    }
    if let Some(field) = synthesize_pointer_model_field(pointer, None, state) {
        return Some(field);
    }
    if let Some(expression) = synthesize_proof_byte_pointer_displacement(
        pointer,
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(expression);
    }
    if matches!(pointer.offset.view(), OffsetView::Constant(0))
        && let Some((name, pointer_type)) =
            crate::surface::proof_diagnostics::render::c_library_pointer_name(pointer)
    {
        return Some(SyntaxTerm::QualifiedC {
            name,
            lowered: ProgramExpression::value(ProgramValue::typed_pointer(
                pointer.clone(),
                pointer_type,
            )),
        });
    }
    let raise_pointer_index = |index: &pointer_indices::SourceIndex,
                               displacement: &AddressOffset| {
        raise_displacement_index(
            index,
            Some(displacement),
            parameter_binding,
            state,
            bound_variables,
        )
    };
    if let Some(read) = pointer.as_loaded_value()
        && let Some((base, value_type)) = synthesize_copied_parameter_pointer(&read, state)
    {
        if matches!(read.displacement.view(), OffsetView::Constant(0)) {
            return Some(base);
        }
        let width = synthesis_pointee_width(value_type)?;
        return synthesize_element_additions(
            base,
            pointer,
            width,
            parameter_binding,
            state,
            bound_variables,
        );
    }
    // Loads and pure calls both name a typed base. Prefer the declared
    // pointee width so a plain index does not introduce a byte-view cast.
    let raise_displaced_base = |base: SyntaxTerm, spelled_type: ProgramType| {
        if matches!(pointer.offset.view(), OffsetView::Constant(0)) {
            return Some(base);
        }
        let origin = pointer.with_offset(AddressOffset::constant(0));
        if matches!(pointer.offset.view(), OffsetView::Add(..)) {
            let width = synthesis_pointee_width(spelled_type)?;
            return synthesize_element_additions(
                base,
                pointer,
                width,
                parameter_binding,
                state,
                bound_variables,
            );
        }
        // Element arithmetic at the declaration's pointee width.
        if let Some(width) = synthesis_pointee_width(spelled_type).filter(|width| *width != 0)
            && let Some(index) = synthesis_element_index(pointer, &origin, width)
        {
            let index = raise_pointer_index(&index, &pointer.offset)?;
            return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
        }
        // The address holds a byte displacement: a constant one is
        // `byte_offset`, and a scaled index steps a pointer of its stride.
        if let OffsetView::Constant(bytes) = pointer.offset.view() {
            return synthesize_byte_offset(base, u32::try_from(bytes).ok()?);
        }
        let stride = match pointer.offset.view() {
            OffsetView::Int32Scaled { byte_width, .. }
            | OffsetView::Int64Scaled { byte_width, .. } => byte_width,
            _ => return None,
        };
        let stride_type = match stride {
            1 => ProgramType::UInt8.ptr(),
            2 => ProgramType::UInt16.ptr(),
            4 => ProgramType::UInt32.ptr(),
            8 => ProgramType::UInt64.ptr(),
            16 => ProgramType::UInt128.ptr(),
            _ => return None,
        };
        let index = synthesis_element_index(pointer, &origin, stride as u32)?;
        let index = raise_pointer_index(&index, &pointer.offset)?;
        // A symbolic member offset is a byte displacement inside the
        // loaded object's view. Retype the pointer without widening it.
        let base = if stride_type == ProgramType::UInt8.ptr()
            && crate::kernel::SymbolicLayoutName::field_displacement(&pointer.offset).is_some()
        {
            synthesize_observation_operand(base, ProgramType::Opaque.ptr())?
        } else {
            base
        };
        let base = synthesize_observation_operand(base, stride_type)?;
        Some(SyntaxTerm::Add(Box::new(base), Box::new(index)))
    };
    if let Some((field, field_type)) = synthesize_displaced_model_field(pointer, state) {
        return raise_displaced_base(field, field_type);
    }
    // A string literal names its storage directly. Keep an index
    // containing a proof function in the surface expression: converting
    // it to a program expression would discard the call.
    if matches!(pointer.base, AddressBase::StringLiteral { .. })
        && matches!(
            pointer.offset.view(),
            OffsetView::Int64Scaled { byte_width: 1, .. }
                | OffsetView::Int32Scaled { byte_width: 1, .. }
        )
    {
        let origin = pointer.with_offset(AddressOffset::constant(0));
        let base = SyntaxTerm::ProgramExpression(ProgramExpression::value(
            ProgramValue::typed_pointer(origin, ProgramType::UInt8.ptr()),
        ));
        return raise_displaced_base(base, ProgramType::UInt8.ptr());
    }
    // A pointer load nested in an address has no type of its own: it raises
    // through the place that names it (field, static slot, parameter), at
    // that declaration's type, object or function pointer, or as
    // `load<Pointer>(cell)` where none does (`design/loads.md`, "Raising").
    if let Some(read) = pointer.as_loaded_value()
        && read.identity.is_point_named()
    {
        let (base, spelled_type) = synthesize_spelled_point_read(
            &read.point,
            &read.defining_address,
            ProgramType::Opaque.ptr(),
            parameter_binding,
            state,
            bound_variables,
        )?;
        return raise_displaced_base(base, spelled_type);
    }
    if matches!(
        pointer.offset.view(),
        OffsetView::Int32Scaled { byte_width: 1, .. }
            | OffsetView::Int64Scaled { byte_width: 1, .. }
    ) && let Some(read) = pointer.as_loaded_value()
        && !read.identity.is_point_named()
    {
        // The raw read's address carrier has no pointee type. Its stored
        // displacement is in bytes, so reproduce it with a byte pointer.
        let origin = pointer.with_offset(AddressOffset::constant(0));
        let cell = pointer_read_address_in_state(&origin, state)?;
        let cell = synthesize_surface_pointer_expression(
            &cell,
            parameter_binding,
            state,
            bound_variables,
        )?;
        let base = synthesize_memory_load(cell, ProgramType::UInt8.ptr());
        let index = synthesis_element_index(pointer, &origin, 1)?;
        let index = raise_pointer_index(&index, &read.displacement)?;
        return Some(SyntaxTerm::Add(Box::new(base), Box::new(index)));
    }
    if let AddressBase::Match(source) = &pointer.base {
        let base =
            matches::raise_match(source.matched(), parameter_binding, state, bound_variables)?;
        return raise_displaced_base(base, source.program_type());
    }
    // A pointer a pure function returns is that call: its base retains the
    // function and the arguments it was applied to. A kernel-internal
    // function (`$...`) has no Surface spelling.
    if let AddressBase::PureFunctionApplication(application) = &pointer.base
        && !application.name().starts_with('$')
        && let Some(base) = synthesize_surface_call(
            application.name(),
            application.arguments(),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        let ty = match application.declared().get() {
            Some(crate::kernel::KernelType::Program(ty)) => *ty,
            _ => ProgramType::Opaque.ptr(),
        };
        if let Some(pointer) = raise_displaced_base(base, ty) {
            return Some(pointer);
        }
    }
    if let Some(region) = SYNTHESIS_RECORDED_POINTS
        .with(|points| points.borrow().as_ref()?.read_event_naming_pointer(pointer))
    {
        return Some(SyntaxTerm::RegionResult(region));
    }
    let produced_address = |address: &Address| {
        SYNTHESIS_RECORDED_POINTS.with(|points| {
            points
                .borrow()
                .as_ref()?
                .produced_address_expression(address)
        })
    };
    if let Some(expression) = produced_address(pointer) {
        return Some(expression);
    }
    // A copied member's bytes are indexed from its offset within the
    // allocation. Name that interior base at the allocation's region.
    if matches!(pointer.base, AddressBase::Heap(_))
        && let OffsetView::Add(prefix, offset) = pointer.offset.view()
        && matches!(prefix.view(), OffsetView::Constant(_))
        && matches!(
            offset.view(),
            OffsetView::Int32Scaled { byte_width: 1, .. }
                | OffsetView::Int64Scaled { byte_width: 1, .. }
        )
    {
        let origin = pointer.with_offset(prefix.clone());
        if let Some(base) = produced_address(&origin) {
            let index = synthesis_element_index(pointer, &origin, 1)?;
            return Some(SyntaxTerm::Add(
                Box::new(synthesize_observation_operand(
                    base,
                    ProgramType::UInt8.ptr(),
                )?),
                Box::new(pointer_indices::raise(
                    index.operand_view(),
                    parameter_binding,
                    state,
                    bound_variables,
                )?),
            ));
        }
    }
    if let Some(field) = synthesize_owned_pointer_field(pointer, state) {
        return Some(field);
    }
    if let Some((selector, recorded)) = recorded_point_of_pointer_read(pointer, state) {
        let expression = synthesize_surface_pointer_expression(
            pointer,
            parameter_binding,
            &recorded,
            bound_variables,
        )?;
        return Some(SyntaxTerm::At {
            selector,
            expression: Box::new(expression),
        });
    }
    if let Some(raised) =
        synthesize_surface_pointer_in_frame(pointer, parameter_binding, state, bound_variables)
    {
        if let ProgramExpression::Variable(name) = &raised
            && let Some(result) = synthesize_call_capture(state, name)
        {
            return Some(result);
        }
        if pointer.base == AddressBase::ExternalArgument
            && let Some(qualified) = qualify_program_index(&raised, parameter_binding)
        {
            return Some(qualified);
        }
        // `synthesize_surface_pointer` names a program parameter or local,
        // never the contract result: one named like a Click value is
        // `program::name`, as the load route above spells it.
        return Some(program_operand(raised));
    }
    // A wide index can include a proof value or a recorded read, which
    // requires the Surface sum even though the array itself is a program local.
    if matches!(pointer.offset.view(), OffsetView::Int64Scaled { .. })
        && let [(name, element_type, slot)] = state
            .locals()
            .array_objects_with_slot_in(&pointer.base)
            .as_slice()
        && in_declared_scalar_array(pointer, *element_type)
        && let Some(index) = synthesis_element_index(pointer, slot, element_type.byte_width())
        && let Some(index) = pointer_indices::raise(
            index.operand_view(),
            parameter_binding,
            state,
            bound_variables,
        )
    {
        let base = ProgramExpression::Variable(surface_local_name(name));
        return Some(SyntaxTerm::Add(
            Box::new(program_operand(base)),
            Box::new(index),
        ));
    }
    // An element whose index only a recorded point names, `p + at(L, i)`,
    // has no program-expression spelling; it is the Surface sum.
    if let Some(sum) = parameter_binding
        .parameters
        .iter()
        .zip(parameter_binding.arguments)
        .find_map(|(parameter, argument)| {
            parameter_element_pointer(
                pointer,
                parameter,
                argument,
                parameter_binding,
                state,
                bound_variables,
            )
        })
    {
        return Some(sum);
    }
    // The same through a pointer local, as the locals route above spells
    // it when the index is a program expression.
    if let Some((name, base, Ok(element_width))) = derivation_holder(pointer, state) {
        if let Some(sum) = named_element_pointer(
            pointer,
            base.address(),
            element_width,
            name.clone(),
            parameter_binding,
            state,
            bound_variables,
        ) {
            return Some(sum);
        }
        // An indexed field can have a signed byte product and a constant
        // member offset, independently of the base pointer's element size.
        if let OffsetView::Add(object, field) = pointer.offset.view()
            && let OffsetView::Constant(bytes) = field.view()
            && let Ok(bytes) = u32::try_from(bytes)
        {
            let object = pointer.with_offset(object.clone());
            if let Some(OffsetView::Int64Scaled {
                index,
                byte_width: 1,
                unsigned: false,
            }) = direct_element_displacement(&object, base.address()).map(AddressOffset::view)
                && let Some(SyntaxTerm::Multiply(left, right)) = pointer_indices::raise(
                    index.operand_view(),
                    parameter_binding,
                    state,
                    bound_variables,
                )
            {
                // The byte product itself must evaluate as signed.
                let left = synthesize_observation_operand(*left, ProgramType::Int64)?;
                let start = synthesize_observation_operand(
                    program_operand(name),
                    ProgramType::UInt8.ptr(),
                )?;
                return synthesize_byte_offset(
                    SyntaxTerm::Add(
                        Box::new(start),
                        Box::new(SyntaxTerm::Multiply(Box::new(left), right)),
                    ),
                    bytes,
                );
            }
        }
    }
    if let Some(expression) =
        call_result_pointer_expression(pointer, parameter_binding, state, bound_variables)
    {
        return Some(expression);
    }
    if parameter_binding.arguments.iter().any(|argument| {
        argument
            .pointer_literal()
            .is_some_and(|base| base.base == pointer.base)
    }) && let Some(offset) = synthesize_surface_pointer_offset(
        &pointer.offset,
        parameter_binding,
        state,
        bound_variables,
    ) {
        return Some(offset);
    }
    synthesize_state_pointer_expression(pointer, parameter_binding, bound_variables)
        .or_else(|| {
            synthesize_entry_pointer_expression(pointer, parameter_binding, state, bound_variables)
        })
        .or_else(|| {
            synthesize_recorded_pointer_expression(pointer, parameter_binding, bound_variables)
        })
        .or_else(|| {
            // A pointer a constant number of bytes past one that has a
            // spelling: that spelling, offset in bytes. Last, so no pointer
            // another route spells (a field, an element) changes.
            let OffsetView::Constant(bytes) = pointer.offset.view() else {
                return None;
            };
            let bytes = u32::try_from(bytes).ok().filter(|bytes| *bytes != 0)?;
            let origin = pointer.with_offset(AddressOffset::constant(0));
            let base = synthesize_surface_pointer_expression(
                &origin,
                parameter_binding,
                state,
                bound_variables,
            )?;
            synthesize_byte_offset(base, bytes)
        })
}

/// A pointer read from the call's private parameter object is named by
/// that call and field: the object is the prepared argument the caller
/// passes as that parameter, `R.parameter(name)`. Like a local it is read in
/// the current state; a read in another recorded memory is spelled at the
/// point that holds it.
fn synthesize_copied_parameter_pointer(
    read: &crate::kernel::LoadedPointerView,
    state: &ExecutionState,
) -> Option<(SyntaxTerm, ProgramType)> {
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let points = points.as_ref()?;
        let object = read
            .defining_address
            .with_offset(AddressOffset::constant(0));
        let name =
            crate::kernel::BindingName::from(object.base.prepared_argument_binding()?.clone());
        let (region, parameter, layout) = points.prepared_parameter(&name)?;
        let field = layout.fields().iter().find(|field| {
            let field_type = field.program_type();
            field_type.is_thin_pointer()
                && object.offset_by_layout(field.offset()) == read.defining_address
        })?;
        let value_type = field.program_type();
        let term = prepared_parameter_field(region, parameter, &name, field);
        if crate::kernel::interned_storage_of(state.memory())?.read_identity()
            == read.point.seen_memory().read_identity()
        {
            return Some((term, value_type));
        }
        let (selector, _) = points.point_naming_read(&read.point)?;
        Some((
            SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(term),
            },
            value_type,
        ))
    })
}

/// The field `field` of a call's prepared parameter object, the local
/// `name`, spelled `R.parameter(name).field`.
fn prepared_parameter_field(
    region: CodeRegionRef,
    parameter: String,
    name: &crate::kernel::BindingName,
    field: &crate::kernel::AggregateField,
) -> SyntaxTerm {
    SyntaxTerm::Field {
        base: Box::new(SyntaxTerm::RegionParameter {
            region,
            name: parameter,
        }),
        field: field.name().to_owned(),
        field_type: None,
        lowered: typed_load_expression(
            owner_field_pointer(&ProgramExpression::Variable(name.clone()), field.offset()),
            field.program_type(),
        ),
        offset_bytes: field.offset(),
    }
}

/// A read of a field of a call's prepared parameter object, the object a
/// by-value struct argument is copied into: `R.parameter(name).field`, named
/// by the call that introduced the object.
fn synthesize_prepared_parameter_field_load(
    pointer: &Address,
    value_type: ProgramType,
) -> Option<SyntaxTerm> {
    let name = crate::kernel::BindingName::from(pointer.base.prepared_argument_binding()?.clone());
    let object = pointer.with_offset(AddressOffset::constant(0));
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let (region, parameter, layout) = points.as_ref()?.prepared_parameter(&name)?;
        let field = layout.fields().iter().find(|field| {
            field.program_type() == value_type
                && object.offset_by_layout(field.offset()) == *pointer
        })?;
        Some(prepared_parameter_field(region, parameter, &name, field))
    })
}

/// `at(point, e)` for a pointer no nearer state names, at a recorded point
/// where a local held a pointer into its block: the point that introduced
/// the value, found by the block in one index range.
fn synthesize_recorded_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let candidates = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        Some(
            points
                .points_holding_address_base(&pointer.base)
                .map(|(selector, state)| (selector.clone(), state.clone()))
                .collect::<Vec<_>>(),
        )
    })?;
    candidates.into_iter().find_map(|(selector, state)| {
        let expression =
            synthesize_surface_pointer(pointer, parameter_binding, &state, bound_variables)?;
        if let ProgramExpression::Variable(name) = &expression
            && let Some(result) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
                slot.borrow().as_ref()?.call_capture_expression(
                    name,
                    state.locals().get(name)?,
                    Some(&selector),
                )
            })
        {
            return Some(result);
        }
        Some(SyntaxTerm::At {
            selector,
            expression: Box::new(SyntaxTerm::ProgramExpression(expression)),
        })
    })
}

/// `old(e)` for a pointer the entry state names and this state does not.
/// The entry scope is cleared for the inner synthesis, so it never nests.
fn synthesize_entry_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _ = state;
    let entry = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())?;
    let _cleared = SynthesisEntryScope(SYNTHESIS_ENTRY_STATE.with(|slot| slot.replace(None)));
    let expression =
        synthesize_surface_pointer_expression(pointer, parameter_binding, &entry, bound_variables)?;
    Some(SyntaxTerm::Old(Box::new(expression)))
}

/// A pointer value read from a struct field, whose block is the read itself
/// as a loaded pointer to a heap object is, spelled `local->field` where this
/// state, or failing that the state state as `at(<selector>, ..)`,
/// registers that read.
fn synthesize_loaded_pointer_value(
    pointer: &crate::kernel::Pointer,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let at_state = |state: &ExecutionState| {
        let address = pointer_read_address_in_state(pointer.address(), state)?;
        synthesize_struct_field_load(&address, pointer.program_type(), parameter_binding, state)
    };
    at_state(state)
        .or_else(|| {
            let (retained_state, selector) =
                SYNTHESIS_REFERENCE_STATE.with(|slot| slot.borrow().clone())?;
            let expression = at_state(&retained_state)?;
            Some(SyntaxTerm::At {
                selector,
                expression: Box::new(expression),
            })
        })
        .or_else(|| {
            let (selector, recorded) = recorded_point_of_pointer_read(pointer.address(), state)?;
            Some(SyntaxTerm::At {
                selector,
                expression: Box::new(at_state(&recorded)?),
            })
        })
}

/// The recorded point whose memory holds the pointer read `pointer` is,
/// when `state` does not read it. The read is checked there with the
/// kernel's naming law, as [`pointer_read_address_in_state`] decides it.
fn recorded_point_of_pointer_read(
    pointer: &Address,
    state: &ExecutionState,
) -> Option<(ProgramPointSelector, ExecutionState)> {
    if !matches!(pointer.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    enum Origin {
        Memory(crate::kernel::SharedMemory),
        Point(crate::kernel::ProgramPoint),
    }
    let origin = match &pointer.base {
        AddressBase::Symbolic(variable) => {
            Origin::Memory(crate::kernel::registered_load_for_variable(variable)?.0)
        }
        AddressBase::Load(_) => Origin::Point(pointer.as_loaded_value()?.point),
        _ => return None,
    };
    use crate::surface::proof::raise_lower_audit::note_reason;
    if pointer_read_address_in_state(pointer, state).is_some() {
        note_reason(|| {
            "pointer load at a snapshot: the current state reads it, no current route spelled it"
                .to_string()
        });
        return None;
    }
    // Read at the recorded point that names it.
    SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let slot = slot.borrow();
        let points = slot.as_ref()?;
        let (selector, recorded) = match &origin {
            Origin::Memory(memory) => points.point_reading_memory(memory)?,
            Origin::Point(point) => points.point_naming_read(point)?,
        };
        if pointer_read_address_in_state(pointer, recorded).is_none() {
            note_reason(|| {
                "pointer load at a snapshot: the recorded point with its memory does not read it"
                    .to_string()
            });
            return None;
        }
        Some((selector.clone(), recorded.clone()))
    })
}

/// The Surface term the raise spells a model-field value with in `state`,
/// at the proof's recorded points `points`: the same route the raise-lower
/// audit takes, so a report names the value as a fact about it raises.
/// `integer` selects the Integer variable numbering. Each step is one lookup.
pub(in crate::surface) fn raised_model_field(
    variable: Variable,
    integer: bool,
    state: &ExecutionState,
    points: &crate::surface::RecordedStates,
) -> Option<SyntaxTerm> {
    let _points = SynthesisRecordedPointsScope::enter(points);
    if integer {
        let origin = model_field_origin_on_path(variable, state)?;
        synthesize_integer_model_field(variable, &origin, state)
    } else {
        synthesize_scalar_model_field(variable, state)
    }
}

/// Spell a model field with its declared type, as in a region field read.
fn model_field_access(
    holder: &crate::kernel::model_fields::ModelFieldHolder,
    instance: &crate::kernel::ResourceInstance,
) -> Option<SyntaxTerm> {
    let (_, ty) = instance.schema().fields().get(holder.field_index)?;
    Some(SyntaxTerm::ResourceField(ResourceFieldAccess {
        owner: holder.owner.as_ref()?.to_string(),
        resource_name: instance.name().to_string(),
        identity: holder.identity.into(),
        children: vec![],
        field: holder.field.to_string(),
        field_index: holder.field_index,
        click_type: Some(ClickType::of_model_field(ty)),
        point_scope: crate::surface::PointScope::Lexical,
    }))
}

/// The source spelling of a scalar model-field variable: where its mint put
/// it (`spell_minted_model_field`), `old(o.size)` or `at(P, o.size)`.
fn synthesize_scalar_model_field(variable: Variable, state: &ExecutionState) -> Option<SyntaxTerm> {
    let origin = model_field_origin_on_path(variable, state).or_declined(|| {
        "machine variable: no model-field mint on this path records it".to_string()
    })?;
    let field_at = |holder: &crate::kernel::model_fields::ModelFieldHolder,
                    instance: &crate::kernel::ResourceInstance| {
        if scalar_model_field_variable(instance.fields(), holder.field_index)? != variable {
            return None;
        }
        model_field_access(holder, instance)
    };
    spell_minted_model_field(&origin, state, field_at)
}

fn synthesize_pointer_model_field(
    address: &Address,
    pointer: Option<&crate::kernel::Pointer>,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let (AddressBase::Symbolic(variable), OffsetView::Constant(0)) =
        (&address.base, address.offset.view())
    else {
        return None;
    };
    let origin = model_field_origin_on_path(*variable, state)?;
    spell_minted_model_field(&origin, state, |holder, instance| {
        let ProgramValue::Pointer(held) = instance
            .fields()
            .get(holder.field_index)?
            .as_program_value()?
        else {
            return None;
        };
        if held.address() != address
            || pointer.is_some_and(|pointer| !held.shared().same_source_payload(pointer.shared()))
        {
            return None;
        }
        model_field_access(holder, instance)
    })
}

/// The resource field holding the pointer that `address` is displaced from,
/// with the field's declared type. An undisplaced address is the field itself
/// (`synthesize_pointer_model_field`).
fn synthesize_displaced_model_field(
    address: &Address,
    state: &ExecutionState,
) -> Option<(SyntaxTerm, ProgramType)> {
    if !matches!(address.base, AddressBase::Symbolic(_))
        || matches!(address.offset.view(), OffsetView::Constant(0))
    {
        return None;
    }
    let origin = address.with_offset(AddressOffset::constant(0));
    let field = synthesize_pointer_model_field(&origin, None, state)?;
    let mut access = &field;
    while let SyntaxTerm::At { expression, .. } | SyntaxTerm::Old(expression) = access {
        access = expression;
    }
    let SyntaxTerm::ResourceField(ResourceFieldAccess {
        click_type: Some(ClickType::Program(field_type)),
        ..
    }) = access
    else {
        return None;
    };
    let field_type = field_type.to_kernel_type();
    Some((field, field_type))
}

/// The source spelling of an Integer model-field variable, as for a scalar
/// field: where its mint put it (`spell_minted_model_field`), such as
/// `old(o.total)` for a value minted at the contract entry.
fn synthesize_integer_model_field(
    variable: Variable,
    origin: &crate::kernel::model_fields::ModelFieldOrigin,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let field_at = |holder: &crate::kernel::model_fields::ModelFieldHolder,
                    instance: &crate::kernel::ResourceInstance| {
        let crate::kernel::ResourceFieldValue::Integer(crate::kernel::IntegerTerm::Variable(held)) =
            instance.fields().get(holder.field_index)?
        else {
            return None;
        };
        (*held == variable).then_some(())?;
        model_field_access(holder, instance)
    };
    spell_minted_model_field(origin, state, field_at)
}

fn raise_held_algebraic_field(
    term: &crate::kernel::KernelTerm,
    state: &ExecutionState,
) -> Option<SyntaxTerm> {
    let (holder, instance) = state.held_algebraic_field(term)?;
    let owner = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        Some(
            slot.borrow()
                .as_ref()?
                .scope_names()
                .name_of(holder.identity)?
                .to_owned(),
        )
    })?;
    let crate::kernel::ResourceFieldType::Algebraic(ty) =
        &instance.schema().fields().get(holder.field_index)?.1
    else {
        return None;
    };
    Some(SyntaxTerm::ResourceField(ResourceFieldAccess {
        owner,
        resource_name: instance.name().to_string(),
        identity: holder.identity.into(),
        children: vec![],
        field: holder.field.to_string(),
        field_index: holder.field_index,
        click_type: Some(ClickType::Algebraic(surface_algebraic_type(ty))),
        point_scope: crate::surface::PointScope::Lexical,
    }))
}

fn scalar_model_field_variable(
    fields: &crate::kernel::ResourceFieldValues,
    index: usize,
) -> Option<Variable> {
    if let Some(slot) = fields.retained_program_slot(index)
        && MachineIntegerType::from_program_type(slot.program_type()).is_some()
        && let Some(root) = slot.root()
        && let crate::kernel::KernelTermNode::Variable(variable) = root.node()
    {
        return Some(*variable);
    }

    let value = fields.get(index)?.as_program_value()?;
    if matches!(value, ProgramValue::PointerInteger(_)) {
        return None;
    }
    MachineIntegerType::from_program_type(value.program_type())?;
    crate::kernel::proof::term_rewrite::program_declaration_variable(value)
}

/// The call and contract name of `instance` where the mint that introduced
/// it is one a call handed back: keyed lookups.
fn handed_back_by_call(
    instance: &crate::kernel::ResourceInstance,
) -> Option<(CodeRegionRef, String)> {
    let mint = instance.introduction()?.mint_id?;
    SYNTHESIS_RECORDED_POINTS.with(|slot| slot.borrow().as_ref()?.handed_back_resource(mint))
}

/// The spelling of a model-field value by the mint that introduced it. While
/// the state being read holds the instance that very mint introduced, the
/// value is that instance's field, `o.f`. Otherwise it is `old(o.f)` for a
/// contract-entry mint, and `at(P, o.f)` at the
/// point `P` that names the mint
/// ([`crate::surface::RecordedStates::mint_point`]), with the instance spelled
/// by the binder that named it in the proof scope recorded there. The
/// instance is the one `at(P, o)` reads ([`crate::surface::point_instance`],
/// with `current` the state being read), so the spelling lowers to the
/// instance it was built from; `field_at` spells the field when that
/// instance holds this value. Each step is one lookup; a gap refuses the
/// raise with its reason.
fn spell_minted_model_field(
    origin: &crate::kernel::model_fields::ModelFieldOrigin,
    current: &ExecutionState,
    field_at: impl Fn(
        &crate::kernel::model_fields::ModelFieldHolder,
        &crate::kernel::ResourceInstance,
    ) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    let refuse = |reason: String| {
        crate::surface::proof::raise_lower_audit::note_reason(|| reason);
        None
    };
    // Where the value is now held is recorded on its origin: the instance a
    // recorded move (a `fold`) placed it in, else the instance its mint
    // placed it in ([`crate::kernel::model_fields::ModelFieldOrigin::current_holder`]).
    // Only a held parent exposes its hidden `child.field` slots. Once it
    // opens, a bare `o.child.field` follows the live child, whose value may
    // have changed since the opening captured the parent's fields. Direct
    // fields can still name the opened or retired instance's own values.
    let recorded = origin.current_holder();
    let held = current
        .resource_instance_fields(recorded.identity)
        .or_else(|| {
            if recorded.field.contains('.') {
                return None;
            }
            current
                .opened_resource_at_path(recorded.identity, &[])
                .or_else(|| current.retired_resource_instance(recorded.identity))
        })
        .map(|instance| (recorded, instance));
    if let Some((mut holder, instance)) = held {
        // The instance is spelled by the binder naming it in the proof scope.
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            if let Some(points) = slot.borrow().as_ref() {
                holder.owner = points
                    .scope_names()
                    .name_of(holder.identity)
                    .map(std::sync::Arc::from);
            }
        });
        // One no binder names, which a call handed back, is spelled by the
        // call's name for it.
        let by_call = holder
            .owner
            .is_none()
            .then(|| handed_back_by_call(instance))
            .flatten()
            .map(|(region, name)| SyntaxTerm::RegionResource { region, name });
        if let Some(named) = &by_call {
            holder.owner = Some(std::sync::Arc::from(
                crate::surface::diagnostics::describe_contract_expression(named),
            ));
        }
        // A field the instance no longer holds this value in was assigned
        // since; the value is then spelled where it was minted.
        if let Some(field) = field_at(&holder, instance) {
            return Some(match (by_call, field) {
                (Some(named), SyntaxTerm::ResourceField(access)) => {
                    SyntaxTerm::call_field(named, access.field)
                }
                (_, field) => field,
            });
        }
    }
    // A child exposed by a proof step may outlive the parent's opening
    // record at function exit. Require its current name and exact value.
    if let Some(field) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
        let points = slot.borrow();
        let names = points.as_ref()?.scope_names();
        let mut child = names
            .exposed_fields
            .get(&(origin.mint_id?, origin.field_index))?
            .clone();
        child.owner = Some(std::sync::Arc::from(names.name_of(child.identity)?));
        field_at(&child, current.resource_instance_fields(child.identity)?)
    }) {
        return Some(field);
    }
    // A value its binder named before a later binding replaced it is spelled
    // `shadowed(k, binder)`: one keyed lookup of its mint in the proof scope's
    // history, then `field_at` confirms the kept instance holds it. Used
    // for a proof step's mint or a mint whose point no longer reads it.
    let shadowed = || {
        let mint = origin.mint_id?;
        SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let points = slot.borrow();
            let (depth, name, instance) = points.as_ref()?.scope_names().shadowed_by_mint(mint)?;
            let holder = crate::kernel::model_fields::ModelFieldHolder {
                identity: instance.identity(),
                field: origin.field.clone(),
                field_index: origin.field_index,
                owner: Some(std::sync::Arc::from(name)),
            };
            match field_at(&holder, instance)? {
                SyntaxTerm::ResourceField(mut access) => {
                    access.point_scope = crate::surface::PointScope::Shadowed(depth);
                    Some(SyntaxTerm::ResourceField(access))
                }
                _ => None,
            }
        })
    };
    if let Some(callee) = origin.minted_by.proof_step_callee() {
        return shadowed()
            .or_else(|| spell_model_field_at_mint(origin, current, &field_at))
            .or_else(|| {
                refuse(format!(
                    "model field: minted by a proof step (`{callee}`), with no recorded state or binder history naming it"
                ))
            });
    }
    spell_model_field_at_mint(origin, current, &field_at).or_else(shadowed)
}

/// The spelling of a model-field value where its mint names it: `old(..)` for
/// a contract-entry mint, `at(P, ..)` at the C statement that made it.
fn spell_model_field_at_mint(
    origin: &crate::kernel::model_fields::ModelFieldOrigin,
    current: &ExecutionState,
    field_at: &impl Fn(
        &crate::kernel::model_fields::ModelFieldHolder,
        &crate::kernel::ResourceInstance,
    ) -> Option<SyntaxTerm>,
) -> Option<SyntaxTerm> {
    use crate::kernel::model_fields::ModelMint;
    let refuse = |reason: String| {
        crate::surface::proof::raise_lower_audit::note_reason(|| reason);
        None
    };
    match &origin.minted_by {
        // A contract-entry value is read at the entry, as `old`.
        ModelMint::ContractEntry { .. } => {
            let minted = origin.minted_holder();
            let field = SYNTHESIS_ENTRY_STATE.with(|slot| {
                let slot = slot.borrow();
                let instance = slot
                    .as_ref()?
                    .resource_instance_at_path(minted.identity, &[])?;
                field_at(&minted, instance)
            });
            match field {
                Some(field) => Some(SyntaxTerm::Old(Box::new(field))),
                None => refuse(
                    "model field: the contract entry it was minted at does not hold it".to_string(),
                ),
            }
        }
        ModelMint::Refinement => {
            refuse("model field: a refinement mint records no point".to_string())
        }
        minted_by => {
            let (Some(mint_id), Some(point)) = (origin.mint_id, origin.minted_at) else {
                return refuse("model field: its mint drew no fresh value".to_string());
            };
            let introduced = crate::kernel::IntroducedAt {
                point,
                minted_by: minted_by.clone(),
                mint_id: Some(mint_id),
                binding: None,
            };
            SYNTHESIS_RECORDED_POINTS.with(|slot| {
                let points = slot.borrow();
                let Some((selector, at_point)) = points
                    .as_ref()
                    .and_then(|points| points.mint_point(origin.identity, &introduced))
                else {
                    return refuse(format!(
                        "model field: no recorded transition or point names its {minted_by:?} mint"
                    ));
                };
                let described =
                    crate::surface::diagnostics::describe_program_point_selector(&selector);
                let binder = points
                    .as_ref()
                    .and_then(|points| points.scope_binder_at(&selector, origin.identity));
                // An instance no binder names is named by its call: a view a
                // reference binding produced by its parameter,
                // `call(f, k).parameter(s)`, and a resource the call handed
                // back by the contract's name for it, `call(f, k).resource(c)`.
                let by_call = binder
                    .is_none()
                    .then(|| {
                        let points = points.as_ref()?;
                        points
                            .view_parameter(origin.identity)
                            .map(|(region, name)| SyntaxTerm::RegionParameter { region, name })
                            .or_else(|| {
                                points.handed_back_resource(mint_id).map(|(region, name)| {
                                    SyntaxTerm::RegionResource { region, name }
                                })
                            })
                    })
                    .flatten();
                let owner = match (&binder, &by_call) {
                    (Some(owner), _) => owner.to_string(),
                    (None, Some(named)) => {
                        crate::surface::diagnostics::describe_contract_expression(named)
                    }
                    (None, None) => {
                        return refuse(format!(
                            "model field: no proof binder names its instance at `{described}`, where its {minted_by:?} mint is named"
                        ));
                    }
                };
                let Ok(instance) = crate::surface::point_instance(
                    at_point,
                    Some(current),
                    origin.identity.into(),
                ) else {
                    return refuse(format!(
                        "model field: `at({described}, ...)`, where its {minted_by:?} mint is named, reads no instance of its binder"
                    ));
                };
                let holder = crate::kernel::model_fields::ModelFieldHolder {
                    identity: origin.identity,
                    field: origin.field.clone(),
                    field_index: origin.field_index,
                    owner: Some(std::sync::Arc::from(owner)),
                };
                let Some(field) = field_at(&holder, instance) else {
                    return refuse(format!(
                        "model field: the instance `at({described}, ...)` reads, where its {minted_by:?} mint is named, holds another value"
                    ));
                };
                let field = match (by_call, field) {
                    // As the parser reads `R.parameter(s).field`.
                    (Some(named), SyntaxTerm::ResourceField(access)) => {
                        SyntaxTerm::call_field(named, access.field)
                    }
                    (_, field) => field,
                };
                Some(SyntaxTerm::At {
                    selector,
                    expression: Box::new(field),
                })
            })
        }
    }
}

/// The `at(<selector>, e)` spelling of a pointer the current state cannot
/// name but the state state can, such as a call's `old(p->kid)` read at
/// that call's entry. The state scope is cleared for the inner synthesis,
/// so the state spelling never nests.
fn synthesize_state_pointer_expression(
    pointer: &Address,
    parameter_binding: ParameterBinding<'_>,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (retained_state, selector) =
        SYNTHESIS_REFERENCE_STATE.with(|slot| slot.borrow().clone())?;
    let _cleared =
        SynthesisReferenceStateScope(SYNTHESIS_REFERENCE_STATE.with(|slot| slot.replace(None)));
    let expression = synthesize_surface_pointer_expression(
        pointer,
        parameter_binding,
        &retained_state,
        bound_variables,
    )?;
    Some(SyntaxTerm::At {
        selector,
        expression: Box::new(expression),
    })
}

/// A float load states its width with an existing pointer cast. This keeps the
/// spelling exact even when the available address name is a byte pointer.
fn raise_float_read(
    read: &crate::kernel::KernelMemoryRead,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let (point, address) = read.parts();
    if point.read_version_id().is_some() {
        return synthesize_at_program_point(point, state, |state| {
            let place = raise_float_read_place(
                address,
                value_type,
                parameter_binding,
                state,
                bound_variables,
            )?;
            Some(SyntaxTerm::Exact(Box::new(place)))
        });
    }
    let memory = point.seen_memory();
    // Float producers retain the raw state, rather than the integer load's
    // canonical selection. Spelling must reproduce that same producer input.
    let reads_state = |state: &ExecutionState| {
        crate::kernel::intern_memory_ref(state.memory()).arena_id() == memory.arena_id()
    };
    if !reads_state(state) {
        if let Some(entry) = SYNTHESIS_ENTRY_STATE.with(|slot| slot.borrow().clone())
            && reads_state(&entry)
        {
            return Some(SyntaxTerm::Old(Box::new(raise_float_read(
                read,
                value_type,
                parameter_binding,
                &entry,
                bound_variables,
            )?)));
        }
        let (selector, recorded) = SYNTHESIS_RECORDED_POINTS.with(|slot| {
            let slot = slot.borrow();
            let points = slot.as_ref()?;
            let (selector, recorded) = points.point_reading_memory(&memory)?;
            reads_state(recorded).then(|| (selector.clone(), recorded.clone()))
        })?;
        return Some(SyntaxTerm::At {
            selector,
            expression: Box::new(raise_float_read(
                read,
                value_type,
                parameter_binding,
                &recorded,
                bound_variables,
            )?),
        });
    }
    raise_float_read_place(
        address,
        value_type,
        parameter_binding,
        state,
        bound_variables,
    )
}

fn raise_float_read_place(
    address: &crate::kernel::SharedAddress,
    value_type: ProgramType,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let pointer = synthesize_surface_pointer(
        address.written().expect("retained read address"),
        parameter_binding,
        state,
        bound_variables,
    )?;
    Some(SyntaxTerm::Index(
        Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Cast {
            expression: Box::new(ProgramExpression::Cast {
                expression: Box::new(pointer),
                target_type: ProgramType::Void.ptr(),
                integer_mode: crate::kernel::IntegerCastMode::Standard,
                pointee_struct_size: None,
                pointee_volatile: false,
                pointee_constant: false,
                explicit_qualification: false,
            }),
            target_type: match value_type {
                ProgramType::Float32 => ProgramType::Float32.ptr(),
                ProgramType::Float64 => ProgramType::Float64.ptr(),
                _ => unreachable!("float read type"),
            },
            integer_mode: crate::kernel::IntegerCastMode::Standard,
            pointee_struct_size: None,
            pointee_volatile: false,
            pointee_constant: false,
            explicit_qualification: false,
        })),
        Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            int32(0),
        ))),
    ))
}

fn quoted_type(key: &crate::kernel::AlgebraicValueType) -> SyntaxTerm {
    SyntaxTerm::TypeValue(Box::new(
        crate::surface::generics::click_type_from_algebraic_value_type(key),
    ))
}

/// The source spelling of an algebraic value: a held instance's model field
/// as `instance.field`, from the origin the state's path recorded for it and
/// the instance the state holds under that identity, and a constructor as
/// `Type::Variant(fields)`. Historical fields use their recorded introduction
/// point; a candidate is admitted only after it re-lowers exactly.
fn synthesize_surface_algebraic(
    term: &crate::kernel::AlgebraicTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    crate::surface::proof::raise_lower_audit::spelling(
        || crate::surface::proof::raise_lower_audit::term_head("algebraic", &term),
        || synthesize_surface_algebraic_unaudited(term, parameter_binding, state, bound_variables),
    )
}

fn synthesize_surface_algebraic_unaudited(
    term: &crate::kernel::AlgebraicTerm,
    parameter_binding: ParameterBinding<'_>,
    state: &ExecutionState,
    bound_variables: &BTreeMap<Variable, SurfaceBinder>,
) -> Option<SyntaxTerm> {
    let _frame = SurfaceSynthesisFrame::enter("algebraic")?;
    if let crate::kernel::AlgebraicTermNode::Variable(variable) = &term.node
        && let Some(name) = folds::scoped_binder_name(folds::BinderCarrier::Algebraic, *variable)
    {
        return Some(name.reference());
    }
    match &term.node {
        crate::kernel::AlgebraicTermNode::TypeValue(key) => Some(quoted_type(key)),
        crate::kernel::AlgebraicTermNode::Package { .. }
        | crate::kernel::AlgebraicTermNode::If { .. } => {
            let root = crate::kernel::KernelTermImport::default().algebraic(term);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)
        }
        crate::kernel::AlgebraicTermNode::Match { .. } => {
            let matched = crate::kernel::KernelMatch::import_algebraic(
                &mut crate::kernel::KernelTermImport::default(),
                term,
            )?;
            matches::raise_match(&matched, parameter_binding, state, bound_variables)
        }

        crate::kernel::AlgebraicTermNode::Variable(variable)
            if let Some(name) = bound_variables.get(variable) =>
        {
            Some(name.reference())
        }
        crate::kernel::AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
            synthesize_surface_call(name, arguments, parameter_binding, state, bound_variables)
        }
        crate::kernel::AlgebraicTermNode::Variable(variable) => {
            if let Some(name) = proof_binder_name(*variable) {
                return Some(name.reference());
            }
            let matches_variable = |value: &crate::kernel::ExecutionValue| {
                use crate::kernel::{ExecutionValue, KernelTermNode, KernelType};
                if !matches!(value.program_type(), ProgramType::Parameter(_)) {
                    return false;
                }
                let matches_written = |held: &ProgramValue| matches!(held, ProgramValue::Parameter(held) if held.as_ref() == term);
                match value {
                    ExecutionValue::Native(held) => matches_written(held),
                    ExecutionValue::Shared(root) => {
                        let root = match root.node() {
                            KernelTermNode::ProgramParameter { operand } => operand,
                            _ => root,
                        };
                        if let (KernelType::Algebraic(ty), KernelTermNode::Variable(held)) =
                            (root.ty(), root.node())
                        {
                            return ty == &term.algebraic_type && held == variable;
                        }
                        root.written_argument()
                            .and_then(|arg| arg.program_input())
                            .is_some_and(matches_written)
                    }
                }
            };
            // The bare name of an addressable parameter reads its storage,
            // which a call can have changed. The argument is its entry value.
            if let Some((parameter, argument)) = parameter_binding
                .parameters
                .iter()
                .zip(parameter_binding.arguments)
                .find(|(_, argument)| {
                    matches!(argument, ProgramExpression::Value(value) if matches_variable(value.value()))
                })
            {
                let name = crate::surface::surface_parameter_binding(parameter.binding_name());
                let entry = !parameter_names_its_argument(&name, argument, state)
                    || state.locals().hides_parameter(name.source_name());
                let value = program_operand(ProgramExpression::Variable(name));
                return Some(if entry { SyntaxTerm::Old(Box::new(value)) } else { value });
            }
            // A value a call returned is spelled by its call.
            if let Some(results) = &state.step_results
                && let Some(result) = state_call_result(
                    results.keyed_by_algebraic_variable(variable),
                    matches_variable,
                )
            {
                return result;
            }
            if let Some(region) = SYNTHESIS_RECORDED_POINTS
                .with(|slot| slot.borrow().as_ref()?.call_result_naming_algebraic(term))
            {
                return Some(SyntaxTerm::RegionResult(region));
            }
            if let Some(projection) = SYNTHESIS_RECORDED_POINTS
                .with(|slot| slot.borrow().as_ref()?.call_algebraic_field(*variable))
            {
                return Some(projection);
            }
            // A value a local holds, a Rust local of an enum, a `Vec` or a
            // library iterator, is spelled by that local: now, or at the
            // state the goal reads.
            let held_by = |state: &ExecutionState| {
                state
                    .locals()
                    .names_holding_algebraic(term)
                    .first()
                    .map(|name| {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                            surface_local_name(name),
                        ))
                    })
            };
            if let Some(local) = held_by(state) {
                return Some(local);
            }
            if let Some(local) = SYNTHESIS_REFERENCE_STATE.with(|slot| {
                let slot = slot.borrow();
                let (state, selector) = slot.as_ref()?;
                Some(SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(held_by(state)?),
                })
            }) {
                return Some(local);
            }
            // As for a scalar field: spelled where it was minted.
            let field_at = |holder: &crate::kernel::model_fields::ModelFieldHolder,
                            instance: &crate::kernel::ResourceInstance| {
                let held = instance
                    .fields()
                    .get(holder.field_index)?
                    .as_algebraic_term()?;
                (held == term).then_some(())?;
                model_field_access(holder, instance)
            };
            if let Some(origin) = model_field_origin_on_path(*variable, state)
                && let Some(field) = spell_minted_model_field(&origin, state, field_at)
            {
                return Some(field);
            }
            let root = crate::kernel::KernelTermImport::default().algebraic(term);
            raise_held_algebraic_field(&root, state)
        }

        crate::kernel::AlgebraicTermNode::MemoryLoad { point, pointer }
            if point.read_version_id().is_some() =>
        {
            synthesize_point_algebraic_read(
                &term.algebraic_type,
                point,
                pointer,
                parameter_binding,
                state,
                bound_variables,
            )
        }
        // The value a reference parameter refers to is spelled `*r`.
        crate::kernel::AlgebraicTermNode::MemoryLoad { pointer, .. } => parameter_binding
            .parameters
            .iter()
            .zip(parameter_binding.arguments)
            .find(|(_, argument)| {
                argument
                    .pointer_literal()
                    .is_some_and(|value| value.address() == pointer.as_ref())
            })
            .map(|(parameter, _)| {
                SyntaxTerm::ProgramExpression(ProgramExpression::Load(Box::new(
                    ProgramExpression::Variable(crate::surface::surface_parameter_binding(
                        parameter.binding_name(),
                    )),
                )))
            })
            .or_else(|| synthesize_held_value_local(term, pointer, state))
            .or_else(|| synthesize_recorded_held_value_local(term, pointer)),
        crate::kernel::AlgebraicTermNode::Constructor { .. } => {
            let root = crate::kernel::KernelTermImport::for_exact_field_inputs().algebraic(term);
            raise_kernel_term(&root, parameter_binding, state, bound_variables)
        }
    }
}

/// The Surface application of a kernel datatype at its type arguments.
pub(in crate::surface) fn surface_algebraic_type(
    algebraic_type: &crate::kernel::AlgebraicType,
) -> AlgebraicTypeApplication {
    AlgebraicTypeApplication {
        rigid: algebraic_type.is_parameter(),
        name: algebraic_type.name().to_owned(),
        arguments: algebraic_type
            .arguments()
            .iter()
            .map(crate::surface::generics::click_type_from_algebraic_value_type)
            .collect(),
    }
}

/// A place in a call's prepared parameter object: the object's
/// `R.parameter(name)`, a constant number of bytes in. The spelling names the
/// object by its introduction, so it reads no state and is never wrapped in
/// `old(...)`.
fn prepared_parameter_place(pointer: &Address) -> Option<SyntaxTerm> {
    let OffsetView::Constant(bytes) = pointer.offset.view() else {
        return None;
    };
    let object = prepared_parameter_object(&pointer.with_offset(AddressOffset::constant(0)))?;
    if bytes == 0 {
        return Some(object);
    }
    synthesize_byte_offset(object, u32::try_from(bytes).ok()?)
}

/// A call's whole prepared parameter object, `memory(R.parameter(name))`:
/// the one element of the object's size at its address that the call's
/// allocation of it holds, which that spelling lowers to.
fn prepared_parameter_memory(range: &crate::kernel::MemoryRange) -> Option<ResourceSubject> {
    let [start, end] = range.stored_bounds().map(|bound| bound.operand_view());
    if range.has_wide_bounds()
        || start.word32_constant() != Some(0)
        || end.word32_constant() != Some(1)
    {
        return None;
    }
    let SyntaxTerm::RegionParameter { region, name } = prepared_parameter_object(range.base())?
    else {
        return None;
    };
    let binding = range.base().base.prepared_argument_binding()?;
    let binding = crate::kernel::BindingName::from(binding.clone());
    let size = SYNTHESIS_RECORDED_POINTS.with(|points| {
        let (_, _, layout) = points.borrow().as_ref()?.prepared_parameter(&binding)?;
        Some(layout.size())
    })?;
    (size == crate::kernel::LayoutSize::Bytes(range.element_width()))
        .then_some(ResourceSubject::ParameterObject { region, name })
}

/// A call's prepared parameter object, by its address: the call's
/// `R.parameter(name)`, which lowers to the object as a local does.
fn prepared_parameter_object(slot: &Address) -> Option<SyntaxTerm> {
    if !matches!(slot.offset.view(), OffsetView::Constant(0)) {
        return None;
    }
    let binding = slot.base.prepared_argument_binding()?;
    binding.call_parameter()?;
    let name = crate::kernel::BindingName::from(binding.clone());
    SYNTHESIS_RECORDED_POINTS.with(|points| {
        let (region, parameter, _) = points.borrow().as_ref()?.prepared_parameter(&name)?;
        Some(SyntaxTerm::RegionParameter {
            region,
            name: parameter,
        })
    })
}

/// A proposition as a `bool` value ([`crate::surface::proposition_bool_value`]). When it is
/// too large to open into conditionals, the raise declines with that reason.
fn noted_bool_value(proposition: SyntaxProposition) -> Result<SyntaxTerm, String> {
    crate::surface::proposition_bool_value(proposition).inspect_err(|reason| {
        crate::surface::proof::raise_lower_audit::note_reason(|| format!("bool value: {reason}"));
    })
}

#[cfg(test)]
mod float_value_tests {
    use super::*;

    #[test]
    fn float_values_synthesize_only_exact_literals_and_matches() {
        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::{
            AlgebraicTermNode, KernelFloatType, KernelMatch, KernelTermExport, KernelTermImport,
            PureFunctionArgument, test_terms,
        };
        let state = ExecutionState::new();
        let exports = KernelTermExport::float_export_count();
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let AlgebraicTermNode::Variable(selector) = scrutinee.node else {
            unreachable!()
        };
        let root = KernelMatch::test_arm(
            KernelTermImport::default().algebraic(&scrutinee),
            vec![],
            Default::default(),
            test_terms::float_literal(
                KernelFloatType::Float32,
                MachineIntegerType::Int32,
                0x3fc0_0000,
            ),
        )
        .into_term();
        let observed = KernelTerm::observed_written_argument_for_test(PureFunctionArgument::from(
            KernelTermExport::float(&root).unwrap(),
        ));
        for term in [&root, &observed] {
            let value = KernelTermExport::float(term).unwrap();
            let raised = synthesize_surface_value_in_scope(
                &value,
                ParameterBinding::default(),
                &state,
                &BTreeMap::from([(selector, SurfaceBinder::from("source"))]),
            );
            assert!(matches!(raised, Some(SyntaxTerm::AlgebraicMatch { .. })));
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
        for (name, value) in
            crate::surface::proof_diagnostics::render::float_value_tests::float_shapes()
        {
            let term = synthesize_surface_value(&value, ParameterBinding::default(), &state);
            assert_eq!(term.is_some(), name.ends_with("/literal"), "{name}");
        }
    }
}
