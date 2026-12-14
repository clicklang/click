use super::primitives::*;
use super::reasoning::*;
use super::resource_tracker::cell_source::*;
use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
use crate::kernel::{BitvectorUnaryOp, MachineCastSpelling, cast_term};
use crate::kernel::{CompareRelation, MachineIntegerType, MachineOperandView};
use crate::kernel::{
    ExecutionFactSource, ExecutionValue, KernelTermNode, KernelType, RetainedProgramValue,
    StoredMemoryValue,
};

use std::collections::BTreeSet;
use std::hash::Hash;

/// Results retained from the actual selected read query, never reconstructed
/// by the terminal renderer under a different arena or assumption context.
#[derive(Clone)]
pub(crate) struct ReadResolutionDiagnostic {
    pub query: StoredConditionTerm,
    pub producer: SharedMemory,
    /// The state the touch index names as the read's version, if any.
    pub version: Option<SharedMemory>,
    pub reason: &'static str,
    pub recovered: Option<ProgramValue>,
    pub expected: StoredMachineTerm,
    pub equal: bool,
}

thread_local! {
    static READ_RESOLUTION_DIAGNOSTICS: std::cell::RefCell<Option<Vec<ReadResolutionDiagnostic>>> = const { std::cell::RefCell::new(None) };
}

/// Capture only a written check's queries. Nesting and unwinding restore the
/// caller's collector; ordinary graph queries retain no diagnostic history.
pub(crate) fn capture_read_resolutions<T>(
    run: impl FnOnce() -> T,
) -> (T, Vec<ReadResolutionDiagnostic>) {
    struct Restore(Option<Vec<ReadResolutionDiagnostic>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            READ_RESOLUTION_DIAGNOSTICS.with(|slot| *slot.borrow_mut() = self.0.take());
        }
    }
    let _restore = Restore(READ_RESOLUTION_DIAGNOSTICS.with(|slot| slot.replace(Some(Vec::new()))));
    let result = run();
    let diagnostics =
        READ_RESOLUTION_DIAGNOSTICS.with(|slot| slot.borrow_mut().take().unwrap_or_default());
    (result, diagnostics)
}

/// Resource indices are logical values. ADT indices can only be exchanged
/// using equality evidence of the same algebraic type; they are never cast
/// to C scalars or interpreted as memory authority.
pub(crate) fn resource_arguments_proven_equal(
    left: &AlgebraicValue,
    right: &AlgebraicValue,
    assumptions: &PureFactContext,
) -> bool {
    resource_field_values_proven_equal(left.into(), right.into(), assumptions)
}

pub(crate) fn resource_field_values_proven_equal(
    left: crate::kernel::ResourceFieldValue<'_>,
    right: crate::kernel::ResourceFieldValue<'_>,
    assumptions: &PureFactContext,
) -> bool {
    match (left, right) {
        (
            crate::kernel::ResourceFieldValue::Program(left),
            crate::kernel::ResourceFieldValue::Program(right),
        ) => {
            // A resource index observes an integer's numeric value. Matching
            // indices neither copies a C word nor transports its hidden record.
            program_values_proven_equal_for_memory_resolution(
                left.numeric_value(),
                right.numeric_value(),
                assumptions,
            )
        }
        (
            crate::kernel::ResourceFieldValue::Algebraic(left),
            crate::kernel::ResourceFieldValue::Algebraic(right),
        ) => {
            left.algebraic_type == right.algebraic_type
                && (left == right
                    || assumptions.proves_exact(&Proposition::Equal(
                        Term::Algebraic(left.clone().into()),
                        Term::Algebraic(right.clone().into()),
                    ))
                    || assumptions.proves_exact(&Proposition::Equal(
                        Term::Algebraic(right.clone().into()),
                        Term::Algebraic(left.clone().into()),
                    ))
                    || assumptions.decide_boolean_operand(
                        StoredConditionTerm::algebraic_equal(left, right).operand_view(),
                    ) == Some(true))
        }
        _ => false,
    }
}

/// [`resource_arguments_proven_equal`] for an argument of a declared
/// resource. Such a resource names the object a pointer argument designates
/// at its address. The view a cast selects bounds C accesses through that
/// pointer, which the resource's own clauses check when they are evaluated, so
/// it is not part of which instance this is. A kernel token whose identity is
/// itself bounds evidence, such as `allocation(p, n)`, keeps the complete
/// pointer comparison.
pub(crate) fn instance_field_values_proven_equal(
    left: crate::kernel::ResourceFieldValue<'_>,
    right: crate::kernel::ResourceFieldValue<'_>,
    assumptions: &PureFactContext,
) -> bool {
    if let (
        crate::kernel::ResourceFieldValue::Program(left),
        crate::kernel::ResourceFieldValue::Program(right),
    ) = (left, right)
        && let (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) =
            (left.numeric_value(), right.numeric_value())
    {
        return (assumptions.pointer_provenance_match(left, right)
            || (assumptions.pointer_metadata_known_equal(left, right)
                && assumptions.provenance_equal(left.provenance(), right.provenance())))
            && crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                left.address(),
                right.address(),
                assumptions,
            );
    }
    resource_field_values_proven_equal(left, right, assumptions)
}

/// [`resource_field_values_proven_equal`] over two stored fields, read as
/// stored. Two retained fields compare their roots; a native input on either
/// side compares in native form until inputs are admitted as roots.
pub(crate) fn resource_field_roots_proven_equal(
    left: crate::kernel::ResourceFieldRoot<'_>,
    right: crate::kernel::ResourceFieldRoot<'_>,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::ResourceFieldRoot as Field;
    match (left, right) {
        (Field::Program(left), Field::Program(right)) => {
            retained_program_values_proven_equal_for_memory_resolution(left, right, assumptions)
        }
        (Field::Algebraic(left), Field::Algebraic(right)) => {
            algebraic_roots_proven_equal(left, right, assumptions)
        }
        // The native comparison has no Integer case; the same retained
        // root is the same value.
        (Field::Integer(left), Field::Integer(right)) => left == right,
        (Field::Input(_), _) | (_, Field::Input(_)) => {
            resource_field_values_proven_equal(left.native(), right.native(), assumptions)
        }
        _ => false,
    }
}

/// [`instance_field_values_proven_equal`] over two stored fields: two
/// retained pointers compare without their selected views, as there.
pub(crate) fn instance_field_roots_proven_equal(
    left: crate::kernel::ResourceFieldRoot<'_>,
    right: crate::kernel::ResourceFieldRoot<'_>,
    assumptions: &PureFactContext,
) -> bool {
    use crate::kernel::ResourceFieldRoot as Field;
    if let (Field::Program(left), Field::Program(right)) = (left, right)
        && let (left, right) = (left.numeric_value(), right.numeric_value())
        && let (Some(left), Some(right)) = (left.value().pointer(), right.value().pointer())
    {
        return (assumptions.pointer_provenance_match(left, right)
            || (assumptions.pointer_metadata_known_equal(left, right)
                && assumptions.provenance_equal(left.provenance(), right.provenance())))
            && crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                left.address(),
                right.address(),
                assumptions,
            );
    }
    if matches!(left, Field::Input(_)) || matches!(right, Field::Input(_)) {
        return instance_field_values_proven_equal(left.native(), right.native(), assumptions);
    }
    resource_field_roots_proven_equal(left, right, assumptions)
}

/// The algebraic comparison of [`resource_field_values_proven_equal`] over
/// two retained roots of one algebraic type.
fn algebraic_roots_proven_equal(
    left: &KernelTerm,
    right: &KernelTerm,
    assumptions: &PureFactContext,
) -> bool {
    if left.ty() != right.ty() {
        return false;
    }
    // Identity, then the context's equality. Interned roots of one syntax are
    // one root, so no structural comparison of the two terms is made.
    if left == right {
        return true;
    }
    let (Some(left), Some(right)) = (
        StoredAlgebraicTerm::from_root(left.clone()),
        StoredAlgebraicTerm::from_root(right.clone()),
    ) else {
        return false;
    };
    assumptions.proves_exact(&Proposition::Equal(
        Term::Algebraic(left.clone()),
        Term::Algebraic(right.clone()),
    )) || assumptions.proves_exact(&Proposition::Equal(
        Term::Algebraic(right.clone()),
        Term::Algebraic(left.clone()),
    )) || assumptions.decide_boolean_operand(
        StoredConditionTerm::algebraic_equation(&left, &right).operand_view(),
    ) == Some(true)
}

#[cfg(test)]
pub(crate) fn canonical_program_memory_for_pointer_load(
    memory: &SymbolicMemory,
    pointer: &Address,
) -> SymbolicMemory {
    canonical_memory_for_pointer_load(memory, pointer)
}

/// Constructs the pointer-observable state used by atomic-load
/// canonicalization and retains the exact producer-known projection edge.
/// The edge is separate from the ordinary memory DAG because the interned
/// result may be shared by projections of several source states.
/// Only tests still project a state to one read's cell this way.
#[cfg(test)]
pub(crate) fn canonical_projected_load_memory(
    source: &SharedMemory,
    pointer: &Address,
) -> SharedMemory {
    let projected =
        crate::kernel::intern_memory(canonical_program_memory_for_pointer_load(source, pointer));
    record_canonical_load_projection(source, &projected, pointer);
    projected
}

/// Checks whether two resource forms denote the same resource using only
/// exact facts and the bounded memory-resolution relation. This is intended
/// for certificate validation: it does not search for containment or separation.
pub(crate) fn resources_directly_match(
    left: &Resource,
    right: &Resource,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    let values_match = |left: &ProgramValue, right: &ProgramValue| match (left, right) {
        (ProgramValue::Void, ProgramValue::Void) => true,
        (ProgramValue::Int32(left), ProgramValue::Int32(right)) => {
            crate::instrumentation::measure_operation(
                "kernel",
                "resource context equality",
                "resource direct match: bitvector value",
                || {
                    int32_operand_values_equal_for_memory_resolution(
                        MachineOperandView::Shared(left.operand_root()),
                        MachineOperandView::Shared(right.operand_root()),
                        assumptions,
                    )
                },
            )
        }
        (ProgramValue::UInt8(_), ProgramValue::UInt8(_))
        | (ProgramValue::Int8(_), ProgramValue::Int8(_))
        | (ProgramValue::Int16(_), ProgramValue::Int16(_))
        | (ProgramValue::UInt16(_), ProgramValue::UInt16(_)) => {
            let (_, left) = left.written_integer_operand().expect("narrow operand");
            let (_, right) = right.written_integer_operand().expect("narrow operand");
            crate::instrumentation::measure_operation(
                "kernel",
                "resource context equality",
                "resource direct match: bitvector value",
                || bitvector_operands_proven_equal_for_memory_resolution(left, right, assumptions),
            )
        }
        (ProgramValue::Pointer(left), ProgramValue::Pointer(right)) => {
            crate::instrumentation::measure_operation(
                "kernel",
                "resource context equality",
                "resource direct match: pointer value",
                || {
                    assumptions.pointer_provenance_match(left, right)
                        && pointers_match_for_resource_check(left, right, assumptions)
                },
            )
        }
        _ => false,
    };
    match (left, right) {
        (Resource::Memory(left), Resource::Memory(right)) => {
            left == right
                || (((!left.typed_carrier
                    || assumptions.access_provenance_matches_range(
                        left.access_provenance(),
                        left,
                        right,
                    ))
                    && (!right.typed_carrier
                        || assumptions.access_provenance_matches_range(
                            right.access_provenance(),
                            right,
                            left,
                        )))
                    && crate::instrumentation::measure_operation(
                        "kernel",
                        "resource context equality",
                        "resource memory match: width",
                        || left.element_width() == right.element_width(),
                    )
                    && match (left.kind(), right.kind()) {
                        // 64-bit bounds, such as a whole object of abstract
                        // size, `[0, sizeof(T))`, match as written.
                        (RangeIndexKind::UInt64, RangeIndexKind::UInt64) => {
                            left.wide_bounds() == right.wide_bounds()
                        }
                        (RangeIndexKind::Int32, RangeIndexKind::Int32) => {
                            let (left_start, left_end) = left.retained_bounds();
                            let (right_start, right_end) = right.retained_bounds();
                            crate::instrumentation::measure_operation(
                                "kernel",
                                "resource context equality",
                                "resource memory match: start",
                                || {
                                    bitvectors_match_for_resource_check(
                                        left_start,
                                        right_start,
                                        assumptions,
                                    )
                                },
                            ) && crate::instrumentation::measure_operation(
                                "kernel",
                                "resource context equality",
                                "resource memory match: end",
                                || {
                                    bitvectors_match_for_resource_check(
                                        left_end,
                                        right_end,
                                        assumptions,
                                    )
                                },
                            )
                        }
                        _ => false,
                    }
                    && crate::instrumentation::measure_operation(
                        "kernel",
                        "resource context equality",
                        "resource memory match: base",
                        || {
                            pointers_match_for_resource_check(
                                left.base(),
                                right.base(),
                                assumptions,
                            )
                        },
                    ))
        }
        (Resource::Instance(left), Resource::Instance(right)) => {
            left.identity() == right.identity()
                && left.name() == right.name()
                && left.schema() == right.schema()
                && left.resource_arguments() == right.resource_arguments()
                && left.arguments().len() == right.arguments().len()
                && left.fields().len() == right.fields().len()
                && left
                    .arguments()
                    .roots()
                    .chain(left.fields().roots())
                    .zip(right.arguments().roots().chain(right.fields().roots()))
                    .all(|(a, b)| resource_field_roots_proven_equal(a, b, assumptions))
        }
        (
            Resource::Composite {
                name: left_name,
                arguments: left_arguments,
            },
            Resource::Composite {
                name: right_name,
                arguments: right_arguments,
            },
        )
        | (
            Resource::Token {
                name: left_name,
                arguments: left_arguments,
            },
            Resource::Token {
                name: right_name,
                arguments: right_arguments,
            },
        ) => {
            left_name == right_name
                && left_arguments.len() == right_arguments.len()
                && left_arguments
                    .iter()
                    .zip(right_arguments.iter())
                    .all(|(left, right)| match (left, right) {
                        (
                            crate::kernel::ResourceFieldValue::Program(left),
                            crate::kernel::ResourceFieldValue::Program(right),
                        ) => values_match(left, right),
                        _ => resource_field_values_proven_equal(left, right, assumptions),
                    })
        }
        _ => false,
    }
}

fn bitvectors_match_for_resource_check(
    left: &StoredMachineTerm,
    right: &StoredMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    let left = left.operand_view();
    let right = right.operand_view();
    // SymbolicMemory-range endpoints are int32 values. Their equality does not
    // identify byte offsets or grant access to either range.
    left.same_predicate_operand(right) || assumptions.int32_values_known_equal_views(left, right)
}

pub(in crate::kernel) fn pointer_offsets_match_from_memory_derivations(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    match (left.view(), right.view()) {
        (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) => {
            pointer_offsets_match_from_memory_derivations(left_a, right_a, assumptions)
                && pointer_offsets_match_from_memory_derivations(left_b, right_b, assumptions)
        }
        (
            OffsetView::Int32Scaled {
                index: left,
                byte_width: left_width,
            },
            OffsetView::Int32Scaled {
                index: right,
                byte_width: right_width,
            },
        ) => {
            left_width == right_width
                && (int32_operand_values_equal_for_memory_resolution(
                    left.operand_view(),
                    right.operand_view(),
                    assumptions,
                ) || explicit_atomic_equality_from_memory_derivations_views(
                    left.operand_view(),
                    right.operand_view(),
                    assumptions,
                ))
        }
        _ => false,
    }
}

fn pointer_offsets_match_for_resource_check(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    if crate::instrumentation::measure_operation(
        "kernel",
        "resource context equality",
        "resource pointer offset: derivation edges",
        || pointer_offsets_match_from_memory_derivations(left, right, assumptions),
    ) {
        return true;
    }
    let transported_matches = |offset: &AddressOffset, target: &AddressOffset| {
        // Transport to each point a read in the target was made at.
        let mut points = Vec::new();
        collect_pointer_offset_read_points(target, &mut points);
        points.into_iter().any(|point| {
            let transported = crate::instrumentation::measure_operation(
                "kernel",
                "resource context equality",
                "resource pointer offset transport: rewrite",
                || {
                    transport_framed_atomic_pointer_offset(
                        offset,
                        &point,
                        Some((assumptions, false)),
                    )
                },
            );
            transported.is_some_and(|transported| {
                crate::instrumentation::measure_operation(
                    "kernel",
                    "resource context equality",
                    "resource pointer offset transport: compare",
                    || {
                        pointer_offsets_proven_equal_for_memory_resolution(
                            &transported,
                            target,
                            assumptions,
                        )
                    },
                )
            })
        })
    };
    if crate::instrumentation::measure_operation(
        "kernel",
        "resource context equality",
        "resource pointer offset: framed transport",
        || transported_matches(left, right) || transported_matches(right, left),
    ) {
        return true;
    }
    crate::instrumentation::measure_operation(
        "kernel",
        "resource context equality",
        "resource pointer offset: effect equality",
        || program_pointer_offsets_proven_equal_for_effect(left, right, assumptions),
    )
}

fn pointers_match_for_resource_check(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if left == right {
        return true;
    }
    if left.base == right.base
        && pointer_offsets_match_for_resource_check(&left.offset, &right.offset, assumptions)
    {
        return true;
    }
    crate::instrumentation::measure_operation(
        "kernel",
        "resource context equality",
        "resource pointer: general equality",
        || pointers_proven_equal_for_memory_resolution(left, right, assumptions),
    )
}

/// Assumption-free canonical form of a whole memory: every cell key and
/// value canonicalizes its embedded loads. Forms of the same memory
/// produced from different memory states compare equal when their
/// difference is representational.
pub(crate) fn canonical_memory_deep(memory: &SymbolicMemory) -> SymbolicMemory {
    let state = crate::kernel::intern_memory_ref(memory);
    // Equal memories can carry different written producers. The interned
    // state owns the selected roots for as long as this cache key lives.
    let written_roots = memory
        .retains_written_cells
        .then(|| memory.storage_root_identity());
    let key = (state, written_roots);
    if let Some(hit) = DEEP_MEMORY_CACHE.with(|cache| cache.borrow().get(&key).cloned()) {
        return hit;
    }
    let result = canonical_memory_deep_uncached(memory);
    DEEP_MEMORY_CACHE.with(|cache| cache.borrow_mut().insert(key, result.clone()));
    result
}

/// Rebuild the retained integer arithmetic fragment after following its exact
/// registered reads. Other constructors still use the compatibility walker.
pub(in crate::kernel) fn canonicalize_retained_arithmetic(
    root: &KernelTerm,
    mut resolve_read: impl FnMut(&WrittenMachineRead, MachineIntegerType) -> Option<CanonicalReadValue>,
) -> Option<KernelTerm> {
    canonicalize_retained_tree(
        root,
        |read, carrier, _| resolve_read(read, carrier),
        RetainedTreeMode::Arithmetic,
    )
}

/// Which pass of the comparison form ([`crate::kernel::canonical_term`]) a
/// root walk performs.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(in crate::kernel) enum RootStage {
    /// Read-over-write only, as [`canonicalize_atomic_loads`] rewrites.
    Structural,
    /// Read selection of a root the structural pass already rewrote.
    Selection,
    /// Both passes, fused: each read takes its selected structural value.
    /// A range fold's operands take only the structural pass; selection
    /// keeps a fold as built.
    Fused,
}

/// The comparison form's walk of a retained machine-integer root at `stage`,
/// each node once by its identity. It rewrites exactly the nodes the written
/// passes rewrite, at every node kind, and keeps the rest as built. A read
/// takes `resolve_read`'s value for the stage it is met at. Total over
/// machine-integer roots.
pub(in crate::kernel) fn canonicalize_root_at_stage(
    root: &KernelTerm,
    stage: RootStage,
    resolve_read: impl FnMut(
        &WrittenMachineRead,
        MachineIntegerType,
        RootStage,
    ) -> Option<CanonicalReadValue>,
) -> KernelTerm {
    canonicalize_retained_tree(root, resolve_read, RetainedTreeMode::Root(stage))
        .expect("the root walk covers every machine-integer root")
}

/// Which nodes [`canonicalize_retained_tree`] walks.
#[derive(Clone, Copy, PartialEq, Eq)]
enum RetainedTreeMode {
    /// Machine binary, unary and cast nodes and `If` with a checked guard.
    Arithmetic,
    /// Binary and unary nodes only; a plain child is canonical only at depth one.
    StoredArithmetic,
    /// Every node kind of a machine-integer root, at a pass of the
    /// comparison form. A plain child is canonical only at depth one: the
    /// written passes rebuild every operator of a term they open.
    Root(RootStage),
}

/// What the root walk does at one node.
enum RootPlan<'a> {
    /// Both passes keep the node as built.
    Keep,
    /// Selection names a registered load variable by its read.
    Rename,
    /// An admitted exact read, resolved by the stage's query.
    Read(WrittenMachineRead),
    /// Rebuild from the operands, each walked at the given stage.
    Children(&'a [KernelTerm], RootStage),
    /// An address or offset equality guard: the passes rebuild it from
    /// its re-added displacements.
    PointerGuard,
    /// A node whose payload is still a written word, of the named kind:
    /// the written pass rewrites it.
    Compatibility(&'static str),
}

/// How the walk treats an `If` guard or a Boolean cast operand.
enum GuardPlan {
    Kept,
    Walked,
    Compatibility(&'static str),
}

fn root_guard_plan(guard: &KernelTerm, stage: RootStage) -> GuardPlan {
    let view = BooleanOperandView::Shared(guard);
    match guard.node() {
        KernelTermNode::BoolCompare { .. } | KernelTermNode::BoolOverflow { .. } => {
            GuardPlan::Walked
        }
        KernelTermNode::AddressEqual { .. } => match view.written_address_operands() {
            Some(_) => GuardPlan::Walked,
            None => GuardPlan::Kept,
        },
        KernelTermNode::AddressOffsetEqual { .. } => match view.written_offset_operands() {
            Some(_) => GuardPlan::Walked,
            None => GuardPlan::Kept,
        },
        KernelTermNode::FloatIdentity { .. }
        | KernelTermNode::FloatCompare { .. }
        | KernelTermNode::FloatClassify { .. }
            if stage == RootStage::Structural =>
        {
            GuardPlan::Walked
        }
        // TODO(M5-delete): selection of floating predicate reads.
        _ if view.float_predicate().is_some() => {
            GuardPlan::Compatibility("float arithmetic (a float predicate guard)")
        }
        // The structural pass keeps every other guard; selection keeps the
        // guards it can meet.
        _ => GuardPlan::Kept,
    }
}

fn root_plan(term: &KernelTerm, stage: RootStage) -> RootPlan<'_> {
    use KernelTermNode as Node;
    if stage == RootStage::Structural {
        match term.node() {
            Node::FloatBinary { .. }
            | Node::FloatNegate { .. }
            | Node::FloatConvert { .. }
            | Node::FloatIdentity { .. }
            | Node::FloatCompare { .. }
            | Node::FloatClassify { .. } => {
                return RootPlan::Children(term.children(), stage);
            }
            Node::ObservedArgument(_) | Node::CallArgument(_) | Node::NativeDescriptor(_)
                if FloatOperandView::from_shared(term).is_some()
                    && let Some(operand) = FloatOperandView::argument_root(term) =>
            {
                return RootPlan::Children(std::slice::from_ref(operand), stage);
            }
            Node::ImportedScalar(_) if FloatOperandView::from_shared(term).is_some() => {
                // A raw floating input can own untyped word slots. Its slot
                // walk supplies the width of each read independently.
                return RootPlan::Children(&[], stage);
            }
            Node::If { .. } => {}
            // Structural read resolution only produces machine integers.
            // Float cells, calls and match arms keep their selected producer.
            _ if FloatOperandView::from_shared(term).is_some() => return RootPlan::Keep,
            _ => {}
        }
    }
    if term.plain_word_depth() == Some(1) {
        return RootPlan::Keep;
    }
    let read = match term.node() {
        Node::ImportedScalar(input) => input.exact_machine_read().map(|(_, read)| read.clone()),
        _ => term
            .held_written_machine_read()
            .map(std::borrow::Cow::into_owned),
    };
    if let Some(read) = read {
        let (point, _, kind) = read.written_read_parts();
        if read.is_registered()
            && point.read_version_id().is_some()
            && kind.written_integer_format().is_some()
        {
            return RootPlan::Read(read);
        }
        // TODO(M5-delete): X root node for an unadmitted MemoryLoad
        return RootPlan::Compatibility("an unadmitted MemoryLoad");
    }
    match term.node() {
        Node::Variable(_) if stage == RootStage::Structural => RootPlan::Keep,
        Node::Variable(_) => RootPlan::Rename,
        Node::MachineBinary { arguments, .. } => RootPlan::Children(arguments, stage),
        Node::MachineUnary { operand, .. } => {
            RootPlan::Children(std::slice::from_ref(operand), stage)
        }
        Node::MachineCast {
            encoding, operand, ..
        } if *encoding != MachineCastSpelling::Generic || operand.is_shared_machine_operand() => {
            RootPlan::Children(std::slice::from_ref(operand), stage)
        }
        // TODO(M5-delete): X root node for a generic cast of a written payload
        Node::MachineCast { .. } => RootPlan::Compatibility("a generic cast of a written payload"),
        Node::If { arguments } => match root_guard_plan(&arguments[0], stage) {
            GuardPlan::Kept => RootPlan::Children(&arguments[1..], stage),
            GuardPlan::Walked => RootPlan::Children(arguments, stage),
            GuardPlan::Compatibility(kind) => RootPlan::Compatibility(kind),
        },
        // The structural pass keeps a cast as built; selection keeps a value
        // operand and walks a predicate.
        Node::BoolCast { operand, .. }
            if stage == RootStage::Structural
                || BooleanOperandView::Shared(operand).is_bool_value_form() =>
        {
            RootPlan::Keep
        }
        // The structural pass left the predicate as built: only selection
        // rewrites it.
        Node::BoolCast { operand, .. } => match root_guard_plan(operand, stage) {
            GuardPlan::Kept => RootPlan::Keep,
            GuardPlan::Walked => {
                RootPlan::Children(std::slice::from_ref(operand), RootStage::Selection)
            }
            GuardPlan::Compatibility(kind) => RootPlan::Compatibility(kind),
        },
        // Selection keeps a fold, whose body is under its binders; the
        // structural pass rewrites all four operands.
        Node::Fold(_) if stage == RootStage::Selection => RootPlan::Keep,
        Node::Fold(fold) => RootPlan::Children(&fold.arguments, RootStage::Structural),
        Node::MachineWordCall { arguments, .. }
            if arguments.iter().all(|argument| {
                matches!(argument.ty(), KernelType::Program(ty)
                    if MachineIntegerType::from_program_type(*ty).is_some())
            }) =>
        {
            RootPlan::Children(arguments, stage)
        }
        // TODO(M5-delete): X root node for an unrecognized PureFunctionApplication
        Node::MachineWordCall { .. } => {
            RootPlan::Compatibility("an unrecognized PureFunctionApplication")
        }
        // TODO(M5-delete): X root node for a WrittenMachine payload
        Node::WrittenMachine(_) => RootPlan::Compatibility("a WrittenMachine payload"),
        // TODO(M5-delete): X root node for an ImportedScalar payload
        Node::ImportedScalar(_) => RootPlan::Compatibility("an ImportedScalar payload"),
        // TODO(M5-delete): X root node for a MachineObservationInput payload
        Node::MachineObservationInput { .. } => {
            RootPlan::Compatibility("a MachineObservationInput payload")
        }
        // TODO(M5-delete): X root node for an ObservedArgument or CallArgument payload
        Node::ObservedArgument(_) | Node::CallArgument(_) => {
            RootPlan::Compatibility("an ObservedArgument or CallArgument payload")
        }
        // TODO(M5-delete): X root node for float arithmetic (a float-to-integer conversion)
        Node::FloatConvert { .. } => {
            RootPlan::Compatibility("float arithmetic (a float-to-integer conversion)")
        }
        // Guard operands a walked guard holds.
        Node::BoolCompare { arguments, .. } | Node::BoolOverflow { arguments, .. } => {
            RootPlan::Children(arguments, stage)
        }
        Node::AddressEqual { .. } | Node::AddressOffsetEqual { .. } => RootPlan::PointerGuard,
        // Both passes keep integer conversions, Click calls, matches,
        // application counts and address observations as built.
        _ => RootPlan::Keep,
    }
}

/// A displacement whose scaled indices are retained roots, re-added as the
/// written passes rebuild it: they keep a shared index as built, so the
/// only rewrite is the folding sum.
fn readded_offset(offset: &AddressOffset) -> AddressOffset {
    enum Task<'a> {
        Visit(&'a AddressOffset),
        Add,
    }
    let mut tasks = vec![Task::Visit(offset)];
    let mut results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(offset) => match offset.view() {
                OffsetView::Add(left, right) => {
                    tasks.push(Task::Add);
                    tasks.push(Task::Visit(right));
                    tasks.push(Task::Visit(left));
                }
                _ => results.push(offset.clone()),
            },
            Task::Add => {
                let right = results.pop().expect("visited right offset");
                let left = results.pop().expect("visited left offset");
                results.push(AddressOffset::add(left, right));
            }
        }
    }
    results.pop().expect("one offset")
}

/// The written pass's rewrite of a node whose payload is still a written
/// word, at `stage`.
fn compatibility_root(
    term: &KernelTerm,
    carrier: MachineIntegerType,
    stage: RootStage,
    kind: &'static str,
) -> KernelTerm {
    #[cfg(test)]
    eprintln!("canonical root compatibility arm: {kind}");
    #[cfg(not(test))]
    let _ = kind;
    let written = MachineOperandView::Shared(term).written_predicate_operand();
    let word = match stage {
        RootStage::Structural => canonicalize_atomic_loads_deep(&written),
        RootStage::Selection => crate::kernel::eval::select_scalar_reads(&written),
        RootStage::Fused => crate::kernel::eval::canonical_term(&written),
    };
    KernelTermImport::default().machine(carrier, &word)
}

fn canonicalize_retained_tree(
    root: &KernelTerm,
    mut resolve_read: impl FnMut(
        &WrittenMachineRead,
        MachineIntegerType,
        RootStage,
    ) -> Option<CanonicalReadValue>,
    mode: RetainedTreeMode,
) -> Option<KernelTerm> {
    enum Step<'a> {
        Visit(&'a KernelTerm, RootStage),
        Ready(&'a KernelTerm, RootStage),
    }

    let stored_arithmetic = mode == RetainedTreeMode::StoredArithmetic;
    let root_stage = match mode {
        RetainedTreeMode::Root(stage) => Some(stage),
        _ => None,
    };
    let plain_is_identity = |term: &KernelTerm| {
        term.plain_word_depth()
            .is_some_and(|depth| !(stored_arithmetic || root_stage.is_some()) || depth == 1)
    };
    // A plain root is canonical whatever the mode.
    if root.plain_word_depth().is_some() && (root_stage.is_some() || plain_is_identity(root)) {
        return Some(root.clone());
    }
    let children = |term| retained_canonical_children(term, mode);

    fn retained_canonical_children(
        term: &KernelTerm,
        mode: RetainedTreeMode,
    ) -> Option<&[KernelTerm]> {
        match term.node() {
            KernelTermNode::MachineBinary { arguments, .. } => Some(arguments),
            KernelTermNode::MachineUnary { operand, .. } => Some(std::slice::from_ref(operand)),
            _ if mode == RetainedTreeMode::StoredArithmetic => None,
            KernelTermNode::MachineCast {
                encoding, operand, ..
            } if *encoding != MachineCastSpelling::Generic
                || operand.is_shared_machine_operand() =>
            {
                Some(std::slice::from_ref(operand))
            }
            KernelTermNode::If { arguments } => {
                let guard = BooleanOperandView::Shared(&arguments[0]);
                if matches!(
                    arguments[0].node(),
                    KernelTermNode::BoolCompare { .. } | KernelTermNode::BoolOverflow { .. }
                ) {
                    Some(arguments)
                } else {
                    (guard.is_bool_value_form()
                        || guard.is_integer_comparison()
                        || matches!(arguments[0].node(), KernelTermNode::BoolLiteral(_)))
                    .then_some(&arguments[1..])
                }
            }
            KernelTermNode::BoolCompare { arguments, .. }
            | KernelTermNode::BoolOverflow { arguments, .. } => Some(arguments),
            _ => None,
        }
    }

    // The arithmetic modes leave a bare read to their callers.
    if root_stage.is_none() {
        children(root)?;
    }

    // Check the complete fragment before performing any read queries. A mixed
    // tree uses the compatibility walk with its original memo and work charges.
    let start = root_stage.unwrap_or(RootStage::Fused);
    let mut pending = vec![Step::Visit(root, start)];
    let mut seen = std::collections::HashSet::new();
    let mut order = Vec::new();
    while let Some(step) = pending.pop() {
        match step {
            Step::Visit(term, stage) if seen.insert((term.id(), stage)) => {
                if root_stage.is_some() {
                    let plan = root_plan(term, stage);
                    if let RootPlan::Children(operands, operand_stage) = plan {
                        pending.push(Step::Ready(term, stage));
                        pending.extend(
                            operands
                                .iter()
                                .rev()
                                .map(|operand| Step::Visit(operand, operand_stage)),
                        );
                    } else {
                        order.push((term, stage, plan));
                    }
                    continue;
                }
                if plain_is_identity(term) {
                    order.push((term, stage, RootPlan::Keep));
                    continue;
                }
                let read = match term.node() {
                    KernelTermNode::ImportedScalar(input) => {
                        input.exact_machine_read().map(|(_, read)| read.clone())
                    }
                    _ => term
                        .held_written_machine_read()
                        .map(std::borrow::Cow::into_owned),
                };
                if let Some(read) = read {
                    let (point, _, kind) = read.written_read_parts();
                    if !read.is_registered()
                        || point.read_version_id().is_none()
                        || kind.written_integer_format().is_none()
                    {
                        return None;
                    }
                    order.push((term, stage, RootPlan::Read(read)));
                    continue;
                }
                pending.push(Step::Ready(term, stage));
                pending.extend(
                    children(term)?
                        .iter()
                        .rev()
                        .map(|child| Step::Visit(child, stage)),
                );
            }
            Step::Visit(..) => {}
            Step::Ready(term, stage) => order.push((term, stage, RootPlan::Children(&[], stage))),
        }
    }

    let constant_in32 = |term: &KernelTerm, format| {
        let view = MachineOperandView::Shared(term);
        match view.written_literal_bits() {
            Some((MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits)) => {
                KernelTerm::machine_word(format, bits)
            }
            _ => term.clone(),
        }
    };
    let mut results = std::collections::HashMap::<(u64, RootStage), KernelTerm>::new();
    for (term, stage, plan) in order {
        crate::instrumentation::record_deterministic_work(1);
        // The stage a node's operands were walked at (see `root_plan`).
        let operand_stage = match term.node() {
            KernelTermNode::Fold(_) if root_stage.is_some() => RootStage::Structural,
            KernelTermNode::BoolCast { .. } if root_stage.is_some() => RootStage::Selection,
            _ => stage,
        };
        let result = |child: &KernelTerm| &results[&(child.id(), operand_stage)];
        match plan {
            RootPlan::Keep => {
                results.insert((term.id(), stage), term.clone());
                continue;
            }
            RootPlan::Rename => {
                // Selection names a registered load variable by its read, as
                // written; any other variable is kept.
                let rebuilt = match (term.node(), term.ty()) {
                    (KernelTermNode::Variable(variable), KernelType::Program(ty))
                        if let Some(carrier) = MachineIntegerType::from_program_type(*ty)
                            && let Some(read) =
                                crate::kernel::eval::registered_load_read_for_variable(
                                    variable,
                                ) =>
                    {
                        KernelTerm::from_owned_machine_read(carrier, read)
                    }
                    _ => term.clone(),
                };
                results.insert((term.id(), stage), rebuilt);
                continue;
            }
            RootPlan::PointerGuard => {
                let view = BooleanOperandView::Shared(term);
                let guard = if let Some([left, right]) = view.written_address_operands() {
                    StoredConditionTerm::written_address_equal(
                        &Address::new(left.base.clone(), readded_offset(&left.offset)),
                        &Address::new(right.base.clone(), readded_offset(&right.offset)),
                    )
                } else {
                    let [left, right] = view
                        .written_offset_operands()
                        .expect("a walked offset equality");
                    StoredConditionTerm::written_offset_equal(
                        &readded_offset(left),
                        &readded_offset(right),
                    )
                };
                results.insert((term.id(), stage), guard.kernel_operand());
                continue;
            }
            RootPlan::Read(_) | RootPlan::Compatibility(_) | RootPlan::Children(..) => {}
        }
        if let KernelTermNode::BoolCompare { arguments, .. }
        | KernelTermNode::BoolOverflow { arguments, .. } = term.node()
        {
            let [left, right] = arguments.each_ref().map(result);
            let guard = if left == &arguments[0] && right == &arguments[1] {
                term.clone()
            } else {
                let (operator, _) = BooleanOperandView::Shared(term).machine_predicate()?;
                operator
                    .build_written([left, right].map(MachineOperandView::Shared))
                    .kernel_operand()
            };
            results.insert((term.id(), stage), guard);
            continue;
        }
        if stage == RootStage::Structural {
            let rebuilt = match term.node() {
                KernelTermNode::FloatBinary { .. }
                | KernelTermNode::FloatNegate { .. }
                | KernelTermNode::FloatConvert { .. } => {
                    Some(term.rebuild_float_operation(|child| result(child).clone()))
                }
                KernelTermNode::FloatIdentity { .. }
                | KernelTermNode::FloatCompare { .. }
                | KernelTermNode::FloatClassify { .. } => {
                    let predicate = BooleanOperandView::Shared(term).float_predicate()?;
                    Some(predicate.try_rewrite(|operand| {
                        let FloatOperandView::Shared(child) = operand else {
                            return None;
                        };
                        Some(result(child).clone())
                    })?)
                }
                KernelTermNode::If {
                    arguments: [guard, yes, no],
                } if FloatOperandView::from_shared(term).is_some() => {
                    let guard = results.get(&(guard.id(), stage)).unwrap_or(guard);
                    Some(KernelTerm::conditional_raw(
                        term.ty().clone(),
                        [guard.clone(), result(yes).clone(), result(no).clone()],
                    ))
                }
                KernelTermNode::ImportedScalar(_)
                    if FloatOperandView::from_shared(term).is_some() =>
                {
                    Some(term.map_word_slot_roots(|input| Some(structural_root(input)))?)
                }
                KernelTermNode::ObservedArgument(_)
                | KernelTermNode::CallArgument(_)
                | KernelTermNode::NativeDescriptor(_)
                    if FloatOperandView::from_shared(term).is_some()
                        && let Some(input) = FloatOperandView::argument_root(term) =>
                {
                    let mapped = result(input);
                    Some(if mapped == input {
                        term.clone()
                    } else {
                        mapped.clone()
                    })
                }
                _ => None,
            };
            if let Some(rebuilt) = rebuilt {
                results.insert((term.id(), stage), rebuilt);
                continue;
            }
        }
        let KernelType::Program(ty) = term.ty() else {
            return None;
        };
        let carrier = MachineIntegerType::from_program_type(*ty)?;
        let rebuilt = match plan {
            RootPlan::Compatibility(kind) => compatibility_root(term, carrier, stage, kind),
            RootPlan::Read(read) => {
                let key = canonical_written_read_key(&read);
                match resolve_read(&read, carrier, stage)? {
                    CanonicalReadValue::RetainedRead(_, selected)
                        if canonical_written_read_key(&selected) == key =>
                    {
                        term.clone()
                    }
                    CanonicalReadValue::RetainedRead(_, selected) => {
                        KernelTerm::from_owned_machine_read(carrier, selected)
                    }
                    CanonicalReadValue::RetainedOperand(value) => {
                        KernelTerm::written_machine_operand_view(carrier, value.operand_view())
                    }
                    CanonicalReadValue::Written(word) => {
                        KernelTerm::owned_written_machine_operand(carrier, word)
                    }
                }
            }
            _ => match term.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => {
                    let rebuilt = arguments.each_ref().map(|child| {
                        let child = result(child);
                        if matches!(
                            format,
                            MachineIntegerType::Int32 | MachineIntegerType::UInt32
                        ) {
                            constant_in32(child, *format)
                        } else {
                            child.clone()
                        }
                    });
                    if &rebuilt == arguments {
                        term.clone()
                    } else {
                        KernelTerm::machine_binary_shared_as(carrier, *format, *operator, rebuilt)
                    }
                }
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => {
                    let child = result(operand);
                    let child = if matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32
                    ) {
                        constant_in32(child, MachineIntegerType::Int32)
                    } else {
                        child.clone()
                    };
                    if &child == operand {
                        term.clone()
                    } else {
                        KernelTerm::machine_unary_shared(*format, *operator, child)
                            .with_machine_observation_type(carrier)
                    }
                }
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => {
                    let child = result(operand);
                    if *encoding == MachineCastSpelling::Generic {
                        if child.is_shared_machine_operand() {
                            child
                                .checking_machine_cast_preserving_sign_pairs(*source, *destination)
                                .with_machine_observation_type(carrier)
                        } else if root_stage.is_some() {
                            // TODO(M5-delete): X root node for a generic cast of a written payload
                            #[cfg(test)]
                            eprintln!(
                                "canonical root compatibility arm: a generic cast of a written payload"
                            );
                            let written = MachineOperandView::Shared(child)
                                .written_predicate_operand()
                                .into_owned();
                            let cast = BitvectorUnaryOp::Cast {
                                spelling: MachineCastSpelling::Generic,
                                from: *source,
                                to: *destination,
                            };
                            KernelTerm::owned_written_machine_operand(carrier, cast.build(written))
                        } else {
                            return None;
                        }
                    } else {
                        let child = if matches!(
                            encoding,
                            MachineCastSpelling::Int64From32
                                | MachineCastSpelling::UInt64From32
                                | MachineCastSpelling::Int64FromUInt32
                                | MachineCastSpelling::UInt64FromInt32
                        ) {
                            constant_in32(child, MachineIntegerType::Int32)
                        } else {
                            child.clone()
                        };
                        if &child == operand {
                            term.clone()
                        } else {
                            KernelTerm::machine_cast_shared(*encoding, *source, *destination, child)
                                .with_machine_observation_type(carrier)
                        }
                    }
                }
                KernelTermNode::If {
                    arguments: [guard, yes, no],
                } => {
                    let [left, right] = [yes, no].map(result);
                    let resolved_guard = results.get(&(guard.id(), stage)).unwrap_or(guard);
                    if left == yes && right == no && resolved_guard == guard {
                        term.clone()
                    } else {
                        KernelTerm::machine_if_shared(
                            carrier,
                            [resolved_guard.clone(), left.clone(), right.clone()],
                        )
                    }
                }
                KernelTermNode::BoolCast {
                    destination,
                    operand,
                } => {
                    let guard = result(operand);
                    if guard == operand {
                        term.clone()
                    } else {
                        KernelTerm::bool_cast(*destination, guard.clone()).ok()?
                    }
                }
                KernelTermNode::Fold(fold) => {
                    let operands = fold
                        .arguments
                        .each_ref()
                        .map(|operand| result(operand).clone());
                    if operands == fold.arguments {
                        term.clone()
                    } else {
                        KernelFold::new(fold.index, fold.accumulator, fold.item, operands)
                            .ok()?
                            .with_names(fold.names.clone())
                            .into_term()
                    }
                }
                KernelTermNode::MachineWordCall { name, arguments } => {
                    let operands: Vec<_> = arguments
                        .iter()
                        .map(|operand| result(operand).clone())
                        .collect();
                    // The written rebuild folds a literal numeric conversion.
                    if let [operand] = operands.as_slice()
                        && let Some(folded) =
                            crate::kernel::primitives::float_conversion::fold_literal_conversion_root(name, operand)
                    {
                        folded.with_machine_observation_type(carrier)
                    } else if &operands == arguments {
                        term.clone()
                    } else {
                        KernelTerm::machine_word_call(carrier, name.clone(), operands)
                    }
                }
                _ => unreachable!("only checked expressions have a rebuild step"),
            },
        };
        results.insert((term.id(), stage), rebuilt);
    }
    results.remove(&(root.id(), start))
}

fn structural_arithmetic_read(
    read: &WrittenMachineRead,
    carrier: MachineIntegerType,
) -> Option<CanonicalReadValue> {
    Some(
        canonicalize_atomic_written_read(read, &canonical_written_read_key(read), carrier)
            .into_canonical(),
    )
}

/// Canonical arithmetic for order keys whose reads resolve or have a checked
/// scalar comparison identity.
pub(in crate::kernel) fn canonicalize_retained_order_arithmetic(
    root: &KernelTerm,
) -> Option<KernelTerm> {
    let resolved = canonicalize_retained_tree(
        root,
        |read, carrier, _| {
            let result = structural_arithmetic_read(read, carrier)?;
            match &result {
                CanonicalReadValue::RetainedOperand(value) => {
                    value.root()?.plain_word_depth()?;
                    Some(result)
                }
                CanonicalReadValue::RetainedRead(_, source) => {
                    let (point, address, kind) = source.written_read_parts();
                    if !matches!(address.offset.view(), OffsetView::Constant(_))
                        || LoadKind::of_type(carrier.program_type()) != Some(kind)
                        || crate::kernel::eval::read_access_width(point, address, kind)
                            != Some(kind.byte_width())
                    {
                        return None;
                    }
                    let CanonicalReadValue::RetainedRead(_, selected) =
                        crate::kernel::eval::canonical_selected_read_value(read)?
                    else {
                        return None;
                    };
                    let (point, address, kind) = selected.written_read_parts();
                    if crate::kernel::eval::read_access_width(point, address, kind)
                        .is_some_and(|width| width != kind.byte_width())
                    {
                        return None;
                    }
                    // Project just the numeric observation. The exact selected
                    // load remains in the memo and in the written fact.
                    let operand = StoredMachineTerm::from_root(selected.producer(carrier))?;
                    Some(CanonicalReadValue::RetainedOperand(operand))
                }
                CanonicalReadValue::Written(_) => None,
            }
        },
        RetainedTreeMode::StoredArithmetic,
    )?;
    if resolved.plain_word_depth().is_none() {
        // The legacy importer interprets each child at its written operator's
        // format. Refuse trees where that projection could retag an operand.
        let mut pending = vec![&resolved];
        let mut seen = std::collections::HashSet::new();
        while let Some(term) = pending.pop() {
            if !seen.insert(term.id()) {
                continue;
            }
            let (children, formats): (&[KernelTerm], [_; 2]) = match term.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => {
                    let right = MachineOperandView::Shared(&arguments[1])
                        .binary_right_format(*operator, *format);
                    (arguments, [*format, right])
                }
                KernelTermNode::MachineUnary {
                    format, operand, ..
                } => (std::slice::from_ref(operand), [*format; 2]),
                _ => continue,
            };
            if children
                .iter()
                .zip(formats)
                .any(|(child, format)| child.ty() != &KernelType::Program(format.program_type()))
            {
                return None;
            }
            pending.extend(children);
        }
    }
    Some(resolved)
}

fn canonicalize_retained_word64<const SIGNED: bool>(
    word: &RetainedWord64<SIGNED>,
    preserve_root_read: bool,
) -> RetainedWord64<SIGNED> {
    if (preserve_root_read && word.written_read().is_some()) || word.written_leaf().is_some() {
        return word.clone();
    }
    if let Some(canonical) =
        canonicalize_retained_arithmetic(word.operand_root(), structural_arithmetic_read)
        && let Some(retained) = RetainedWord64::from_exact_root(&canonical)
    {
        return retained;
    }
    let canonical = structural_root(word.operand_root());
    RetainedWord64::from_exact_root(&canonical)
        .or_else(|| {
            RetainedWord64::from_exact_word(
                MachineOperandView::Shared(&canonical)
                    .written_predicate_operand()
                    .into_owned(),
            )
        })
        .unwrap_or_else(|| word.clone())
}

/// The structural pass of the root walk over a stored root.
pub(in crate::kernel) fn structural_root(root: &KernelTerm) -> KernelTerm {
    canonicalize_root_at_stage(root, RootStage::Structural, |read, carrier, _| {
        structural_arithmetic_read(read, carrier)
    })
}

fn canonicalize_retained_integer<const SIGNED: bool, const BITS: u8>(
    word: &crate::kernel::primitives::RetainedWrittenInteger<SIGNED, BITS>,
    preserve_root_read: bool,
) -> crate::kernel::primitives::RetainedWrittenInteger<SIGNED, BITS> {
    use crate::kernel::primitives::RetainedWrittenInteger;
    let view = MachineOperandView::Shared(word.operand_root());
    if (preserve_root_read && view.read_kind().is_some()) || view.written_leaf().is_some() {
        return word.clone();
    }
    if let Some(canonical) =
        canonicalize_retained_arithmetic(word.operand_root(), structural_arithmetic_read)
        && let Some(retained) = RetainedWrittenInteger::from_exact_root(&canonical)
    {
        return retained;
    }
    let canonical = structural_root(word.operand_root());
    RetainedWrittenInteger::from_exact_root(&canonical).unwrap_or_else(|| {
        RetainedWrittenInteger::from_written_word(
            MachineOperandView::Shared(&canonical)
                .written_predicate_operand()
                .into_owned(),
        )
    })
}

/// A Boolean cell value with its reads canonicalized by the root walk, its
/// root kept exactly (a literal is not folded to 0/1).
fn canonicalize_retained_bool(word: &RetainedBool, preserve_root_read: bool) -> RetainedBool {
    let view = MachineOperandView::Shared(word.operand_root());
    if (preserve_root_read && view.read_kind().is_some()) || view.written_leaf().is_some() {
        return word.clone();
    }
    let canonical = structural_root(word.operand_root());
    // The walk keeps a root's type and selects only through admitted reads.
    RetainedBool::from_exact_root(&canonical).expect("the root walk keeps a Boolean cell's root")
}

/// Like the other stored scalar carriers, a count that is itself a read
/// retains the cell selected at the store. Walk only compound counts.
fn canonicalize_stored_count(count: &KernelTerm) -> KernelTerm {
    if count.integer_read_form().is_some() || count.plain_word_depth().is_some() {
        count.clone()
    } else {
        structural_root(count)
    }
}

fn canonical_memory_deep_uncached(memory: &SymbolicMemory) -> SymbolicMemory {
    let mut canonical = memory.clone();
    // A stored read is an immutable value, just as its former reserved name
    // was. Resolving it here would force every slot of a compact run to expand.
    let map_value = |value: &ProgramValue| match value {
        ProgramValue::PointerInteger(record) => ProgramValue::PointerInteger(PointerIntegerValue {
            kind: record.kind.clone(),
            numeric: Box::new(match record.numeric.as_ref() {
                ProgramValue::Int64(word) => {
                    ProgramValue::Int64(canonicalize_retained_word64(word, false))
                }
                ProgramValue::UInt64(word) => {
                    ProgramValue::UInt64(canonicalize_retained_word64(word, false))
                }
                _ => unreachable!("LP64 representation"),
            }),
            pointer: Box::new(
                record
                    .pointer
                    .map_addresses(canonicalize_pointer_loads, canonicalize_stored_count),
            ),
        }),
        ProgramValue::Parameter(term) => ProgramValue::Parameter(term.clone()),
        ProgramValue::Void => ProgramValue::Void,
        ProgramValue::Bool(term) => ProgramValue::Bool(canonicalize_retained_bool(term, true)),
        ProgramValue::Int8(term) => ProgramValue::Int8(canonicalize_retained_integer(term, true)),
        ProgramValue::Int16(term) => ProgramValue::Int16(canonicalize_retained_integer(term, true)),
        ProgramValue::Int32(term) => ProgramValue::Int32(canonicalize_retained_integer(term, true)),
        ProgramValue::UInt8(term) => ProgramValue::UInt8(canonicalize_retained_integer(term, true)),
        ProgramValue::UInt16(term) => {
            ProgramValue::UInt16(canonicalize_retained_integer(term, true))
        }
        ProgramValue::UInt32(term) => {
            ProgramValue::UInt32(canonicalize_retained_integer(term, true))
        }
        ProgramValue::Int64(word) => ProgramValue::Int64(canonicalize_retained_word64(word, true)),
        ProgramValue::UInt64(word) => {
            ProgramValue::UInt64(canonicalize_retained_word64(word, true))
        }
        ProgramValue::Int128(term) => {
            ProgramValue::Int128(canonicalize_retained_integer(term, true))
        }
        ProgramValue::UInt128(term) => {
            ProgramValue::UInt128(canonicalize_retained_integer(term, true))
        }
        ProgramValue::Float32(term) => {
            KernelFloatType::Float32.retain(structural_root(term.root()))
        }
        ProgramValue::Float64(term) => {
            KernelFloatType::Float64.retain(structural_root(term.root()))
        }
        ProgramValue::Pointer(pointer) => ProgramValue::Pointer(
            pointer.map_addresses(canonicalize_pointer_loads, canonicalize_stored_count),
        ),
    };
    let cells = canonical.cells.map_cells_preserving_runs(
        |pointer, value| (canonicalize_pointer_loads(pointer), map_value(value)),
        |pointer, value| {
            let key = canonicalize_pointer_loads(pointer);
            if value.holds_owned_read() {
                // The concrete cell already owns this immutable read. The
                // pointer key can canonicalize independently of its value.
                return (key, value.clone());
            }
            (key, value.with_native_value(map_value(value.native())))
        },
        |_| None,
        |run| {
            // Numeric Load/Copy slots retain structural reads. The cell-value
            // mapper above leaves those read values unchanged.
            // A canonical base plus a constant slot shift is canonical too:
            // slot_pointer and canonicalize_pointer_loads both use the same
            // folding AddressOffset::add constructor. Source cells and
            // derivation edges can vary across the run; neither is sampled.
            matches!(
                run.value_mode(),
                crate::kernel::primitives::RunValueMode::Load
                    | crate::kernel::primitives::RunValueMode::Copy { .. }
            ) && matches!(
                run.element_type(),
                ProgramType::Int8
                    | ProgramType::Int16
                    | ProgramType::Int32
                    | ProgramType::Int64
                    | ProgramType::Int128
                    | ProgramType::UInt8
                    | ProgramType::UInt16
                    | ProgramType::UInt32
                    | ProgramType::UInt64
                    | ProgramType::UInt128
                    | ProgramType::Float32
                    | ProgramType::Float64
            ) && canonicalize_pointer_loads(run.base()) == *run.base()
        },
    );
    canonical.cells = std::sync::Arc::new(cells);
    let union_cells = std::mem::take(&mut canonical.union_cells);
    for ((pointer, program_type), value) in union_cells.iter() {
        let key = canonicalize_pointer_loads(pointer);
        if let Some(value) = memoized_narrow_union_read(value) {
            std::sync::Arc::make_mut(&mut canonical.union_cells)
                .insert((key, *program_type), value);
            continue;
        }
        if let Some(value) = canonicalize_stored_wide_read(value) {
            std::sync::Arc::make_mut(&mut canonical.union_cells)
                .insert((key, *program_type), value);
            continue;
        }
        // TODO(M5-delete): X root node for a Boolean or float cell value and
        // a wide pointer's written element count.
        let mapped = match value.native() {
            ProgramValue::PointerInteger(record) => {
                ProgramValue::PointerInteger(PointerIntegerValue {
                    kind: record.kind.clone(),
                    numeric: Box::new(match record.numeric.as_ref() {
                        ProgramValue::Int64(word) => {
                            ProgramValue::Int64(canonicalize_retained_word64(word, false))
                        }
                        ProgramValue::UInt64(word) => {
                            ProgramValue::UInt64(canonicalize_retained_word64(word, false))
                        }
                        _ => unreachable!("LP64 representation"),
                    }),
                    pointer: Box::new(
                        record
                            .pointer
                            .map_addresses(canonicalize_pointer_loads, structural_root),
                    ),
                })
            }
            ProgramValue::Parameter(term) => ProgramValue::Parameter(term.clone()),
            ProgramValue::Void => ProgramValue::Void,
            ProgramValue::Bool(term) => ProgramValue::Bool(canonicalize_retained_bool(term, false)),
            ProgramValue::Int8(term) => {
                ProgramValue::Int8(canonicalize_retained_integer(term, false))
            }
            ProgramValue::Int16(term) => {
                ProgramValue::Int16(canonicalize_retained_integer(term, false))
            }
            ProgramValue::Int32(term) => {
                ProgramValue::Int32(canonicalize_retained_integer(term, false))
            }
            ProgramValue::UInt8(term) => {
                ProgramValue::UInt8(canonicalize_retained_integer(term, false))
            }
            ProgramValue::UInt16(term) => {
                ProgramValue::UInt16(canonicalize_retained_integer(term, false))
            }
            ProgramValue::UInt32(term) => {
                ProgramValue::UInt32(canonicalize_retained_integer(term, false))
            }
            ProgramValue::Int64(word) => {
                ProgramValue::Int64(canonicalize_retained_word64(word, false))
            }
            ProgramValue::UInt64(word) => {
                ProgramValue::UInt64(canonicalize_retained_word64(word, false))
            }
            ProgramValue::Int128(term) => {
                ProgramValue::Int128(canonicalize_retained_integer(term, false))
            }
            ProgramValue::UInt128(term) => {
                ProgramValue::UInt128(canonicalize_retained_integer(term, false))
            }
            ProgramValue::Float32(term) => {
                KernelFloatType::Float32.retain(structural_root(term.root()))
            }
            ProgramValue::Float64(term) => {
                KernelFloatType::Float64.retain(structural_root(term.root()))
            }
            ProgramValue::Pointer(pointer) => ProgramValue::Pointer(
                pointer.map_addresses(canonicalize_pointer_loads, structural_root),
            ),
        };
        std::sync::Arc::make_mut(&mut canonical.union_cells)
            .insert((key, *program_type), value.with_native_value(mapped));
    }
    canonical.record_diagnostic_transform(
        "canonicalize embedded reads",
        vec![memory.clone()],
        Vec::new(),
    );
    canonical
}

/// Deep-canonical memory equality; see [`canonical_memory_deep`].
pub(crate) fn memories_canonically_equal(left: &SymbolicMemory, right: &SymbolicMemory) -> bool {
    left == right || canonical_memory_deep(left) == canonical_memory_deep(right)
}

/// Why two reads of one cell at one address are one value, by the touch
/// index at each read's own point. Checking repeats the index lookups; no
/// route walks memory history.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AtomicMemoryLoadEqualityEvidence {
    /// Both reads are made of one memory state.
    SameState,
    /// The touch index names one recorded change of the cell for both reads.
    SameVersion(crate::kernel::program_point::ProgramPointId),
    /// The version the index names for the left read (or, swapped, the
    /// right) is the very state the other read is made of, which may be a
    /// state with no path point.
    VersionIsState { swapped: bool },
    /// The index shows both cells holding one value, or one cell holding the
    /// other read itself. That is a value argument, not one version, so
    /// checked consumers do not accept it.
    ShownValue,
}

/// A load equality consumed by one checked operation, together with the
/// exact, locally checkable reason for that equality. The query is retained
/// alongside its evidence so a later checker cannot retarget the witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct CheckedLoadEquality {
    left: CheckedLoadOperand,
    right: CheckedLoadOperand,
    evidence: CheckedLoadEqualityEvidence,
}

/// These witnesses can name either the selected read or its registered
/// variable. The variable's observation is resolved in the active epoch.
#[derive(Clone, Debug, Eq, PartialEq)]
enum CheckedLoadOperand {
    Read(WrittenMachineRead),
    Variable(Variable),
}

impl CheckedLoadOperand {
    #[cfg(test)]
    fn from_word(word: &OldMachineTerm) -> Option<Self> {
        Self::from_view(crate::kernel::MachineOperandView::Old(word))
    }

    fn from_view(operand: crate::kernel::MachineOperandView<'_>) -> Option<Self> {
        if let Some(variable) = operand.variable() {
            return Some(Self::Variable(*variable));
        }
        crate::kernel::eval::written_read_operand(operand).map(Self::Read)
    }

    fn observation(&self) -> Option<crate::kernel::eval::ScalarReadObservation> {
        match self {
            Self::Read(read) => Some(crate::kernel::eval::read_observation_at(
                read.written_read_parts(),
            )),
            Self::Variable(variable) => {
                crate::kernel::eval::named_scalar_read_observation(variable)
            }
        }
    }

    fn key(&self) -> ScalarAtom {
        match self {
            Self::Read(read) => {
                let (load, kind) = read.identity();
                ScalarAtom::Read(load, kind)
            }
            Self::Variable(variable) => ScalarAtom::Variable(*variable),
        }
    }
}

/// A bounded candidate path through aliases indexed under the endpoints.
/// Each retained edge is checked against its exact named premise on checking.
fn selected_pointer_alias_path(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> Option<Vec<(Address, Address)>> {
    let equal = |first: &Address, second: &Address| {
        first == second
            || assumptions.proves_exact(&Proposition::condition_is(
                StoredConditionTerm::address_equal(first, second),
                true,
            ))
            || assumptions.proves_exact(&Proposition::condition_is(
                StoredConditionTerm::address_equal(second, first),
                true,
            ))
    };
    for middle in assumptions.exact_pointer_aliases(left).take(8) {
        if !equal(left, middle) {
            continue;
        }
        if equal(middle, right) {
            return Some(vec![
                (left.clone(), middle.clone()),
                (middle.clone(), right.clone()),
            ]);
        }
    }
    None
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CheckedLoadEqualityEvidence {
    /// Both terms have the same assumption-free canonical form. This is a
    /// structural check, not a lookup through ambient equality facts.
    Canonical,
    /// Both loads resolve to one cell by the execution-recorded memory DAG.
    MemoryDag(AtomicMemoryLoadEqualityEvidence),
    /// The two source-level load terms have congruent addresses, and their
    /// recorded origin states are structurally identical at that cell.
    /// Keeping both endpoints and the selected offset proof makes this a
    /// finite checked path rather than a request to rediscover pointer
    /// equality during proof-object validation.
    OriginDirectState {
        left: OriginLoadEndpoint,
        right: OriginLoadEndpoint,
        offset: PointerOffsetCongruenceEvidence,
    },
    /// Equal-width scalar reads at one execution or explicitly named state,
    /// with exact pointer equality retained as their address witness. The source load
    /// names remain distinct, so explicit proof rewrites keep their addresses.
    OriginAliasedState {
        left: OriginLoadEndpoint,
        right: OriginLoadEndpoint,
        alias: Box<Proposition>,
        alias_path: Option<Vec<(Address, Address)>>,
        retained_states: Option<Box<CheckedLoadEquality>>,
        /// Named endpoints use only a shared defining state, never a
        /// first-observed origin or a call-event correspondence.
        named_program_point: bool,
    },
    /// The two source-level load terms meet along the recorded memory DAG
    /// when viewed at their original execution states.
    OriginMemoryDag {
        left: OriginLoadEndpoint,
        right: OriginLoadEndpoint,
        equality: AtomicMemoryLoadEqualityEvidence,
    },
    /// Both DAG walks stop at registered result views of one opaque call
    /// occurrence owned by the current execution proof.
    SameCheckedCallEvent(CheckedCallLoadEqualityEvidence),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct OriginLoadEndpoint {
    /// The point the read's origin state stands at. A read made from this
    /// endpoint is named there by the touch index.
    point: ProgramPoint,
    pointer: Address,
    kind: LoadKind,
}

impl OriginLoadEndpoint {
    fn memory(&self) -> SharedMemory {
        self.point.seen_memory()
    }

    fn for_observed_term(term: &CheckedLoadOperand) -> Option<Self> {
        let read = term.observation()?;
        Some(Self {
            point: read.origin?,
            pointer: read.pointer,
            kind: read.kind,
        })
    }

    /// The exact selected state, independently of the observed origin.
    fn for_named_term(term: &CheckedLoadOperand) -> Option<Self> {
        let read = term.observation()?;
        Some(Self {
            point: read.point,
            pointer: read.pointer,
            kind: read.kind,
        })
    }

    #[cfg(test)]
    fn matches_observed_term(&self, term: &CheckedLoadOperand) -> bool {
        Self::for_observed_term(term).as_ref() == Some(self)
    }

    fn read_at(&self, pointer: &Address) -> WrittenMachineRead {
        self.point
            .symbolic_scalar_read_descriptor(pointer, self.kind)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct CheckedCallLoadEqualityEvidence {
    event: crate::kernel::proof::CheckedCallEvent,
    pointer: Address,
    /// The call havoc each read's bytes were last changed by.
    left: SharedMemory,
    right: SharedMemory,
}

#[derive(Default)]
struct CheckedLoadEqualityCaptureFrame {
    equalities: Vec<CheckedLoadEquality>,
    call_events: crate::kernel::proof::CheckedCallEvents,
}

struct CheckedCallEventScopeFrame {
    events: crate::kernel::proof::CheckedCallEvents,
    allow_view_registration: bool,
}

thread_local! {
    /// Scoped sinks owned by checked consumers. Nested consumers retain only
    /// the equalities they themselves ask for; an outer sink resumes after
    /// the inner consumer finishes.
    static CHECKED_LOAD_EQUALITY_CAPTURES: std::cell::RefCell<Vec<CheckedLoadEqualityCaptureFrame>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static CHECKED_CALL_EVENT_SCOPES: std::cell::RefCell<Vec<CheckedCallEventScopeFrame>> =
        const { std::cell::RefCell::new(Vec::new()) };
    static CHECKED_ORIGIN_LOAD_EQUALITIES_IN_PROGRESS: std::cell::RefCell<
        BTreeSet<(ScalarAtom, ScalarAtom)>,
    > = const { std::cell::RefCell::new(BTreeSet::new()) };
}

struct CheckedOriginLoadEqualityGuard {
    query: (ScalarAtom, ScalarAtom),
}

impl CheckedOriginLoadEqualityGuard {
    fn enter(left: &CheckedLoadOperand, right: &CheckedLoadOperand) -> Option<Self> {
        let left = left.key();
        let right = right.key();
        let query = if left <= right {
            (left, right)
        } else {
            (right, left)
        };
        CHECKED_ORIGIN_LOAD_EQUALITIES_IN_PROGRESS.with(|queries| {
            let inserted = queries.borrow_mut().insert(query.clone());
            inserted.then_some(Self { query })
        })
    }
}

impl Drop for CheckedOriginLoadEqualityGuard {
    fn drop(&mut self) {
        CHECKED_ORIGIN_LOAD_EQUALITIES_IN_PROGRESS.with(|queries| {
            queries.borrow_mut().remove(&self.query);
        });
    }
}

pub(crate) struct CheckedCallEventScope {
    active: bool,
}

impl CheckedCallEventScope {
    pub(crate) fn start(call_events: &crate::kernel::proof::CheckedCallEvents) -> Self {
        Self::start_with_registration(call_events, false)
    }

    #[cfg(test)]
    pub(crate) fn start_registering_views(
        call_events: &crate::kernel::proof::CheckedCallEvents,
    ) -> Self {
        Self::start_with_registration(call_events, true)
    }

    fn start_with_registration(
        call_events: &crate::kernel::proof::CheckedCallEvents,
        allow_view_registration: bool,
    ) -> Self {
        CHECKED_CALL_EVENT_SCOPES.with(|scopes| {
            scopes.borrow_mut().push(CheckedCallEventScopeFrame {
                events: call_events.clone(),
                allow_view_registration,
            })
        });
        Self { active: true }
    }
}

impl Drop for CheckedCallEventScope {
    fn drop(&mut self) {
        if self.active {
            CHECKED_CALL_EVENT_SCOPES.with(|scopes| {
                scopes.borrow_mut().pop();
            });
        }
    }
}

/// Captures the load equalities consumed while constructing one checked
/// object. Dropping an unfinished capture discards its partial evidence.
pub(crate) struct CheckedLoadEqualityCapture {
    active: bool,
}

impl CheckedLoadEqualityCapture {
    #[cfg(test)]
    pub(crate) fn start() -> Self {
        Self::start_with_call_events(&crate::kernel::proof::CheckedCallEvents::default())
    }

    pub(crate) fn start_with_call_events(
        call_events: &crate::kernel::proof::CheckedCallEvents,
    ) -> Self {
        CHECKED_LOAD_EQUALITY_CAPTURES.with(|captures| {
            captures.borrow_mut().push(CheckedLoadEqualityCaptureFrame {
                equalities: Vec::new(),
                call_events: call_events.clone(),
            });
        });
        Self { active: true }
    }

    pub(crate) fn finish(mut self) -> Vec<CheckedLoadEquality> {
        let captured = CHECKED_LOAD_EQUALITY_CAPTURES.with(|captures| {
            captures
                .borrow_mut()
                .pop()
                .expect("a checked load-equality capture is active")
                .equalities
        });
        self.active = false;
        captured
    }
}

impl Drop for CheckedLoadEqualityCapture {
    fn drop(&mut self) {
        if self.active {
            CHECKED_LOAD_EQUALITY_CAPTURES.with(|captures| {
                captures.borrow_mut().pop();
            });
        }
    }
}

fn retain_checked_load_equality(equality: CheckedLoadEquality) {
    CHECKED_LOAD_EQUALITY_CAPTURES.with(|captures| {
        if let Some(active) = captures.borrow_mut().last_mut() {
            active.equalities.push(equality);
        }
    });
}

fn active_checked_call_events() -> crate::kernel::proof::CheckedCallEvents {
    let captured = CHECKED_LOAD_EQUALITY_CAPTURES.with(|captures| {
        captures
            .borrow()
            .last()
            .map(|frame| frame.call_events.clone())
            .unwrap_or_default()
    });
    if !captured.is_empty() {
        return captured;
    }
    CHECKED_CALL_EVENT_SCOPES.with(|scopes| {
        scopes
            .borrow()
            .last()
            .map(|scope| scope.events.clone())
            .unwrap_or_default()
    })
}

fn active_scope_allows_call_view_registration() -> bool {
    CHECKED_CALL_EVENT_SCOPES.with(|scopes| {
        scopes
            .borrow()
            .last()
            .is_some_and(|scope| scope.allow_view_registration)
    })
}

/// The call havoc that last changed the bytes a `kind` read of `pointer`
/// at `point` reads, as the touch index names it. A point with no path
/// position has no version and gives nothing.
fn call_havoc_version(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<SharedMemory> {
    let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
    let version = point.unchanged_since(pointer, bytes)?;
    matches!(
        version.seen_memory().derivation().as_deref(),
        Some(MemoryDerivation::CallHavoc { .. })
    )
    .then(|| version.seen_memory())
}

fn checked_call_load_equality_evidence(
    left: &WrittenMachineRead,
    right: &WrittenMachineRead,
) -> Option<CheckedCallLoadEqualityEvidence> {
    let (left_point, left_pointer, left_kind) = left.written_read_parts();
    let (right_point, right_pointer, right_kind) = right.written_read_parts();
    if left_pointer != right_pointer || left_kind != right_kind {
        return None;
    }
    let left = call_havoc_version(left_point, left_pointer, left_kind)?;
    let right = call_havoc_version(right_point, right_pointer, right_kind)?;
    let events = active_checked_call_events();
    if active_scope_allows_call_view_registration() {
        let left_derivation = left.derivation();
        let right_derivation = right.derivation();
        let shapes_match = matches!(
            (left_derivation.as_deref(), right_derivation.as_deref()),
            (
                Some(MemoryDerivation::CallHavoc {
                    variable: left_variable,
                    mutable_ranges: left_ranges,
                    ..
                }),
                Some(MemoryDerivation::CallHavoc {
                    variable: right_variable,
                    mutable_ranges: right_ranges,
                    ..
                })
            ) if left_variable == right_variable && left_ranges == right_ranges
        );
        if shapes_match {
            for event in events.events_for_view(&left) {
                if !events.contains_view(&event, &right) {
                    events.register_view(&event, right.clone());
                }
            }
            for event in events.events_for_view(&right) {
                if !events.contains_view(&event, &left) {
                    events.register_view(&event, left.clone());
                }
            }
        }
    }
    events
        .events_for_view(&left)
        .into_iter()
        .find(|event| events.contains_view(event, &right))
        .map(|event| CheckedCallLoadEqualityEvidence {
            event,
            pointer: left_pointer.clone(),
            left,
            right,
        })
}

#[cfg(test)]
pub(super) fn checked_call_event_load_equality_for_test(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    let (Ok(left), Ok(right)) = (
        WrittenMachineRead::from_word(left.clone()),
        WrittenMachineRead::from_word(right.clone()),
    ) else {
        return false;
    };
    with_extended_dag_bridging(|| checked_call_load_equality_evidence(&left, &right).is_some())
}

impl CheckedLoadEquality {
    fn new(
        left: WrittenMachineRead,
        right: WrittenMachineRead,
        allow_canonical_fallback: bool,
    ) -> Option<Self> {
        // Prefer the named-memory DAG: its work is proportional to the two
        // selected derivation paths. Deep canonicalization is a complete
        // structural fallback, but can walk unrelated state cells.
        let previous = EXPLICIT_DAG_CHECK.with(|flag| flag.replace(true));
        let dag_evidence = with_extended_dag_bridging(|| {
            atomic_memory_load_equality_parts(left.written_read_parts(), right.written_read_parts())
                .filter(AtomicMemoryLoadEqualityEvidence::is_fully_typed)
        });
        let call_evidence = dag_evidence
            .is_none()
            .then(|| {
                with_extended_dag_bridging(|| checked_call_load_equality_evidence(&left, &right))
            })
            .flatten();
        EXPLICIT_DAG_CHECK.with(|flag| flag.set(previous));
        let evidence = if let Some(evidence) = dag_evidence {
            CheckedLoadEqualityEvidence::MemoryDag(evidence)
        } else if let Some(evidence) = call_evidence {
            CheckedLoadEqualityEvidence::SameCheckedCallEvent(evidence)
        } else if allow_canonical_fallback {
            if !canonical_read_values_equal(&left, &right) {
                return None;
            }
            CheckedLoadEqualityEvidence::Canonical
        } else {
            return None;
        };
        Some(Self {
            left: CheckedLoadOperand::Read(left),
            right: CheckedLoadOperand::Read(right),
            evidence,
        })
    }

    #[cfg(test)]
    pub(crate) fn checks(&self, assumptions: &PureFactContext) -> bool {
        self.checks_with_call_events(
            assumptions,
            &crate::kernel::proof::CheckedCallEvents::default(),
        )
    }

    #[cfg(test)]
    pub(crate) fn checks_with_call_events(
        &self,
        assumptions: &PureFactContext,
        call_events: &crate::kernel::proof::CheckedCallEvents,
    ) -> bool {
        match &self.evidence {
            CheckedLoadEqualityEvidence::Canonical | CheckedLoadEqualityEvidence::MemoryDag(_) => {
                let (CheckedLoadOperand::Read(left), CheckedLoadOperand::Read(right)) =
                    (&self.left, &self.right)
                else {
                    return false;
                };
                match &self.evidence {
                    CheckedLoadEqualityEvidence::Canonical => {
                        reads_have_one_canonical_value(left, right)
                    }
                    CheckedLoadEqualityEvidence::MemoryDag(evidence) => evidence
                        .checks_read_parts(left.written_read_parts(), right.written_read_parts()),
                    _ => unreachable!("checked read equality"),
                }
            }
            CheckedLoadEqualityEvidence::OriginDirectState {
                left,
                right,
                offset,
            } => {
                left.matches_observed_term(&self.left)
                    && right.matches_observed_term(&self.right)
                    && left.kind == right.kind
                    && left.pointer.base == right.pointer.base
                    && offset.checks(&left.pointer.offset, &right.pointer.offset, assumptions)
                    && memories_match_for_pointer_load(
                        &left.memory(),
                        &right.memory(),
                        &left.pointer,
                    )
            }
            CheckedLoadEqualityEvidence::OriginMemoryDag {
                left,
                right,
                equality,
            } => {
                left.matches_observed_term(&self.left)
                    && right.matches_observed_term(&self.right)
                    && equality.checks_read_parts(
                        left.read_at(&left.pointer).written_read_parts(),
                        right.read_at(&right.pointer).written_read_parts(),
                    )
            }
            CheckedLoadEqualityEvidence::OriginAliasedState {
                left,
                right,
                alias,
                alias_path,
                retained_states,
                named_program_point,
            } => {
                let endpoints_match = if *named_program_point {
                    retained_states.is_none()
                        && OriginLoadEndpoint::for_named_term(&self.left).as_ref() == Some(left)
                        && OriginLoadEndpoint::for_named_term(&self.right).as_ref() == Some(right)
                } else {
                    left.matches_observed_term(&self.left)
                        && right.matches_observed_term(&self.right)
                };
                endpoints_match
                    && left.kind == right.kind
                    && match retained_states {
                        None => left.memory() == right.memory(),
                        Some(equality) => {
                            let CheckedLoadOperand::Read(read) = &equality.left else {
                                return false;
                            };
                            let (memory, pointer, kind) = read.written_read_parts();
                            memory.seen_memory() == left.memory()
                                && kind == left.kind
                                && (pointer == &left.pointer || pointer == &right.pointer)
                                && equality.right
                                    == CheckedLoadOperand::Read(WrittenMachineRead::named(
                                        ProgramPoint::unplaced(&right.memory()),
                                        Box::new(pointer.clone()),
                                        right.kind,
                                    ))
                                && equality.checks_with_call_events(assumptions, call_events)
                        }
                    }
                    && self.left.observation().is_some_and(|read| read.bytes == 4)
                    && self.right.observation().is_some_and(|read| read.bytes == 4)
                    && (alias.as_ref()
                        == &Proposition::condition_is(
                            StoredConditionTerm::address_equal(&left.pointer, &right.pointer),
                            true,
                        )
                        || alias.as_ref()
                            == &Proposition::condition_is(
                                StoredConditionTerm::address_equal(&right.pointer, &left.pointer),
                                true,
                            ))
                    && match alias_path {
                        None => assumptions.proves_exact(alias),
                        Some(path) => {
                            path.first().is_some_and(|step| step.0 == left.pointer)
                                && path.last().is_some_and(|step| step.1 == right.pointer)
                                && path.windows(2).all(|steps| steps[0].1 == steps[1].0)
                                && path.iter().all(|step| {
                                    assumptions.proves_exact(&Proposition::condition_is(
                                        StoredConditionTerm::address_equal(&step.0, &step.1),
                                        true,
                                    )) || assumptions.proves_exact(&Proposition::condition_is(
                                        StoredConditionTerm::address_equal(&step.1, &step.0),
                                        true,
                                    ))
                                })
                        }
                    }
            }
            CheckedLoadEqualityEvidence::SameCheckedCallEvent(evidence) => {
                let (CheckedLoadOperand::Read(left), CheckedLoadOperand::Read(right)) =
                    (&self.left, &self.right)
                else {
                    return false;
                };
                let (left_point, left_pointer, left_kind) = left.written_read_parts();
                let (right_point, right_pointer, right_kind) = right.written_read_parts();
                left_pointer == right_pointer
                    && left_kind == right_kind
                    && left_pointer == &evidence.pointer
                    && call_events.contains(&evidence.event)
                    && call_havoc_version(left_point, left_pointer, left_kind).as_ref()
                        == Some(&evidence.left)
                    && call_havoc_version(right_point, right_pointer, right_kind).as_ref()
                        == Some(&evidence.right)
                    && call_events.contains_view(&evidence.event, &evidence.left)
                    && call_events.contains_view(&evidence.event, &evidence.right)
            }
        }
    }

    #[cfg(test)]
    pub(super) fn is_same_checked_call_event_for_test(&self) -> bool {
        matches!(
            self.evidence,
            CheckedLoadEqualityEvidence::SameCheckedCallEvent(_)
        )
    }

    #[cfg(test)]
    pub(super) fn checks_retargeted_for_test(
        &self,
        left: OldMachineTerm,
        right: OldMachineTerm,
        assumptions: &PureFactContext,
        call_events: &crate::kernel::proof::CheckedCallEvents,
    ) -> bool {
        let mut retargeted = self.clone();
        let (Some(left), Some(right)) = (
            CheckedLoadOperand::from_word(&left),
            CheckedLoadOperand::from_word(&right),
        ) else {
            return false;
        };
        retargeted.left = left;
        retargeted.right = right;
        retargeted.checks_with_call_events(assumptions, call_events)
    }
}

/// Check one selected atomic load equality and retain its typed witness in
/// the active checked consumer, when there is one.
fn checked_selected_load_equality(left: WrittenMachineRead, right: WrittenMachineRead) -> bool {
    let Some(equality) = CheckedLoadEquality::new(left, right, true) else {
        return false;
    };
    retain_checked_load_equality(equality);
    true
}

#[cfg(test)]
pub(crate) fn checked_atomic_load_equality(left: &OldMachineTerm, right: &OldMachineTerm) -> bool {
    let (Ok(left), Ok(right)) = (
        WrittenMachineRead::from_word(left.clone()),
        WrittenMachineRead::from_word(right.clone()),
    ) else {
        return false;
    };
    checked_selected_load_equality(left, right)
}

/// The recorded-edge subset used by broad fact matching. Canonicalizing an
/// arbitrary failed term pair here would turn a local lookup back into
/// speculative whole-term work; origin matching owns that rule separately.
pub(crate) fn checked_recorded_atomic_load_equality(
    left: WrittenMachineRead,
    right: WrittenMachineRead,
) -> bool {
    let Some(equality) = CheckedLoadEquality::new(left, right, false) else {
        return false;
    };
    retain_checked_load_equality(equality);
    true
}

/// Select a finite equality witness for two loads at the states where the
/// execution first observed them. This is the evidence-producing replacement
/// for the former recursive origin fallback in `memory_loads_proven_equal`.
#[cfg(test)]
pub(crate) fn checked_origin_load_equality(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    checked_origin_load_equality_views(left.into(), right.into(), assumptions)
}

pub(in crate::kernel) fn checked_origin_load_equality_views(
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let (Some(left), Some(right)) = (
        CheckedLoadOperand::from_view(left),
        CheckedLoadOperand::from_view(right),
    ) else {
        return false;
    };
    checked_origin_load_operands_equal(&left, &right, assumptions)
}

pub(in crate::kernel) fn checked_origin_read_equality(
    left: &WrittenMachineRead,
    right: &WrittenMachineRead,
    assumptions: &PureFactContext,
) -> bool {
    checked_origin_load_operands_equal(
        &CheckedLoadOperand::Read(left.clone()),
        &CheckedLoadOperand::Read(right.clone()),
        assumptions,
    )
}

fn checked_origin_load_operands_equal(
    left: &CheckedLoadOperand,
    right: &CheckedLoadOperand,
    assumptions: &PureFactContext,
) -> bool {
    let Some(_query) = CheckedOriginLoadEqualityGuard::enter(left, right) else {
        return false;
    };
    // Equal names are definitionally one state. Address congruence at
    // that state does not require connecting first-observed origins,
    // which may belong to disconnected execution arms.
    let named_endpoints = OriginLoadEndpoint::for_named_term(left)
        .zip(OriginLoadEndpoint::for_named_term(right))
        .filter(|(left, right)| {
            left.memory() == right.memory() && left.pointer.base != right.pointer.base
        });
    let named_program_point = named_endpoints.is_some();
    let Some((left_endpoint, right_endpoint)) = named_endpoints.or_else(|| {
        OriginLoadEndpoint::for_observed_term(left)
            .zip(OriginLoadEndpoint::for_observed_term(right))
    }) else {
        return false;
    };
    if left_endpoint.kind != right_endpoint.kind {
        return false;
    }
    if left_endpoint.pointer.base != right_endpoint.pointer.base {
        if left.observation().is_some_and(|read| read.bytes == 4)
            && right.observation().is_some_and(|read| read.bytes == 4)
        {
            for (first, second) in [
                (&left_endpoint.pointer, &right_endpoint.pointer),
                (&right_endpoint.pointer, &left_endpoint.pointer),
            ] {
                let alias = Proposition::condition_is(
                    StoredConditionTerm::address_equal(first, second),
                    true,
                );
                let alias_path = if assumptions.proves_exact(&alias) {
                    None
                } else {
                    if first != &left_endpoint.pointer {
                        continue;
                    }
                    let Some(path) = selected_pointer_alias_path(first, second, assumptions) else {
                        continue;
                    };
                    Some(path)
                };
                {
                    let retained_states = if left_endpoint.memory() == right_endpoint.memory() {
                        None
                    } else {
                        let mut selected = None;
                        for pointer in [&left_endpoint.pointer, &right_endpoint.pointer] {
                            let first = CheckedLoadOperand::Read(left_endpoint.read_at(pointer));
                            let second = CheckedLoadOperand::Read(right_endpoint.read_at(pointer));
                            let capture = CheckedLoadEqualityCapture::start_with_call_events(
                                &active_checked_call_events(),
                            );
                            let equal =
                                checked_origin_load_operands_equal(&first, &second, assumptions);
                            let mut evidence = capture.finish();
                            if equal && evidence.len() == 1 {
                                selected = evidence.pop().map(Box::new);
                                break;
                            }
                        }
                        let Some(selected) = selected else {
                            continue;
                        };
                        Some(selected)
                    };
                    retain_checked_load_equality(CheckedLoadEquality {
                        left: left.clone(),
                        right: right.clone(),
                        evidence: CheckedLoadEqualityEvidence::OriginAliasedState {
                            left: left_endpoint.clone(),
                            right: right_endpoint.clone(),
                            alias: Box::new(alias),
                            alias_path,
                            retained_states,
                            named_program_point,
                        },
                    });
                    return true;
                }
            }
        }
        return false;
    }
    // The arms below compare the two origin states' cell maps, and a cell
    // map does not record the stores it dropped. Ask the history about the
    // endpoints this comparison is about to take as equal.
    if left_endpoint.pointer == right_endpoint.pointer
        && crate::kernel::reasoning::loads_lack_recorded_equality(
            &left_endpoint.point,
            &right_endpoint.point,
            &left_endpoint.pointer,
            left_endpoint.kind,
        )
    {
        return false;
    }

    let direct = assumptions
        .pointer_offset_congruence_evidence(
            &left_endpoint.pointer.offset,
            &right_endpoint.pointer.offset,
        )
        .filter(|_| {
            memories_match_for_pointer_load(
                &left_endpoint.memory(),
                &right_endpoint.memory(),
                &left_endpoint.pointer,
            )
        })
        .map(|offset| CheckedLoadEqualityEvidence::OriginDirectState {
            left: left_endpoint.clone(),
            right: right_endpoint.clone(),
            offset,
        });

    let dag = direct.is_none().then(|| {
        if left_endpoint.pointer != right_endpoint.pointer {
            return None;
        }
        let previous = EXPLICIT_DAG_CHECK.with(|flag| flag.replace(true));
        let evidence = with_extended_dag_bridging(|| {
            let left = left_endpoint.read_at(&left_endpoint.pointer);
            let right = right_endpoint.read_at(&right_endpoint.pointer);
            atomic_memory_load_equality_parts(left.written_read_parts(), right.written_read_parts())
                .filter(AtomicMemoryLoadEqualityEvidence::is_fully_typed)
        });
        EXPLICIT_DAG_CHECK.with(|flag| flag.set(previous));
        evidence.map(|equality| CheckedLoadEqualityEvidence::OriginMemoryDag {
            left: left_endpoint.clone(),
            right: right_endpoint.clone(),
            equality,
        })
    });

    let Some(evidence) = direct.or_else(|| dag.flatten()) else {
        return false;
    };
    retain_checked_load_equality(CheckedLoadEquality {
        left: left.clone(),
        right: right.clone(),
        evidence,
    });
    true
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AddressOffsetEqualityEvidence {
    Exact,
    Add {
        first: Box<AddressOffsetEqualityEvidence>,
        second: Box<AddressOffsetEqualityEvidence>,
        swapped: bool,
    },
    Int32Scaled {
        byte_width: i64,
        values: AtomicMemoryLoadEqualityEvidence,
    },
}

/// Borrow already-selected read coordinates. An unselected shared
/// descriptor still uses the compatibility selection at this boundary.
fn with_atomic_read_parts<T>(
    operand: crate::kernel::MachineOperandView<'_>,
    inspect: impl FnOnce((&ProgramPoint, &Address, LoadKind)) -> T,
) -> Option<T> {
    use crate::kernel::{KernelTermNode, MachineOperandView};
    if operand.held_read_identity().is_some()
        && let Some(parts) = operand.written_read_parts()
        && parts.0.read_version_id().is_some()
    {
        return Some(inspect(parts));
    }
    match operand {
        MachineOperandView::Old(_) => return operand.read_point().map(inspect),
        MachineOperandView::Shared(root)
            if matches!(root.node(), KernelTermNode::MemoryLoad { .. })
                && let Some(parts) = root.borrowed_read_descriptor()
                && parts.0.read_version_id().is_some() =>
        {
            return Some(inspect(parts));
        }
        _ => {}
    }
    let source = operand.read_source()?;
    MachineOperandView::Old(&source).read_point().map(inspect)
}

pub(super) fn address_offset_equality_evidence(
    left: &AddressOffset,
    right: &AddressOffset,
) -> Option<AddressOffsetEqualityEvidence> {
    if left == right {
        return Some(AddressOffsetEqualityEvidence::Exact);
    }
    match (left.view(), right.view()) {
        (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) => {
            if let Some((first, second)) = address_offset_equality_evidence(left_a, right_a)
                .zip(address_offset_equality_evidence(left_b, right_b))
            {
                return Some(AddressOffsetEqualityEvidence::Add {
                    first: Box::new(first),
                    second: Box::new(second),
                    swapped: false,
                });
            }
            let (first, second) = address_offset_equality_evidence(left_a, right_b)
                .zip(address_offset_equality_evidence(left_b, right_a))?;
            Some(AddressOffsetEqualityEvidence::Add {
                first: Box::new(first),
                second: Box::new(second),
                swapped: true,
            })
        }
        (
            OffsetView::Int32Scaled {
                index: left,
                byte_width: left_width,
            },
            OffsetView::Int32Scaled {
                index: right,
                byte_width: right_width,
            },
        ) if left_width == right_width => {
            let values = with_atomic_read_parts(left.operand_view(), |left| {
                with_atomic_read_parts(right.operand_view(), |right| {
                    atomic_memory_load_equality_parts(left, right)
                })
                .flatten()
            })
            .flatten()?;
            values
                .is_fully_typed()
                .then_some(AddressOffsetEqualityEvidence::Int32Scaled {
                    byte_width: left_width,
                    values,
                })
        }
        _ => None,
    }
}

impl AddressOffsetEqualityEvidence {
    pub(super) fn checks(&self, left: &AddressOffset, right: &AddressOffset) -> bool {
        match self {
            Self::Exact => left == right,
            Self::Add {
                first,
                second,
                swapped,
            } => {
                let (OffsetView::Add(left_a, left_b), OffsetView::Add(right_a, right_b)) =
                    (left.view(), right.view())
                else {
                    return false;
                };
                let (right_first, right_second) = if *swapped {
                    (right_b, right_a)
                } else {
                    (right_a, right_b)
                };
                first.checks(left_a, right_first) && second.checks(left_b, right_second)
            }
            Self::Int32Scaled { byte_width, values } => {
                let (
                    OffsetView::Int32Scaled {
                        index: left,
                        byte_width: left_width,
                    },
                    OffsetView::Int32Scaled {
                        index: right,
                        byte_width: right_width,
                    },
                ) = (left.view(), right.view())
                else {
                    return false;
                };
                if left_width != *byte_width || right_width != *byte_width {
                    return false;
                }
                with_atomic_read_parts(left.operand_view(), |left| {
                    with_atomic_read_parts(right.operand_view(), |right| {
                        values.checks_read_parts(left, right)
                    })
                    .unwrap_or(false)
                })
                .unwrap_or(false)
            }
        }
    }
}

impl AtomicMemoryLoadEqualityEvidence {
    /// Whether checked consumers accept this evidence: one state or one
    /// version of the cell, not a value comparison.
    pub(super) fn is_fully_typed(&self) -> bool {
        !matches!(self, Self::ShownValue)
    }

    /// Repeat the touch-index lookups the evidence was built from.
    pub(super) fn checks(&self, proposition: &Proposition) -> bool {
        // Both equality widths, because what this evidence proves is
        // width-independent: that the two reads see one version of the cell
        // at one address. How many bytes each read takes comes from the load
        // registry on both the construction and the checking side, not from
        // the goal's carrier.
        let Some(operands) = memory_dag_equality_operands(proposition) else {
            return false;
        };
        if let Some([left, right]) = borrowed_atomic_read_pair(operands) {
            return self.checks_read_parts(left, right);
        }
        let [left, right] =
            operands.map(crate::kernel::MachineOperandView::written_predicate_operand);
        let [Some(left), Some(right)] = [left.as_ref(), right.as_ref()]
            .map(|word| crate::kernel::MachineOperandView::Old(word).read_point())
        else {
            return false;
        };
        self.checks_read_parts(left, right)
    }

    fn checks_read_parts(
        &self,
        (left_point, left_pointer, left_kind): (&ProgramPoint, &Address, LoadKind),
        (right_point, right_pointer, right_kind): (&ProgramPoint, &Address, LoadKind),
    ) -> bool {
        left_pointer == right_pointer
            && left_kind == right_kind
            && match self {
                Self::SameState => left_point.seen_memory() == right_point.seen_memory(),
                Self::SameVersion(id) => {
                    read_cell_version(left_point, left_pointer, left_kind) == Some(*id)
                        && read_cell_version(right_point, right_pointer, right_kind) == Some(*id)
                }
                Self::VersionIsState { swapped: false } => {
                    version_is_state(left_point, right_point, left_pointer, left_kind)
                }
                Self::VersionIsState { swapped: true } => {
                    version_is_state(right_point, left_point, right_pointer, right_kind)
                }
                Self::ShownValue => false,
            }
    }
}

fn memory_dag_equality_operands(proposition: &Proposition) -> Option<[MachineOperandView<'_>; 2]> {
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    let (
        MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64,
        CompareRelation::Equal,
        operands,
    ) = condition.producer_view().comparison()?
    else {
        return None;
    };
    Some(operands)
}

/// Reuse the predicate's exact root as the memo key only when both operands
/// lend named reads. Hashing the legacy predicate would first construct its
/// native load operands, even on a memo hit.
pub(super) fn borrowed_memory_dag_goal_root(
    proposition: &Proposition,
) -> Option<&crate::kernel::KernelTerm> {
    borrowed_atomic_read_pair(memory_dag_equality_operands(proposition)?)?;
    let Proposition::ConditionIs(condition, true) = proposition else {
        return None;
    };
    condition.root()
}

/// A missing outer result means the operands still need their written
/// compatibility form. A missing inner result means the touch index found
/// no evidence for this pair of already-selected reads.
pub(super) fn borrowed_memory_dag_evidence(
    proposition: &Proposition,
) -> Option<Option<AtomicMemoryLoadEqualityEvidence>> {
    let [left, right] = borrowed_atomic_read_pair(memory_dag_equality_operands(proposition)?)?;
    Some(atomic_memory_load_equality_parts(left, right))
}

/// Whether the version the index names for a read at `point` is the state
/// `other` reads: then nothing changed the cell between that state and the
/// read.
fn version_is_state(
    point: &ProgramPoint,
    other: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
    point
        .unchanged_since(pointer, bytes)
        .is_some_and(|version| version.seen_memory() == other.seen_memory())
}

/// The recorded change of the cell a read of `kind` at `pointer` sees: the
/// touch index's version at the read's own point.
fn read_cell_version(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<crate::kernel::program_point::ProgramPointId> {
    crate::instrumentation::record_deterministic_work(1);
    let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
    point.unchanged_since(pointer, bytes)?.id()
}

// The extended DAG bridging (crossing block-declaration and cell-forgetting
// edges, range-certificate store hops, stored-value pinning, and the
// order-path load matching in assumptions.rs) runs ONLY inside the loadable
// prover. Everywhere else — execution pruning, load canonicalization, solve
// planning — behavior must stay byte-identical to the pre-arc path, because
// certified forms and case-split structure check against it. The flag
// is scoped, not global, so generation and check of the same query always
// agree.
thread_local! {
    static EXTENDED_DAG_BRIDGING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static EXPLICIT_DAG_CHECK: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

pub(super) fn extended_dag_bridging_active() -> bool {
    EXTENDED_DAG_BRIDGING.with(std::cell::Cell::get)
}

/// True while explicit certificate validation widens the DAG walk (see
/// `explicit_atomic_equality_from_memory_derivations`); resolution answers
/// computed in that mode must not be shared with the planner-facing arms.
pub(super) fn explicit_dag_check_active() -> bool {
    EXPLICIT_DAG_CHECK.with(std::cell::Cell::get)
}

struct ExplicitReadScope(bool);
impl Drop for ExplicitReadScope {
    fn drop(&mut self) {
        EXPLICIT_DAG_CHECK.with(|flag| flag.set(self.0));
    }
}

/// Runs `body` with the extended DAG bridging enabled (see above).
pub(super) fn with_extended_dag_bridging<T>(body: impl FnOnce() -> T) -> T {
    let previous = EXTENDED_DAG_BRIDGING.with(|flag| flag.replace(true));
    let result = body();
    EXTENDED_DAG_BRIDGING.with(|flag| flag.set(previous));
    result
}

pub(in crate::kernel) fn forward_range_offset_from_pointer(
    range: &MemoryRange,
    pointer: &Address,
) -> Option<SharedMachineIntegerTerm> {
    if range.base.base != pointer.base {
        return None;
    }
    let OffsetView::Add(left, right) = range.base.offset.view() else {
        return None;
    };
    if pointer.offset == *left {
        shared_element_index_from_offset(right, range.element_width())
    } else if pointer.offset == *right {
        shared_element_index_from_offset(left, range.element_width())
    } else {
        None
    }
}

/// The whole-element index of `pointer` in a range based at `base` whose
/// elements are `element_width` bytes wide.
///
/// Two units meet here and are easy to confuse: the byte distance this
/// computes between two addresses, and the element counts a range's bounds
/// are written in. Dividing the bytes by anything but the range's own
/// element width answers in a unit the bounds are not written in, so a
/// `uint8` range's bounds would be read as `int32` indices and a pointer
/// range's element one would be its own byte four.
///
/// An address part-way into an element has no element index at all. Byte four
/// of an eight-byte element is *inside* element zero, not element one, and a
/// caller asking "is this outside the range" must not be handed "element one"
/// for it. `None` is the honest answer, and it declines the ladder.
pub(in crate::kernel) fn direct_constant_element_index(
    pointer: &Address,
    base: &Address,
    element_width: u32,
) -> Option<i64> {
    let element_width = i64::from(element_width);
    if element_width <= 0 {
        return None;
    }
    let bytes = crate::kernel::assumptions::signed_index_constant(
        shared_pointer_byte_offset_from_base(pointer, base)?.operand_view(),
    )?;
    (bytes % element_width == 0).then_some(bytes / element_width)
}

/// How many of a range's elements a `bytes`-wide access covers, rounded up: an
/// access is only outside the range when *every* element it touches is.
pub(in crate::kernel) fn access_element_span(bytes: u32, element_width: u32) -> Option<i64> {
    (element_width > 0).then(|| i64::from(bytes.div_ceil(element_width).max(1)))
}

// Probe the original indexed spelling as well as one exact concrete alias.
// Aliases only choose buckets; retained membership still authenticates the
// original address and every byte of the access.
fn separation_index_blocks(pointer: &Address, assumptions: &PureFactContext) -> Vec<AddressBase> {
    let mut blocks = vec![pointer.base.clone()];
    if let Some(alias) = assumptions.exact_pointer_aliases(pointer).find(|alias| {
        !matches!(
            alias.base,
            AddressBase::Symbolic(_) | AddressBase::FunctionSymbolic(_)
        )
    }) && alias.base != pointer.base
    {
        blocks.push(alias.base.clone());
    }
    blocks
}

/// Whether the `bytes` bytes at `pointer` can be shown to miss every byte of
/// `range`.
///
/// `bytes` is the access width, and it is not decoration: a range is a byte
/// footprint, and an access wider than one element reaches past the element
/// its address names. Each route below therefore has to clear the whole
/// access, not just its first byte.
pub(in crate::kernel) fn typed_range_disjoint_from_pointer_evidence(
    range: &MemoryRange,
    pointer: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> Option<RangeDisjointFromPointerEvidence> {
    let (start, end) = range.retained_bounds();
    if start == end {
        crate::instrumentation::record_deterministic_work(1);
        return Some(RangeDisjointFromPointerEvidence::Empty);
    }
    if range.base.blocks_proven_distinct(pointer) {
        return Some(RangeDisjointFromPointerEvidence::DistinctBlocks);
    }
    // The checked borrowed descriptor and backing owner are indexed by the
    // two selected addresses. Retain their complete bounds, just as the
    // single-store frame does, before considering ambient separation facts.
    if let Some((resources, range_member, access_member)) = assumptions
        .borrow_partition_separated_members(
            range.base(),
            pointer,
            |member| {
                crate::kernel::assumptions::memory_range_shallowly_contained_with_facts(
                    range,
                    member,
                    assumptions,
                )
            },
            |member| {
                AccessInRangeEvidence::for_access(pointer, bytes, member, assumptions).is_some()
            },
        )
        && !assumptions.memory_ranges_overlap_after_base_equality(range_member, access_member)
    {
        let membership =
            AccessInRangeEvidence::for_access(pointer, bytes, access_member, assumptions)?;
        crate::kernel::record_implicit_consulted_premises(
            assumptions,
            &Proposition::ResourceComposition(resources.clone()),
        );
        return Some(RangeDisjointFromPointerEvidence::BorrowPartition(Box::new(
            BorrowPartitionRangeEvidence {
                resources: resources.clone(),
                range_member: range_member.clone(),
                access_member: access_member.clone(),
                membership,
            },
        )));
    }
    let range_blocks = separation_index_blocks(range.base(), assumptions);
    let access_blocks = separation_index_blocks(pointer, assumptions);
    for (fact, left, right) in range_blocks.iter().flat_map(|range_block| {
        access_blocks.iter().flat_map(move |access_block| {
            assumptions.memory_separation_candidates(range_block, access_block)
        })
    }) {
        if fact.memory_separation().is_none()
            || assumptions.memory_ranges_overlap_after_base_equality(left, right)
        {
            continue;
        }
        crate::instrumentation::record_deterministic_work(1);
        for (range_member, access_member) in [(left, right), (right, left)] {
            if !crate::kernel::assumptions::memory_range_shallowly_contained_with_facts(
                range,
                range_member,
                assumptions,
            ) {
                continue;
            }
            let Some(membership) =
                AccessInRangeEvidence::for_access(pointer, bytes, access_member, assumptions)
            else {
                continue;
            };
            crate::kernel::record_implicit_consulted_premises(assumptions, fact);
            return Some(RangeDisjointFromPointerEvidence::ExactSeparationFact(
                Box::new(SeparatedRangeEvidence {
                    fact: fact.clone(),
                    range_member: range_member.clone(),
                    access_member: access_member.clone(),
                    membership,
                }),
            ));
        }
    }
    // Native footprints need native separation evidence, never a signed
    // forward-offset certificate. Distinct blocks and exact facts above
    // already retain their complete typed spans.
    if range.has_wide_bounds() {
        return None;
    }
    let element_width = range.element_width();
    if let (Some(index), Some(span), Some(start), Some(end)) = (
        direct_constant_element_index(pointer, range.base(), element_width),
        access_element_span(bytes, element_width),
        range.signed_constant_start(),
        range.signed_constant_end(),
    ) && (index.checked_add(span).is_some_and(|last| last <= start) || end <= index)
    {
        return Some(RangeDisjointFromPointerEvidence::DirectConstantOutside {
            index,
            bytes,
            start,
            end,
        });
    }
    // The forward-offset route proves the range begins strictly after this
    // address, which is a gap of one element. That clears an access only as
    // wide as an element; anything wider reaches into the range's first one.
    if bytes > element_width {
        return None;
    }
    let offset = forward_range_offset_from_pointer(range, pointer)?;
    let range_start = crate::kernel::assumptions::index_binary(
        MachineBinaryOp::Add,
        offset.operand_view(),
        range.start_operand(),
    );
    let positive = PositiveTermEvidence::for_view(range_start.operand_view(), assumptions)?;
    Some(RangeDisjointFromPointerEvidence::ForwardOffset { offset, positive })
}

/// Shared cheap byte-separation rule for cache retention and read-over-store.
/// Numeric address geometry is consulted before separation authority: a known
/// partial overlap invalidates an old partition just as an equal base does.
/// Stated authority is indexed by the two anchors, not their shared C block.
pub(in crate::kernel) fn indexed_store_byte_separation_evidence(
    write: &Address,
    write_bytes: u32,
    pointer: &Address,
    load_bytes: u32,
    assumptions: &PureFactContext,
) -> Option<MemoryDagHopJustification> {
    use crate::kernel::reasoning::AccessByteOverlap;
    let numeric = assumptions.numeric_access_byte_overlap(write, write_bytes, pointer, load_bytes);
    match numeric {
        Some(AccessByteOverlap::Overlaps) => return None,
        Some(AccessByteOverlap::Separate) => {
            return Some(MemoryDagHopJustification::StoreAddressByteSeparation);
        }
        _ => {}
    }
    if write.base == pointer.base
        && crate::kernel::reasoning::exact_access_byte_overlap(
            write,
            write_bytes,
            pointer,
            load_bytes,
        ) == Some(AccessByteOverlap::Separate)
    {
        return Some(MemoryDagHopJustification::StoreAddressByteSeparation);
    }
    if assumptions.pointers_proven_equal_ignoring_memory_separation(write, pointer) {
        return None;
    }
    let check_stated = |proposition: &Proposition| {
        crate::instrumentation::record_deterministic_work(1);
        let (left, right) = proposition.memory_separation()?;
        let (orientation, write_membership, load_membership) = if let (Some(w), Some(r)) = (
            AccessInRangeEvidence::for_access(write, write_bytes, left, assumptions),
            AccessInRangeEvidence::for_access(pointer, load_bytes, right, assumptions),
        ) {
            (StoreSeparatedRangeOrientation::WriteLeftLoadRight, w, r)
        } else if let (Some(w), Some(r)) = (
            AccessInRangeEvidence::for_access(write, write_bytes, right, assumptions),
            AccessInRangeEvidence::for_access(pointer, load_bytes, left, assumptions),
        ) {
            (StoreSeparatedRangeOrientation::WriteRightLoadLeft, w, r)
        } else {
            return None;
        };
        if assumptions.memory_ranges_overlap_after_base_equality(left, right) {
            return None;
        }
        crate::kernel::record_implicit_consulted_premises(assumptions, proposition);
        Some(MemoryDagHopJustification::StoreSeparatedRanges {
            authority: StoreSeparatedRangesAuthority::ExactProposition(proposition.clone()),
            left: left.clone(),
            right: right.clone(),
            orientation,
            write_membership,
            load_membership,
        })
    };
    assumptions
        .anchored_memory_separation_candidates(write, pointer)
        .find_map(check_stated)
        .or_else(|| {
            assumptions
                .separated_address_classes
                .candidates(write, pointer, &assumptions.equality_graph)
                .iter()
                .find_map(check_stated)
        })
        .or_else(|| {
            owned_composition_store_separated_evidence_impl(
                write,
                write_bytes,
                pointer,
                load_bytes.into(),
                assumptions,
                true,
            )
        })
}

pub(in crate::kernel) fn typed_store_separated_ranges_evidence(
    write: &Address,
    write_bytes: impl Into<crate::kernel::AccessExtent>,
    pointer: &Address,
    load_bytes: impl Into<crate::kernel::AccessExtent>,
    assumptions: &PureFactContext,
) -> Option<MemoryDagHopJustification> {
    let (write_bytes, load_bytes) = (write_bytes.into(), load_bytes.into());
    if crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
        write,
        pointer,
        assumptions,
    ) {
        return None;
    }
    // A single stated equality can give an opaque read the spelling used by
    // the range index. Membership retains and checks that equality; this
    // lookup grants neither a separation nor memory access on its own.
    let resolved_write = assumptions
        .exact_pointer_aliases(write)
        .find(|alias| {
            !matches!(
                alias.base,
                AddressBase::Symbolic(_) | AddressBase::FunctionSymbolic(_)
            )
        })
        .unwrap_or(write);
    let resolved_load = assumptions
        .exact_pointer_aliases(pointer)
        .find(|alias| {
            !matches!(
                alias.base,
                AddressBase::Symbolic(_) | AddressBase::FunctionSymbolic(_)
            )
        })
        .unwrap_or(pointer);
    let stated = assumptions
        .memory_separation_candidates(&resolved_write.base, &resolved_load.base)
        .find_map(|(proposition, left, right)| {
            proposition.memory_separation()?;
            let (orientation, write_membership, load_membership) =
                if let (Some(write_membership), Some(load_membership)) = (
                    AccessInRangeEvidence::for_access(write, write_bytes, left, assumptions),
                    AccessInRangeEvidence::for_access(pointer, load_bytes, right, assumptions),
                ) {
                    (
                        StoreSeparatedRangeOrientation::WriteLeftLoadRight,
                        write_membership,
                        load_membership,
                    )
                } else if let (Some(write_membership), Some(load_membership)) = (
                    AccessInRangeEvidence::for_access(write, write_bytes, right, assumptions),
                    AccessInRangeEvidence::for_access(pointer, load_bytes, left, assumptions),
                ) {
                    (
                        StoreSeparatedRangeOrientation::WriteRightLoadLeft,
                        write_membership,
                        load_membership,
                    )
                } else {
                    return None;
                };
            if assumptions.memory_ranges_overlap_after_base_equality(left, right) {
                return None;
            }
            crate::kernel::record_implicit_consulted_premises(assumptions, proposition);
            Some(MemoryDagHopJustification::StoreSeparatedRanges {
                authority: StoreSeparatedRangesAuthority::ExactProposition(proposition.clone()),
                left: left.clone(),
                right: right.clone(),
                orientation,
                write_membership,
                load_membership,
            })
        });
    if stated.is_some() {
        return stated;
    }
    // A checked borrowed projection remains separate from current ownership.
    // Query only address-keyed exposed members; no recursive expansion or
    // pairwise separation facts are constructed.
    if let Some((resources, left, right)) = assumptions.borrow_partition_separated_members(
        resolved_write,
        resolved_load,
        |range| AccessInRangeEvidence::for_access(write, write_bytes, range, assumptions).is_some(),
        |range| {
            AccessInRangeEvidence::for_access(pointer, load_bytes, range, assumptions).is_some()
        },
    ) {
        let write_membership =
            AccessInRangeEvidence::for_access(write, write_bytes, left, assumptions)?;
        let load_membership =
            AccessInRangeEvidence::for_access(pointer, load_bytes, right, assumptions)?;
        return Some(MemoryDagHopJustification::StoreSeparatedRanges {
            authority: StoreSeparatedRangesAuthority::BorrowPartition(resources.clone()),
            left: left.clone(),
            right: right.clone(),
            orientation: StoreSeparatedRangeOrientation::WriteLeftLoadRight,
            write_membership,
            load_membership,
        });
    }
    // The composition law asked on demand: an owned member holding the
    // written address and a different one holding the read.
    let (resources, left, right) = assumptions.composition_separated_members(
        write,
        pointer,
        |range| AccessInRangeEvidence::for_access(write, write_bytes, range, assumptions).is_some(),
        |range| {
            AccessInRangeEvidence::for_access(pointer, load_bytes, range, assumptions).is_some()
        },
        |left, right| !assumptions.memory_ranges_overlap_after_base_equality(left, right),
    )?;
    let write_membership =
        AccessInRangeEvidence::for_access(write, write_bytes, left, assumptions)?;
    let load_membership =
        AccessInRangeEvidence::for_access(pointer, load_bytes, right, assumptions)?;
    crate::kernel::record_implicit_consulted_premises(
        assumptions,
        &Proposition::ResourceComposition(resources.clone()),
    );
    Some(MemoryDagHopJustification::StoreSeparatedRanges {
        authority: StoreSeparatedRangesAuthority::ResourceComposition(resources.clone()),
        left: left.clone(),
        right: right.clone(),
        orientation: StoreSeparatedRangeOrientation::WriteLeftLoadRight,
        write_membership,
        load_membership,
    })
}

/// Whether one separating resource composition in the context tells a store
/// apart from a load, and the evidence that says so.
///
/// **The rule.** A store is separate from a load when some valid composition
/// in the context owns both addresses through *different* members. Two owned
/// memory facts of one composition hold disjoint bytes — that is the
/// partition invariant, enforced at every insertion by
/// `MemoryResourceAlgebra::pair_validity_error`, whose
/// `OverlappingOwnedMemoryResources` is the error a context violating it
/// raises, and stated as a law by `observable_facts_assuming_valid`: "two
/// owned members are pairwise separate". `owns value[0..1]` beside
/// `owns Cell(result)` is the shape that needs it: `value` is an
/// `ExternalArgument` address and `result` is a pointer a callback returned,
/// so `proven_distinct` separates them from nothing and no offset relates
/// them. Ownership is the only thing that does.
///
/// **Why a composition fact survives the step it is used across.** What the
/// two members yield is a claim about *addresses*, and an address is a value.
/// The ranges are spelled with pointer terms whose loads carry their own
/// state, so each denotes one fixed address however far the proof has
/// moved on; a store cannot move the bytes a range named, and consuming,
/// transferring or freeing a resource does not make two address ranges that
/// were disjoint coincide. The composition is therefore not being read as a
/// statement about the state at the point of use — which is the reading that
/// would need the resource to still be held — but as a statement about two
/// addresses, which is as true afterwards as it was when it was recorded.
///
/// **Where it may be spent.** Only on the fact-consulting route, exactly
/// where a typed `separate(..)` is spent today: composition facts are path
/// facts, and the two naming walks must not read one, because their answers
/// are embedded in a term's name and memoized across every path that reaches
/// the same interned state. Both walks pass `PureFactContext::new()`
/// (`resource_tracker::cell_source_for_naming` and the block-version walk in
/// `resource_tracker::mod`), so an empty composition set is what this
/// function is handed there and it can decide nothing; on the querying route
/// the answer is re-derived per query and keyed by the context
/// (`resolution_query_memo_id`), never stored on an interned edge.
///
/// **Cost.** Exact bases and their indexed one-hop aliases are tried first,
/// followed by the existing interior block-bucket lookup. There is no expansion:
/// a composite that is still folded simply does not answer. This runs as the
/// last disjunct of a load-framing ladder, after every cheaper check has failed.
pub(in crate::kernel) fn owned_composition_store_separated_evidence(
    write: &Address,
    write_bytes: u32,
    pointer: &Address,
    load_bytes: impl Into<crate::kernel::AccessExtent>,
    assumptions: &PureFactContext,
) -> Option<MemoryDagHopJustification> {
    owned_composition_store_separated_evidence_impl(
        write,
        write_bytes,
        pointer,
        load_bytes.into(),
        assumptions,
        false,
    )
}

#[cfg(test)]
thread_local! {
    static COMPOSITION_STORE_ALIAS_QUERIES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn count_composition_store_alias_queries<R>(
    operation: impl FnOnce() -> R,
) -> (R, usize) {
    let before = COMPOSITION_STORE_ALIAS_QUERIES.with(std::cell::Cell::get);
    let result = operation();
    let after = COMPOSITION_STORE_ALIAS_QUERIES.with(std::cell::Cell::get);
    (result, after - before)
}

fn owned_composition_store_separated_evidence_impl(
    write: &Address,
    write_bytes: u32,
    pointer: &Address,
    load_bytes: crate::kernel::AccessExtent,
    assumptions: &PureFactContext,
    indexed_only: bool,
) -> Option<MemoryDagHopJustification> {
    let same_pointer = || {
        #[cfg(test)]
        COMPOSITION_STORE_ALIAS_QUERIES.with(|count| count.set(count.get() + 1));
        crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
            write,
            pointer,
            assumptions,
        )
    };
    if assumptions.resource_compositions.is_empty() {
        return None;
    }
    let alias_equal = std::cell::OnceCell::new();
    crate::instrumentation::measure_operation(
        "kernel",
        "general pointer distinctness",
        "composition-owned store separation",
        || {
            let write_bases = store_member_probe_bases(write, assumptions);
            let load_bases = store_member_probe_bases(pointer, assumptions);
            let compositions: Box<dyn Iterator<Item = &ResourceContext>> =
                match assumptions.store_owners() {
                    Some(owners) => Box::new(owners.iter()),
                    // Only a composition listed under a key of both objects'
                    // members can hold the pair (`CompositionMemberIndex`).
                    None => Box::new(
                        assumptions
                            .composition_members
                            .listed_under(
                                write_bases.iter().chain(&load_bases),
                                [&write.base, &pointer.base]
                                    .into_iter()
                                    .filter(|_| !indexed_only),
                            )
                            .into_iter(),
                    ),
                };
            compositions.into_iter().find_map(|resources| {
                crate::instrumentation::record_deterministic_work(1);
                if !resources.has_multiple_owned_memory_members() {
                    return None;
                }
                let member = |pointer: &Address, bases: &[Address]| {
                    bases
                        .iter()
                        .find_map(|candidate| {
                            resources.owned_memory_members_with_base(candidate).find(
                                |(_, range)| {
                                    PointerInRangeEvidence::for_pointer(pointer, range, assumptions)
                                        .is_some()
                                },
                            )
                        })
                        .or_else(|| {
                            (!indexed_only)
                                .then(|| resources.owned_memory_member_containing_pointer(pointer))
                                .flatten()
                        })
                };
                let (write_entry, left) = member(write, &write_bases)?;
                let (load_entry, right) = member(pointer, &load_bases)?;
                if write_entry == load_entry {
                    return None;
                }
                let (left, right) = (left.clone(), right.clone());
                let write_membership =
                    AccessInRangeEvidence::for_access(write, write_bytes, &left, assumptions)?;
                let load_membership =
                    AccessInRangeEvidence::for_access(pointer, load_bytes, &right, assumptions)?;
                // Only a viable pair needs the alias veto. Reuse that one
                // answer if another composition supplies the same question.
                if *alias_equal.get_or_init(&same_pointer) {
                    return None;
                }
                if assumptions.memory_ranges_overlap_after_base_equality(&left, &right) {
                    return None;
                }
                crate::kernel::record_implicit_consulted_premises(
                    assumptions,
                    &Proposition::ResourceComposition(resources.clone()),
                );
                Some(MemoryDagHopJustification::StoreSeparatedRanges {
                    authority: StoreSeparatedRangesAuthority::ResourceComposition(
                        resources.clone(),
                    ),
                    left,
                    right,
                    orientation: StoreSeparatedRangeOrientation::WriteLeftLoadRight,
                    write_membership,
                    load_membership,
                })
            })
        },
    )
}

/// The bases a store-separation member lookup probes for `pointer`, in
/// order: each syntactic base prefix followed by its exact aliases. A
/// reconstructed resource may use a proof pointer for the same object that C
/// names through a parameter; every hit still needs checked membership.
fn store_member_probe_bases(pointer: &Address, assumptions: &PureFactContext) -> Vec<Address> {
    let mut bases = Vec::new();
    let mut base = pointer.clone();
    loop {
        bases.push(base.clone());
        bases.extend(assumptions.exact_pointer_aliases(&base).cloned());
        let next = match base.offset.view() {
            OffsetView::Add(left, _) => left.clone(),
            OffsetView::Constant(value) if value != 0 => AddressOffset::constant(0),
            // A loaded pointer's displacement is all of its offset: the
            // read itself, at displacement zero, is the object's base.
            OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. }
                if matches!(base.base, AddressBase::Load(_) | AddressBase::SliceData(_)) =>
            {
                AddressOffset::constant(0)
            }
            _ => break,
        };
        base.set_offset(next);
    }
    bases
}

pub(in crate::kernel) fn typed_ranges_disjoint_from_pointer_evidence(
    ranges: &[MemoryRange],
    pointer: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> Option<Vec<RangeDisjointFromPointerEvidence>> {
    ranges
        .iter()
        .map(|range| {
            // Even an immediate distinct-block hit visits one write range.
            // Charge lazily so a refusal pays only for the visited prefix.
            crate::instrumentation::record_deterministic_work(1);
            typed_range_disjoint_from_pointer_evidence(range, pointer, bytes, assumptions)
        })
        .collect()
}

/// A typed pointer read may recover a stored pointer in a different block.
/// Compare the complete stored value, never just its offset.
pub(crate) fn pointer_read_has_stored_value(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    pointer_read_stored_value(left, assumptions, false).is_some_and(|stored| {
        stored.address() == right || assumptions.pointers_known_equal(stored.address(), right)
    })
}

/// Whether two reads at addresses the caller proved equal see the bytes of
/// one cell source. Reads named at one version point are one read.
/// Otherwise the touch index at each read's point must name one recorded
/// change of the cell; a fact that keeps the cell across a step is stated
/// with an explicit `preserve`.
pub(in crate::kernel) fn pointer_reads_see_one_cell_source(
    left: &LoadedPointerView,
    right: &LoadedPointerView,
) -> bool {
    left.point == right.point || pointer_reads_one_version(left, right, &left.defining_address)
}

/// Whether the touch index names one version of the complete pointer cell
/// for both reads: one recorded change, or one read's version is the point
/// the other read is named at.
fn pointer_reads_one_version(
    left: &LoadedPointerView,
    right: &LoadedPointerView,
    cell: &Address,
) -> bool {
    let left_version = complete_pointer_cell_version(left, cell);
    let right_version = complete_pointer_cell_version(right, cell);
    if let (Some(left), Some(right)) = (&left_version, &right_version)
        && same_version(left, right)
    {
        return true;
    }
    left_version.is_some_and(|version| same_version(&version, &right.point))
        || right_version.is_some_and(|version| same_version(&version, &left.point))
}

/// Storage identity is numeric: two complete reads of the same bytes carry
/// the same pointer value even when their access pointers have distinct bounds.
/// This query is confined to actual read origins, never access authority.
fn pointer_read_addresses_equal(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
        left,
        right,
        assumptions,
    ) {
        return true;
    }
    assumptions
        .equality_graph
        .numeric_pointer_words_equal(left, right)
}

/// Equal complete read applications across a frame denote equal numeric
/// addresses too. This rule is used only when comparing complete C pointers;
/// ordinary scalar load variables cannot acquire a typed read from it.
pub(in crate::kernel) fn complete_pointer_reads_equal_across_frame(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    // A symbolic read identity denotes a complete read only when its typed
    // producer retained this exact definition. Never infer one from a scalar
    // load variable, matching arithmetic, or a different pointee stride.
    let read = |value: &Address| {
        value.as_loaded_value().or_else(|| {
            let cell = crate::kernel::equality_graph::logical_pointer_read_cell(value)?;
            let (point, address) = cell.parts();
            Address::loaded_value_at(point, address.written().ok()?).as_loaded_value()
        })
    };
    let (Some(a), Some(b)) = (read(left), read(right)) else {
        return false;
    };
    if !crate::kernel::reasoning::pointer_offsets_proven_equal_for_memory_resolution(
        &a.displacement,
        &b.displacement,
        assumptions,
    ) || !pointer_read_addresses_equal(&a.defining_address, &b.defining_address, assumptions)
    {
        return false;
    }
    if a.point == b.point {
        return true;
    }
    // Otherwise the touch index decides: one recorded change of the pointer
    // cell is one value, and a read whose cell the index shows holding the
    // other read's own value equals it. No walk crosses steps here.
    let cell = &a.defining_address;
    if pointer_reads_one_version(&a, &b, cell) {
        return true;
    }
    let stores_read = |read: &LoadedPointerView, other: &LoadedPointerView| {
        matches!(complete_pointer_cell_value(read, cell),
            Some(ProgramValue::Pointer(value))
                if value.address() == &Address::loaded_value_at(&other.point, &other.defining_address))
    };
    stores_read(&a, &b) || stores_read(&b, &a)
}

/// The version of the complete pointer cell `cell` a read sees: the point
/// after which, by the touch index at the read's own point, nothing changed
/// those bytes.
fn complete_pointer_cell_version(read: &LoadedPointerView, cell: &Address) -> Option<ProgramPoint> {
    read.point
        .unchanged_since(cell, crate::kernel::C_POINTER_BYTE_WIDTH)
}

/// Two versions are one recorded change of the cell.
fn same_version(left: &ProgramPoint, right: &ProgramPoint) -> bool {
    left.id().is_some() && left.id() == right.id()
}

/// The complete value the read's cell holds, when the touch index shows it.
fn complete_pointer_cell_value(read: &LoadedPointerView, cell: &Address) -> Option<ProgramValue> {
    let value = crate::kernel::eval::memory_shown_cell_value(
        &read.point,
        cell,
        crate::kernel::C_POINTER_BYTE_WIDTH,
    )?;
    LoadKind::Int32.read_cell(&value.native())
}

pub(in crate::kernel) fn pointer_read_provenance_equal(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    pointer_read_domains_equal(left, right, assumptions, false)
}

pub(in crate::kernel) fn pointer_read_bounds_equal(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    pointer_read_domains_equal(left, right, assumptions, true)
}

fn pointer_read_domains_equal(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
    bounds: bool,
) -> bool {
    let left_origin = left;
    let right_origin = right;
    let (Some(left), Some(right)) = (left.as_loaded_value(), right.as_loaded_value()) else {
        return false;
    };
    if !pointer_read_addresses_equal(&left.defining_address, &right.defining_address, assumptions) {
        return false;
    }
    if pointer_reads_see_one_cell_source(&left, &right) {
        return true;
    }
    let cell = &left.defining_address;
    if let (Some(a), Some(b)) = (
        complete_pointer_cell_version(&left, cell),
        complete_pointer_cell_version(&right, cell),
    ) && same_version(&a, &b)
    {
        return true;
    }
    let a_value = complete_pointer_cell_value(&left, cell);
    let b_value = complete_pointer_cell_value(&right, cell);
    if matches!(&a_value, Some(ProgramValue::Pointer(stored)) if if bounds { stored.bounds().is_none() && !stored.bounds_are_known() && stored.bounds_owner() == Some(right_origin) } else { stored.provenance() == right_origin })
        || matches!(&b_value, Some(ProgramValue::Pointer(stored)) if if bounds { stored.bounds().is_none() && !stored.bounds_are_known() && stored.bounds_owner() == Some(left_origin) } else { stored.provenance() == left_origin })
    {
        return true;
    }
    matches!((a_value, b_value),
        (Some(ProgramValue::Pointer(a)), Some(ProgramValue::Pointer(b))) if a == b)
}

/// Recover only an actual complete pointer stored at this read's source.
/// Numeric scalar values and address equalities supply no pointer metadata.
pub(in crate::kernel) fn complete_pointer_read_value(origin: &Address) -> Option<Pointer> {
    let ProgramValue::Pointer(value) = complete_pointer_carrier_read_value(origin)? else {
        return None;
    };
    Some(value)
}

pub(in crate::kernel) fn complete_pointer_read_retained_value(
    origin: &Address,
) -> Option<ExecutionValue> {
    complete_pointer_carrier_read_retained_value(origin)
        .filter(|value| value.program_type().is_pointer())
}

/// Recover an actual complete pointer or pointer-carrying integer store.
/// Numeric scalar bytes never manufacture a representation record.
pub(in crate::kernel) fn complete_pointer_carrier_read_value(
    origin: &Address,
) -> Option<ProgramValue> {
    complete_pointer_carrier_read_retained_value(origin).map(ExecutionValue::into_native)
}

pub(in crate::kernel) fn complete_pointer_carrier_read_retained_value(
    origin: &Address,
) -> Option<ExecutionValue> {
    let read = origin.as_loaded_value()?;
    if let Some(stored) = read.point.indexed_stored_value() {
        return (!stored_slice(stored.native())).then(|| stored.value().clone());
    }
    complete_pointer_carrier_at_point(&read.point, &read.defining_address)
}

/// Recover the word at the producer's own point and cell. An interned Load
/// can share its key with another selection of the same version.
pub(in crate::kernel) fn complete_pointer_carrier_read_at(
    point: &ProgramPoint,
    address: &Address,
) -> Option<ExecutionValue> {
    if let Some(stored) = point.indexed_stored_value_for_cell(address) {
        return (!stored_slice(stored.native())).then(|| stored.value().clone());
    }
    complete_pointer_carrier_at_point(point, address)
}

/// The complete pointer or pointer-carrying integer the touch index shows
/// stored at `address` for a read at `point`
/// ([`crate::kernel::eval::memory_shown_cell_value`]).
fn complete_pointer_carrier_at_point(
    point: &ProgramPoint,
    address: &Address,
) -> Option<ExecutionValue> {
    let value = crate::kernel::eval::memory_shown_cell_value(point, address, C_POINTER_BYTE_WIDTH)?;
    let carrier = {
        let native = value.native();
        matches!(
            native.as_ref(),
            ProgramValue::Pointer(_) | ProgramValue::PointerInteger(_)
        ) && !stored_slice(&native)
    };
    carrier.then_some(value)
}

/// Whether a stored value is a slice: a two-word cell that carries no single
/// pointer, so no thin pointer read recovers it (`design/rust-slice-values.md`,
/// step 2b-ii-a). Reads the value in place.
fn stored_slice(value: &ProgramValue) -> bool {
    matches!(value, ProgramValue::Pointer(pointer) if pointer.is_wide())
}

/// Explicit pointer read-value normalization follows at most 64 recorded
/// edges and compares the entire pointer using only the cited conditions.
/// A different block with the same offset is not the stored pointer.
pub(crate) fn pointer_read_has_recorded_value(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    if pointer_reads_share_recorded_cell(left, right, assumptions) {
        return true;
    }
    [(left, right), (right, left)]
        .into_iter()
        .any(|(read, value)| {
            pointer_read_stored_value(read, assumptions, true).is_some_and(|stored| {
                stored.address() == value
                    || assumptions.pointers_known_equal(stored.address(), value)
            })
        })
}

/// Compare complete typed reads in one producer-retained state using only
/// the selected address equality. This adds neither memory transport nor
/// permission to read the cell.
fn pointer_reads_share_recorded_cell(
    left: &Address,
    right: &Address,
    assumptions: &PureFactContext,
) -> bool {
    let read = |value: &Address| {
        if let Some(observation) = crate::kernel::eval::latest_pointer_read_observation(value) {
            return Some(observation);
        }
        let cell = crate::kernel::equality_graph::logical_pointer_read_cell(value)?;
        let (point, address) = cell.parts();
        let address = address.written().ok()?;
        (crate::kernel::load_term_access_width_at(point, address, LoadKind::Int32)
            == crate::kernel::C_POINTER_BYTE_WIDTH)
            .then(|| (point.seen_memory(), address.clone()))
    };
    let (Some((left_memory, left_address)), Some((right_memory, right_address))) =
        (read(left), read(right))
    else {
        return false;
    };
    left_memory == right_memory
        && crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
            &left_address,
            &right_address,
            assumptions,
        )
}

/// A complete stored pointer for address-index discovery: the value the touch
/// index shows at the read's own point
/// ([`crate::kernel::eval::memory_shown_cell_value`]). The read is named at
/// its producer's point; no memory walk crosses steps toward it.
pub(in crate::kernel) fn checked_pointer_read_stored_value(
    read: &Address,
    assumptions: &PureFactContext,
) -> Option<Address> {
    let (point, address, kind) =
        if let Some(cell) = crate::kernel::equality_graph::logical_pointer_read_cell(read) {
            let (point, address) = cell.parts();
            (
                point.clone(),
                address.written().ok()?.clone(),
                LoadKind::Int32,
            )
        } else {
            let application = assumptions.retained_pointer_read_application(read)?;
            let definition = application.as_loaded_value()?;
            (
                definition.point.clone(),
                definition.defining_address.clone(),
                LoadKind::of_type(ProgramType::Int32Pointer)?,
            )
        };
    if crate::kernel::load_term_access_width_at(&point, &address, kind)
        != crate::kernel::C_POINTER_BYTE_WIDTH
    {
        return None;
    }
    let value = crate::kernel::eval::memory_shown_cell_value(
        &point,
        &address,
        crate::kernel::C_POINTER_BYTE_WIDTH,
    )?;
    match kind.read_cell(&value.native()) {
        Some(ProgramValue::Pointer(stored)) => Some(stored.into_pointer()),
        _ => None,
    }
}

pub(in crate::kernel) fn pointer_read_stored_value(
    read: &Address,
    assumptions: &PureFactContext,
    explicit: bool,
) -> Option<Pointer> {
    let read = crate::kernel::equality_graph::logical_pointer_read_cell(read)?;
    let (point, address) = read.parts();
    let address = address.written().ok()?;
    let kind = LoadKind::Int32;
    let bytes = crate::kernel::load_term_access_width_at(point, address, kind);
    if bytes != crate::kernel::C_POINTER_BYTE_WIDTH {
        return None;
    }
    // Only the explicit query asks the full pointer matcher about the
    // version's own store. The ambient decision keeps the exact cell.
    let value = if explicit {
        version_read_value(point, address, kind, bytes, assumptions)
    } else {
        crate::kernel::eval::memory_shown_cell_value(point, address, bytes)
            .and_then(|value| kind.read_cell(&value.native()))
    };
    match value? {
        ProgramValue::Pointer(stored) => Some(stored),
        _ => None,
    }
}

/// The value a `kind` read of `bytes` at `address` made at `point` reads,
/// from the step the touch index names as the last change of those bytes:
/// what [`crate::kernel::eval::memory_shown_cell_value`] shows there, or
/// else that step's own store, when the cited conditions prove its address
/// the read's and it wrote the read's whole width. A recorded pointer-load
/// identity in the store's address can need the full address matcher. No
/// older step is consulted, and no value is inferred from partial bytes.
fn version_read_value(
    point: &ProgramPoint,
    address: &Address,
    kind: LoadKind,
    bytes: u32,
    assumptions: &PureFactContext,
) -> Option<ProgramValue> {
    if let Some(value) = crate::kernel::eval::memory_shown_cell_value(point, address, bytes) {
        return kind.read_cell(&value.native());
    }
    let version = point.unchanged_since(address, bytes)?;
    let step = version.seen_memory().derivation()?;
    let MemoryDerivation::Store {
        pointer: write,
        value,
        ..
    } = step.as_ref()
    else {
        return None;
    };
    (value.byte_width() == bytes
        && kind.reads_value(value.native())
        && crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
            write,
            address,
            assumptions,
        ))
    .then(|| kind.read_cell(value.native()))
    .flatten()
}

/// Whether a pointer-valued load resolves through the recorded memory DAG to
/// a stored pointer whose offset is `right`. This is the pointer counterpart
/// of the integer load-equality transport: pointer offsets are represented as
/// `AddressOffset`s, so they cannot use the int32 load-equality API even
/// though the same checked store/call-frame walk supplies their value.
pub(crate) fn pointer_load_offset_proven_equal(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    let OffsetView::Int32Scaled { index: value, .. } = left.view() else {
        return false;
    };
    let Some(source) = value.operand_view().read_source() else {
        return false;
    };
    let read = match source.as_ref() {
        OldMachineTerm::MemoryLoad(..) => WrittenMachineRead::from_word(source.into_owned()).ok(),
        OldMachineTerm::RetainedVariable(variable) => {
            crate::kernel::eval::registered_load_origin_read_for_variable(variable.variable())
        }
        _ => None,
    };
    let Some(read) = read else {
        return false;
    };
    let (point, pointer, kind) = read.written_read_parts();
    let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
    let Some(ProgramValue::Pointer(stored)) =
        crate::kernel::eval::memory_shown_cell_value(point, pointer, bytes)
            .and_then(|value| kind.read_cell(&value.native()))
    else {
        return false;
    };
    crate::kernel::reasoning::pointer_offsets_proven_equal_for_memory_resolution(
        &stored.address().offset,
        right,
        assumptions,
    )
}

pub(super) fn heap_allocation_proven_separate_from_pointer(
    allocation_base: &Address,
    bytes: &AllocationSize,
    pointer: &Address,
    assumptions: &PureFactContext,
) -> bool {
    // Only the allocation's *memory* can be separate from a cell by address.
    // The allocation token is a separate resource from every memory range,
    // including the one it covers: a composite holding `allocation(p, n)`
    // and `owns p[0..k]` states the two members separate, and reading that as
    // "the freed bytes miss `p[0]`" framed a load of freed memory across its
    // own `free`.
    let cell = Resource::Memory(MemoryRange::new(
        pointer.clone(),
        crate::kernel::MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
        crate::kernel::MachineOperandView::Shared(&KernelTerm::int32_literal(1)),
    ));
    // The allocation's memory in its own index kind, read through the
    // size's element count as the heap reads its blocks.
    bytes.stored_element_count(4).is_some_and(|count| {
        let allocation_memory =
            Resource::Memory(bytes.range_with_stored_count(allocation_base.clone(), count, 4));
        assumptions.proves_resource_separate(&allocation_memory, &cell)
    })
}

/// Initialization can cross only checked no-write edges for this typed range.
/// Reaching equal stored values at different sources is insufficient: value
/// equality grants no authority to read an initialized object.
pub(super) fn typed_read_has_same_memory_source(
    before: &SymbolicMemory,
    after: &SymbolicMemory,
    pointer: &Address,
    bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    // Complete pointer identity needs the explicit, whole-byte separation
    // premises too, rather than only the planner's address-distinctness rungs.
    let _scope = ExplicitReadScope(EXPLICIT_DAG_CHECK.with(|flag| flag.replace(true)));
    with_extended_dag_bridging(|| {
        let before = intern_memory_ref(before);
        let current = intern_memory_ref(after);
        crate::instrumentation::record_deterministic_work(1);
        if current == before {
            return true;
        }
        let Some(step) = current.derivation() else {
            return false;
        };
        // Only the named adjacent transition is implicit. Longer arguments
        // must provide explicit intermediate read-validity facts.
        if step.base() != &before {
            return false;
        }
        let evidence = crate::kernel::resource_tracker::step_effect::Evidence {
            assumptions,
            cross_loop_havoc: true,
        };
        matches!(
            crate::kernel::resource_tracker::step_effect::affects(
                &step,
                &current,
                crate::kernel::resource_tracker::TrackedResource::Cell {
                    pointer,
                    bytes: bytes.into()
                },
                &evidence,
            ),
            crate::kernel::resource_tracker::step_effect::StepEffect::Separate(
                crate::kernel::resource_tracker::step_effect::Separation::Cell(_)
            )
        )
    })
}

/// The memory-DAG equality arm as a term-level test:
/// true only when both sides are atomic loads the DAG resolves alike.
///
/// Beyond the node-identity comparison, one side's walk may land on a
/// `Store` whose recorded value IS the other side verbatim — the common case
/// for a load-caching store (`cells[p] := load(older, p)`): the newer
/// state's cell literally pins the older form. That is still a pure
/// DAG answer (the value comes off a derivation edge, compared structurally),
/// so it stays inside the exact-facts-plus-edges determinism boundary.
pub(crate) fn atomic_loads_equal_along_memory_derivations(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> bool {
    let left_word;
    let left = if let Some(read) = left.written_read_parts() {
        read
    } else {
        left_word = left.read_source();
        let Some(read) = left_word
            .as_deref()
            .and_then(|word| MachineOperandView::Old(word).read_point())
        else {
            return false;
        };
        read
    };
    let right_word;
    let right = if let Some(read) = right.written_read_parts() {
        read
    } else {
        right_word = right.read_source();
        let Some(read) = right_word
            .as_deref()
            .and_then(|word| MachineOperandView::Old(word).read_point())
        else {
            return false;
        };
        read
    };
    atomic_memory_load_equality_parts(left, right).is_some()
}

/// Compare already-selected written reads without registering or constructing
/// a compatibility load. An unselected read still needs the existing path
/// which selects its version before asking the touch index.
pub(crate) fn borrowed_atomic_load_equality(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
) -> Option<bool> {
    let [left, right] = borrowed_atomic_read_pair([left, right])?;
    Some(atomic_memory_load_equality_parts(left, right).is_some())
}

pub(super) type AtomicReadParts<'a> = (&'a ProgramPoint, &'a Address, LoadKind);

fn borrowed_atomic_read_pair(
    [left, right]: [MachineOperandView<'_>; 2],
) -> Option<[AtomicReadParts<'_>; 2]> {
    Some([
        borrowed_named_atomic_read(left)?,
        borrowed_named_atomic_read(right)?,
    ])
}

pub(super) fn borrowed_named_atomic_read(
    operand: MachineOperandView<'_>,
) -> Option<AtomicReadParts<'_>> {
    let read = operand.borrowed_written_read_parts()?;
    read.0.read_version_id()?;
    Some(read)
}

#[test]
fn borrowed_atomic_loads_preserve_recorded_read_evidence() {
    use crate::kernel::{
        ExecutionState, KernelTerm, KernelTermExport, KernelType, VerificationSession,
    };

    let _session = VerificationSession::enter();
    let cell = Address::new(
        "local:borrowed-atomic-reads".into(),
        AddressOffset::constant(0),
    );
    // An unrecorded word32 read conservatively covers a pointer-width span.
    let adjacent = cell.offset_by_bytes(crate::kernel::C_POINTER_BYTE_WIDTH);
    let overlapping = cell.offset_by_bytes(4);
    let value = |n| crate::kernel::test_terms::int32_literal_value(n);
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("local:borrowed-atomic-reads", 32))
        .begin_function_entry_memory();
    let write = |state: &ExecutionState, address, n| {
        state
            .clone()
            .with_memory(state.memory().clone().store(address, value(n)))
    };
    let initial = write(&entry, cell.clone(), 21);
    let partial = write(&initial, overlapping, 7);
    let untouched = write(&initial, adjacent.clone(), 7);
    let overwritten = write(&untouched, cell.clone(), 42);
    let initial = initial.program_point().for_exact_read();
    let untouched = untouched.program_point().for_exact_read();
    let overwritten = overwritten.program_point().for_exact_read();
    let format = MachineIntegerType::Int32;
    let typed =
        |point, address, kind| KernelMemoryRead::at(point, address).scalar_operand(format, kind);
    let read = typed(initial.clone(), &cell, LoadKind::Int32);
    let kept = typed(untouched.clone(), &cell, LoadKind::Int32);
    let changed = typed(overwritten.clone(), &cell, LoadKind::Int32);
    let partial = typed(
        partial.program_point().for_exact_read(),
        &cell,
        LoadKind::Int32,
    );
    let neighbour = typed(untouched, &adjacent, LoadKind::Int32);
    let other_kind = typed(initial.clone(), &cell, LoadKind::UInt32);
    let symbolic = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(895025));
    let expected_read =
        crate::kernel::test_terms::read_word(initial.clone(), cell.clone(), LoadKind::Int32);
    // TODO(M5-delete): `atomic_memory_load_equality_evidence` takes written
    // words; build them as written reads until it takes roots.
    let written_read = OldMachineTerm::read_named(initial.clone(), cell.clone(), LoadKind::Int32);
    let written_changed = OldMachineTerm::read_named(overwritten, cell.clone(), LoadKind::Int32);
    let held = WrittenMachineRead::named(initial, Box::new(cell), LoadKind::Int32)
        .integer_operand()
        .expect("integer read");
    let exports = KernelTermExport::machine_export_count();
    let source = MachineOperandView::Shared(&read);
    let compatible = MachineOperandView::Shared(&expected_read);

    assert_eq!(
        borrowed_atomic_load_equality(source, MachineOperandView::Shared(&kept)),
        Some(true)
    );
    assert!(atomic_loads_equal_along_memory_derivations(
        compatible,
        MachineOperandView::Shared(&kept)
    ));
    for different in [&changed, &partial, &neighbour, &other_kind] {
        assert_eq!(
            borrowed_atomic_load_equality(source, MachineOperandView::Shared(different)),
            Some(false)
        );
    }
    assert!(atomic_memory_load_equality_evidence(&written_read, &written_changed).is_none());
    assert_eq!(
        borrowed_atomic_load_equality(source, MachineOperandView::Shared(&symbolic)),
        None
    );
    assert!(!atomic_loads_equal_along_memory_derivations(
        source,
        MachineOperandView::Shared(&symbolic)
    ));

    assert!(explicit_atomic_equality_from_memory_derivations_views(
        MachineOperandView::Shared(&held),
        MachineOperandView::Shared(&kept),
        &PureFactContext::new(),
    ));
    let assumptions = PureFactContext::new();
    let resolves = |left: MachineOperandView<'_>, right: &KernelTerm| {
        crate::kernel::reasoning::int32_operand_values_equal_for_memory_resolution(
            left,
            MachineOperandView::Shared(right),
            &assumptions,
        )
    };
    assert!(resolves(source, &kept));
    assert!(resolves(MachineOperandView::Shared(&held), &kept));
    assert!(!held.has_cached_machine_leaf());

    // Produce and replay an equality certificate from the same cold
    // operands, then refuse to replay it with a changed version or polarity.
    let equality = |right: &KernelTerm| {
        StoredConditionTerm::signed_word32_comparison_views(
            CompareRelation::Equal,
            source,
            MachineOperandView::Shared(right),
        )
    };
    let field = equality(&kept);
    let goal = Proposition::condition_is(field.clone(), true);
    let context = crate::kernel::assumptions::SelectedFacts::from_propositions(&[]);
    let (Some(crate::kernel::AtomicPropositionDerivationEvidence::MemoryDag(evidence)), id) =
        context.proves_atomic_for_derivation_with_id(&goal, false)
    else {
        panic!("expected a recorded read equality certificate");
    };
    assert!(evidence.checks(&goal));
    assert!(!evidence.checks(&Proposition::condition_is(equality(&partial), true)));
    assert!(!evidence.checks(&Proposition::condition_is(field.clone(), false)));
    let (Some(crate::kernel::AtomicPropositionDerivationEvidence::MemoryDag(memoized)), same_id) =
        context.proves_atomic_for_derivation_with_id(&goal, false)
    else {
        panic!("expected the memoized read equality certificate");
    };
    assert_eq!(same_id, id);
    assert_eq!(memoized, evidence);
    assert!(field.root().unwrap().cached_predicate_operands().is_none());

    for term in [&read, &kept, &changed, &partial, &neighbour, &other_kind] {
        assert!(!term.has_cached_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!resolves(source, &changed));
    assert!(!resolves(MachineOperandView::Shared(&held), &changed));
}

#[test]
fn borrowed_load_address_congruence_replays_only_the_selected_reads() {
    use crate::kernel::{ExecutionState, KernelTerm, KernelTermExport, VerificationSession};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let base = AddressBase::Concrete("local:borrowed-congruence-evidence".into());
    let address = |index| {
        Address::new(
            base.clone(),
            crate::kernel::test_terms::scaled_int32_root(
                crate::kernel::test_terms::int32_var(Variable(index)),
                4,
            ),
        )
    };
    let left_address = address(895026);
    let right_address = address(895027);
    let unrelated_address = address(895028);
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("local:borrowed-congruence-evidence", 32))
        .begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let changed = state.clone().with_memory(state.memory().clone().store(
        left_address.clone(),
        crate::kernel::test_terms::int32_literal_value(7),
    ));
    let read =
        |point, address, kind| KernelMemoryRead::at(point, address).scalar_operand(format, kind);
    let left = read(point.clone(), &left_address, LoadKind::Int32);
    let right = read(point.clone(), &right_address, LoadKind::Int32);
    let unrelated = read(point.clone(), &unrelated_address, LoadKind::Int32);
    let wrong_kind = read(point, &right_address, LoadKind::UInt32);
    let wrong_point = read(
        changed.program_point().for_exact_read(),
        &right_address,
        LoadKind::Int32,
    );
    let premise = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(&left_address.offset, &right_address.offset),
        true,
    );
    let selected = crate::kernel::assumptions::SelectedFacts::from_propositions(&[premise]);
    let equality = |right: &KernelTerm, polarity| {
        Proposition::condition_is(
            StoredConditionTerm::signed_word32_comparison_views(
                CompareRelation::Equal,
                MachineOperandView::Shared(&left),
                MachineOperandView::Shared(right),
            ),
            polarity,
        )
    };
    let goal = equality(&right, true);
    let before = KernelTermExport::machine_export_count();
    let (
        Some(crate::kernel::AtomicPropositionDerivationEvidence::LoadAddressCongruence(evidence)),
        _,
    ) = selected.proves_atomic_for_derivation_with_id(&goal, false)
    else {
        panic!("expected selected address congruence evidence");
    };
    assert!(evidence.checks(&goal, &selected));
    assert!(!evidence.checks(&goal, &PureFactContext::new()));
    for wrong in [&unrelated, &wrong_kind, &wrong_point] {
        assert!(!evidence.checks(&equality(wrong, true), &selected));
    }
    assert!(!evidence.checks(&equality(&right, false), &selected));
    for term in [&left, &right, &unrelated, &wrong_kind, &wrong_point] {
        assert!(!term.has_cached_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), before);
    let Proposition::ConditionIs(field, true) = goal else {
        unreachable!()
    };
    assert!(field.root().unwrap().cached_predicate_operands().is_none());
}

/// Evidence-producing form of
/// [`atomic_loads_equal_along_memory_derivations`].
pub(super) fn atomic_memory_load_equality_evidence(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> Option<AtomicMemoryLoadEqualityEvidence> {
    atomic_memory_load_equality_parts(
        crate::kernel::MachineOperandView::Old(left).read_point()?,
        crate::kernel::MachineOperandView::Old(right).read_point()?,
    )
}

fn atomic_memory_load_equality_parts(
    (left_point, left_pointer, left_kind): (&ProgramPoint, &Address, LoadKind),
    (right_point, right_pointer, right_kind): (&ProgramPoint, &Address, LoadKind),
) -> Option<AtomicMemoryLoadEqualityEvidence> {
    if left_pointer != right_pointer || left_kind != right_kind {
        return None;
    }
    touch_load_equality(left_point, right_point, left_pointer, left_kind)
}

/// Whether two reads of one cell at one address are one value by the touch
/// index: one state, one recorded change of the cell, or cells the index
/// shows holding one value. Each read asks the index at its own point; no
/// route crosses recorded steps, so a cell a fact keeps across a step needs
/// an explicit `preserve` before the step's reads are one value.
pub(in crate::kernel) fn touch_load_equality(
    left: &ProgramPoint,
    right: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<AtomicMemoryLoadEqualityEvidence> {
    if left.seen_memory() == right.seen_memory() {
        return Some(AtomicMemoryLoadEqualityEvidence::SameState);
    }
    if let Some(id) = read_cell_version(left, pointer, kind)
        && read_cell_version(right, pointer, kind) == Some(id)
    {
        return Some(AtomicMemoryLoadEqualityEvidence::SameVersion(id));
    }
    for (point, other, swapped) in [(left, right, false), (right, left, true)] {
        if version_is_state(point, other, pointer, kind) {
            return Some(AtomicMemoryLoadEqualityEvidence::VersionIsState { swapped });
        }
    }
    let shown = |point| shown_cell_value(point, pointer, kind);
    let left_value = shown(left);
    let right_value = shown(right);
    (left_value.is_some() && left_value == right_value)
        .then_some(AtomicMemoryLoadEqualityEvidence::ShownValue)
}

#[derive(PartialEq, Eq)]
enum ShownCellValue {
    NarrowRead(Load, LoadKind),
    Decoded(ProgramValue),
}

fn shown_cell_value(
    point: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
) -> Option<ShownCellValue> {
    use crate::kernel::MachineOperandView;
    let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
    let narrow = kind
        .written_integer_format()
        .filter(|carrier| carrier.format().bits() <= 32);
    crate::kernel::eval::with_memory_shown_cell(
        point,
        pointer,
        bytes,
        |stored| {
            let carrier = narrow?;
            let read = stored.written_machine_read()?;
            if stored.byte_width() != bytes || stored.narrow_read_carrier(&read) != Some(carrier) {
                return None;
            }
            let (load, kind) = read.identity();
            Some(Some(ShownCellValue::NarrowRead(load, kind)))
        },
        |stored| {
            let decoded = kind.read_cell(&stored.native())?;
            // A mixed pair must compare by the same key as two held reads.
            // MemoryLoad equality compares the load and kind, independent
            // of which spelling of the selected point the producer kept.
            if let Some(carrier) = narrow
                && let Some((
                    outer,
                    MachineOperandView::Old(OldMachineTerm::MemoryLoad(_, cell, kind)),
                )) = decoded.written_integer_operand()
                && outer == carrier
            {
                return Some(ShownCellValue::NarrowRead(cell.load().clone(), *kind));
            }
            Some(ShownCellValue::Decoded(decoded))
        },
    )
    .flatten()
}

pub(crate) fn explicit_atomic_equality_from_memory_derivations(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> bool {
    explicit_atomic_equality_from_memory_derivations_views(
        crate::kernel::MachineOperandView::Old(left),
        crate::kernel::MachineOperandView::Old(right),
        assumptions,
    )
}

pub(in crate::kernel) fn explicit_atomic_equality_from_memory_derivations_views(
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> bool {
    let _assumptions_id_scope = assumptions.enter_id_scope();
    let previous = EXPLICIT_DAG_CHECK.with(|flag| flag.replace(true));
    let result = with_extended_dag_bridging(|| {
        if with_atomic_read_parts(left, |left| {
            with_atomic_read_parts(right, |right| {
                atomic_memory_load_equality_parts(left, right)
            })
            .flatten()
        })
        .flatten()
        .is_some()
        {
            return true;
        }
        let resolves_to = |load: crate::kernel::MachineOperandView<'_>,
                           value: crate::kernel::MachineOperandView<'_>| {
            let Some((point, pointer, kind)) = load.read_point() else {
                return false;
            };
            let bytes = crate::kernel::load_term_access_width_at(point, pointer, kind);
            crate::kernel::eval::with_memory_shown_cell(
                point,
                pointer,
                bytes,
                |stored| matches_stored_narrow_read(stored, kind, bytes, value).then_some(true),
                |shown| {
                    kind.read_cell(&shown.native())
                        .and_then(|resolved| {
                            let (format, operand) = resolved.written_integer_operand()?;
                            (format.format().bits() <= 32)
                                .then(|| operand.retain(MachineIntegerType::Int32))
                        })
                        .is_some_and(|resolved| resolved == value.retain(MachineIntegerType::Int32))
                },
            ) == Some(true)
        };
        resolves_to(left, right) || resolves_to(right, left)
    });
    EXPLICIT_DAG_CHECK.with(|flag| flag.set(previous));
    result
}

fn matches_stored_narrow_read(
    stored: &StoredMemoryValue,
    kind: LoadKind,
    bytes: u32,
    expected: crate::kernel::MachineOperandView<'_>,
) -> bool {
    use crate::kernel::MachineOperandView;

    if !matches!(
        kind,
        LoadKind::Int8
            | LoadKind::UInt8
            | LoadKind::Int16
            | LoadKind::UInt16
            | LoadKind::Int32
            | LoadKind::UInt32
    ) || LoadKind::of_type(stored.program_type()) != Some(kind)
        || stored.byte_width() != bytes
    {
        return false;
    }
    let Some(read) = stored.written_machine_read() else {
        return false;
    };
    let (point, address, producer_kind) = read.written_read_parts();
    let (load, _) = read.identity();
    if producer_kind != kind
        || point.read_version_id().is_none()
        || !load.is_interned()
        || crate::kernel::load_term_access_width_at(point, address, kind) != bytes
    {
        return false;
    }
    match expected {
        MachineOperandView::Old(OldMachineTerm::MemoryLoad(_, cell, expected_kind)) => {
            *expected_kind == kind && cell.load() == &load && cell.load().is_interned()
        }
        MachineOperandView::Shared(root)
            if root.ty() == &KernelType::Program(stored.program_type()) =>
        {
            let Some(expected) = root.owned_integer_read() else {
                return false;
            };
            let (expected_load, expected_kind) = expected.identity();
            expected_kind == kind && expected_load == load && expected_load.is_interned()
        }
        _ => false,
    }
}

/// The writes the memory history records on every path from one point to a
/// later one: what a region did to memory, read from its steps.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct RecordedWrites {
    /// Each store's destination and extent.
    pub(crate) accesses: BTreeSet<(Address, AccessExtent)>,
    /// Each call's or loop's write ranges, with the memory it started from.
    pub(crate) ranges: Vec<(MemoryRange, SharedMemory)>,
    /// The blocks the region declared or allocated: storage it created.
    pub(crate) created: BTreeSet<AddressBase>,
    /// The allocations whose lifetime the region ended, or may have: each
    /// freed or retired object's bytes, with the memory before its end.
    pub(crate) ended: Vec<(MemoryRange, SharedMemory)>,
    /// Whether a loop between the points records no checked footprint: its
    /// iterations' writes are not on this history.
    pub(crate) unbounded_loop: bool,
    /// How many of `ranges` stand for whole effects: calls, bounded loops
    /// and records of writes made elsewhere, one each.
    pub(crate) summarized_effects: usize,
    /// How many of `ranges` are seeded runs of stores.
    pub(crate) seeded_runs: usize,
}

impl RecordedWrites {
    /// The writes between `before` and `after`, visiting each step once.
    /// `None` when some path into `after` does not start at `before`.
    pub(crate) fn between(
        before: &crate::kernel::program_point::PathLink,
        after: &crate::kernel::program_point::PathLink,
    ) -> Option<Self> {
        let mut writes = Self::default();
        // A loop head with no checked footprint is answered by its exit's
        // record of the iterations, when one is on the path.
        let mut unbounded_heads = BTreeSet::new();
        let mut recorded_heads = BTreeSet::new();
        let mut iteration_writes = Vec::new();
        after.visit_region_steps_since(
            before,
            |point, step| {
                if let Some((pointer, extent)) = step.single_write_extent() {
                    writes.accesses.insert((pointer.clone(), extent));
                }
                match step {
                    // A seeded run writes its slots: one range for the run,
                    // whatever its length. Caching bytes the base already
                    // holds writes nothing.
                    MemoryDerivation::CellsSeeded { base, run }
                        if !crate::kernel::resource_tracker::step_effect::seeded_loads_preserve_base(
                            step,
                        ) =>
                    {
                        writes.seeded_runs += 1;
                        writes.ranges.push((
                            MemoryRange::new_with_element_width(run.base().clone(), crate::kernel::MachineOperandView::Old(&0u32.into()), crate::kernel::MachineOperandView::Old(&run.count().into()), run.element_width()),
                            base.clone(),
                        ));
                    }
                    MemoryDerivation::CallHavoc {
                        base,
                        mutable_ranges,
                        ..
                    } => {
                        writes.summarized_effects += 1;
                        writes.ranges.extend(
                            mutable_ranges
                                .iter()
                                .map(|range| (range.clone(), base.clone())),
                        );
                    }
                    MemoryDerivation::LoopHavoc {
                        base,
                        mutable_ranges,
                        ..
                    } => match mutable_ranges {
                        Some(ranges) => {
                            writes.summarized_effects += 1;
                            writes
                                .ranges
                                .extend(ranges.iter().map(|range| (range.clone(), base.clone())));
                        }
                        None => {
                            unbounded_heads.insert(point);
                        }
                    },
                    MemoryDerivation::BlockDeclared { block, .. }
                    | MemoryDerivation::HeapAllocated { block, .. } => {
                        writes.created.insert(block.clone());
                    }
                    MemoryDerivation::HeapFreed {
                        base,
                        allocation_base,
                        bytes,
                    }
                    | MemoryDerivation::ContractAllocationRetired {
                        base,
                        allocation_base,
                        bytes,
                    } => writes.ended.push((
                        bytes.byte_range(allocation_base.clone()),
                        base.clone(),
                    )),
                    _ => {}
                }
            },
            |recorded| {
                iteration_writes.push((recorded.loop_head, recorded.writes().cloned()));
            },
        )?;
        // An exit records the iterations of every head its loop rule checked;
        // only the heads this region passed through wrote on it. A record
        // with no head holds for every region through its point.
        for (head, recorded) in iteration_writes {
            if let Some(head) = head {
                if !unbounded_heads.contains(&head) {
                    continue;
                }
                recorded_heads.insert(head);
            }
            match recorded {
                Some(recorded) => {
                    writes.summarized_effects += 1;
                    writes.merge(&recorded);
                }
                None => writes.unbounded_loop = true,
            }
        }
        writes.unbounded_loop |= !unbounded_heads.is_subset(&recorded_heads);
        Some(writes)
    }

    /// Add `other`'s writes to these.
    pub(crate) fn merge(&mut self, other: &Self) {
        self.accesses.extend(other.accesses.iter().cloned());
        self.ranges.extend(other.ranges.iter().cloned());
        self.created.extend(other.created.iter().cloned());
        self.ended.extend(other.ended.iter().cloned());
        self.unbounded_loop |= other.unbounded_loop;
    }
}

/// The memory history's liveness query: whether storage in `block` that is
/// live at one of `left` and `right` is live at the other. One point must be
/// reached from the other through single predecessors, and no step between
/// them may end a lifetime that could be `block`'s: a free, a local
/// lifetime's end, a contract allocation's retirement, or an effect that
/// does not say which claims it changes. `None` when neither point is
/// reached from the other.
pub(crate) fn liveness_preserved_between_points(
    left: &crate::kernel::program_point::PathLink,
    right: &crate::kernel::program_point::PathLink,
    block: &AddressBase,
) -> Option<bool> {
    let distinct = |other: &AddressBase| other != block && !block.observable_by_load(other);
    let preserves = |step: &MemoryDerivation| match step {
        MemoryDerivation::HeapFreed {
            allocation_base, ..
        }
        | MemoryDerivation::ContractAllocationRetired {
            allocation_base, ..
        } => distinct(&allocation_base.base),
        MemoryDerivation::LocalLifetimeEnded { block: ended, .. } => distinct(ended),
        MemoryDerivation::HeapAllocationFailed { .. }
        | MemoryDerivation::ContractAllocationClaimsChanged { .. }
        | MemoryDerivation::BranchJoin { .. }
        | MemoryDerivation::LoopHavoc {
            mutable_ranges: None,
            ..
        } => false,
        _ => true,
    };
    right
        .visit_steps_since(left, preserves)
        .or_else(|| left.visit_steps_since(right, preserves))
}

#[cfg(test)]
thread_local! {
    /// The loadable facts the carried-loadability route of
    /// `proves_atomic_without_search` examined.
    pub(crate) static CARRIED_LOADABLE_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn memory_load_is_directly_unchanged(
    before: &SymbolicMemory,
    after: &SymbolicMemory,
    pointer: &Address,
    load_bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return false;
    }
    memories_directly_match_for_pointer_load(before, after, pointer, load_bytes, assumptions)
}

pub(in crate::kernel) fn memories_directly_match_for_pointer_load(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    pointer: &Address,
    load_bytes: u32,
    assumptions: &PureFactContext,
) -> bool {
    if memories_match_for_pointer_load(left, right, pointer) {
        return true;
    }
    if pointer.base.is_local_block()
        || !left
            .blocks
            .iter()
            .filter(|(block, _)| block.is_havoc_block() || block.is_call_havoc_block())
            .eq(right
                .blocks
                .iter()
                .filter(|(block, _)| block.is_havoc_block() || block.is_call_havoc_block()))
        || left.blocks.get(&pointer.base) != right.blocks.get(&pointer.base)
    {
        return false;
    }
    // Every arm below decides whether the cell's *address* is a different
    // address from the load's, and that is not the question this function
    // asks: it is deciding whether the two states hold one value for this
    // load, and a cell at `p + 1` holding one byte is a different address
    // from `p` while being the second byte a four-byte read there returns.
    // `1a3b2701` put the byte question in front of the three sibling
    // comparisons; this is the fourth, and the constant-offset arm —
    // `shared_pointer_byte_offset_from_base(...) != 0` — is the plainest statement of
    // the confusion, calling a cell four bytes into an eight-byte read
    // separate from it.
    differing_cell_pointers_possibly_aliasing(left, right, &pointer.base)
        .into_iter()
        .all(|cell| {
            differing_cell_bytes_miss_the_load(left, right, &cell, pointer, load_bytes, assumptions)
                && (cell.blocks_proven_distinct(pointer)
                || pointer_offsets_with_common_base_proven_distinct(&cell, pointer, assumptions)
                || pointers_proven_distinct_for_memory_resolution(&cell, pointer, assumptions)
                || shared_pointer_byte_offset_from_base(&cell, pointer)
                    .and_then(|offset| offset.operand_view().word32_constant())
                    .is_some_and(|offset| offset != 0)
                || assumptions.ranges_directly_disjoint_from_access(
                    &[MemoryRange::new(cell.clone(), crate::kernel::MachineOperandView::Shared(&KernelTerm::int32_literal(0)), crate::kernel::MachineOperandView::Shared(&KernelTerm::int32_literal(1)))],
                    pointer,
                    load_bytes,
                )
                // Last: the same composition rule the mutates-only arm above
                // and the tracker's `Store` arm spend, so the three agree.
                || owned_composition_store_separated_evidence(&cell, differing_cell_byte_width(left, right, &cell), pointer, load_bytes, assumptions).is_some())
        })
}

/// The cells the two states disagree about that a load in `block` could be
/// reading: its own block, and every other block not proven distinct from it.
/// A differently spelled block is not a different object, so the caller must
/// still discharge each of these cells by offset or by separation evidence.
fn differing_cell_pointers_possibly_aliasing(
    left: &SymbolicMemory,
    right: &SymbolicMemory,
    block: &AddressBase,
) -> BTreeSet<Address> {
    left.cells
        .keys()
        .chain(right.cells.keys())
        .filter(|pointer| pointer.base.observable_by_load(block))
        .filter(|pointer| left.cells.get(pointer) != right.cells.get(pointer))
        .cloned()
        .collect()
}

/// Whether `materialized` holds, at `pointer`, exactly the `kind` read of
/// `pointer` that `symbolic` holds: a cell whose value is that read, taken
/// from a state that agrees with `symbolic` there.
///
/// The cell answers for the read only when it is the read: the value is of
/// the read's kind and is itself a load of that kind. A cell of another width
/// holds other bytes than the read returns, and one of the other signedness
/// holds another number.
fn memory_materializes_atomic_load(
    materialized: &SymbolicMemory,
    symbolic: &SymbolicMemory,
    pointer: &Address,
    kind: LoadKind,
) -> bool {
    let Some(value) = materialized.known_value(pointer) else {
        return false;
    };
    if !kind.reads_value(&value) {
        return false;
    }
    let Some((format, operand)) = value.written_integer_operand() else {
        return false;
    };
    if format.format().bits() > 32 {
        return false;
    }
    operand
        .read_point()
        .is_some_and(|(source, cell, source_kind)| {
            source_kind == kind
                && cell == pointer
                && memories_match_for_pointer_load(source.seen_memory().memory(), symbolic, pointer)
        })
}

/// Certifies the narrow frame rule used by execution proofs for ordinary C
/// conditions. Address-dependent loads are transported from the inside out;
/// other proposition forms must be re-established explicitly.
pub(crate) fn prove_program_condition_fact_transport(
    fact: &Proposition,
    after: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Theorem> {
    prove_program_condition_fact_transport_with_assumptions(fact, after, Some((assumptions, false)))
}

#[cfg(test)]
pub(crate) fn prove_program_condition_fact_direct_transport(
    fact: &Proposition,
    after: &ProgramPoint,
    assumptions: &PureFactContext,
) -> Option<Theorem> {
    prove_program_condition_fact_transport_with_assumptions(fact, after, Some((assumptions, true)))
}

/// Constructs condition-transport authority from the exact contextual facts
/// consumed by its bounded check. The explicit source remains the innermost
/// premise so consumers can distinguish it from frame or equality evidence.
pub(crate) fn program_condition_fact_transport_theorem(
    source: &Proposition,
    target: Proposition,
    premises: impl IntoIterator<Item = Proposition>,
) -> Theorem {
    let transport = Proposition::Implies(Box::new(source.clone()), Box::new(target));
    let premises = premises
        .into_iter()
        .filter(|premise| premise != source)
        .collect::<BTreeSet<_>>();
    Theorem::new(premises.into_iter().rev().fold(transport, |body, premise| {
        Proposition::Implies(Box::new(premise), Box::new(body))
    }))
}

/// Parses the retained-premise representation of a condition transport.
/// Returns the exact contextual premises followed by the transported target;
/// arbitrary implication theorems and malformed source placement are rejected.
pub(crate) fn program_condition_fact_transport_parts<'a>(
    theorem: &'a Theorem,
    source: &Proposition,
) -> Option<(Vec<&'a Proposition>, &'a Proposition)> {
    let mut proposition = theorem.proposition();
    let mut premises = Vec::new();
    loop {
        let Proposition::Implies(premise, body) = proposition else {
            return None;
        };
        if premise.as_ref() == source {
            return matches!(body.as_ref(), Proposition::ConditionIs(_, _))
                .then_some((premises, body.as_ref()));
        }
        premises.push(premise.as_ref());
        proposition = body.as_ref();
    }
}

/// Applies condition-transport evidence only when every retained contextual
/// premise is an exact fact of the supplied context. The explicit source is
/// supplied separately because callers already hold its proof when applying
/// the innermost implication.
pub(crate) fn program_condition_fact_transport_target_in_context<'a>(
    theorem: &'a Theorem,
    source: &Proposition,
    assumptions: &PureFactContext,
) -> Option<&'a Proposition> {
    let (premises, target) = program_condition_fact_transport_parts(theorem, source)?;
    premises
        .into_iter()
        .all(|premise| assumptions.proves_exact(premise))
        .then_some(target)
}

fn prove_program_condition_fact_transport_with_assumptions(
    fact: &Proposition,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<Theorem> {
    #[cfg(test)]
    crate::kernel::search::record_discovery("condition fact transport");
    if crate::instrumentation::replay_forbids_discovery("condition fact transport") {
        return None;
    }
    // Per-arm returns, no shared conclusion local: this function sits in
    // transport recursion, and a by-value `Proposition` local overflows the
    // expansion stack.
    match fact {
        Proposition::ConditionIs(condition, value) => {
            let (transported, premises) = crate::kernel::collect_consulted_premises(|| {
                crate::kernel::capture_implicit_consulted_premises(|| {
                    transport_framed_atomic_condition(condition, after, assumptions)
                })
            });
            let transported = transported?;
            if &transported == condition {
                return None;
            }
            // As with target-directed transport, the recorded derivation is a candidate
            // dependency list, not proof authority. Re-run the exact rewrite
            // using only those facts (and the explicit source premise) before
            // placing the list in a theorem.
            if let Some((_, direct)) = assumptions {
                let restricted = premises
                    .iter()
                    .cloned()
                    .fold(PureFactContext::new(), |context, premise| {
                        context.assume_proposition(premise)
                    })
                    .assume_proposition(fact.clone());
                if transport_framed_atomic_condition(condition, after, Some((&restricted, direct)))
                    != Some(transported.clone())
                {
                    return None;
                }
            }
            Some(program_condition_fact_transport_theorem(
                fact,
                Proposition::condition_is(transported, *value),
                premises,
            ))
        }
        _ => None,
    }
}

/// Canonicalizes every load in a term for structural comparison: cached
/// cells resolve to their values and remaining loads use the canonical
/// memory for their pointer.
pub(crate) fn canonicalize_atomic_loads(term: &OldMachineTerm) -> OldMachineTerm {
    match canonical_word_key(term) {
        CanonicalWordInput::Unchanged => term.clone(),
        CanonicalWordInput::Rewrite(key) => canonicalize_atomic_loads_for_key(term, key.as_ref()),
    }
}

pub(in crate::kernel) fn canonicalize_atomic_loads_for_key(
    term: &OldMachineTerm,
    key: Option<&CanonicalWordKey>,
) -> OldMachineTerm {
    use crate::instrumentation::{MemoCharge, without_charging};
    let compute = || {
        crate::instrumentation::measure_operation(
            "kernel",
            "canonical form",
            "canonicalize atomic loads: miss",
            || {
                if let OldMachineTerm::MemoryLoad(point, cell, kind) = term {
                    #[cfg(test)]
                    ATOMIC_CANONICALIZATION_TERM_VISITS.with(|visits| visits.set(visits.get() + 1));
                    return canonicalize_root_read(
                        point.point(),
                        cell.address(),
                        *kind,
                        cell.load(),
                    )
                    .map_or_else(
                        || CanonicalReadValue::Written(term.clone()),
                        RootReadValue::into_canonical,
                    );
                }
                CanonicalReadValue::Written(canonicalize_atomic_loads_deep(term))
            },
        )
    };
    let Some(key) = key else {
        return compute().into_word();
    };
    // The memo outlives a function's verification, so a lookup charges as
    // if cold: its probe's key comparisons charge nothing, and a hit charges
    // the entry's computation once per function (see `MemoCharge`).
    if let Some(hit) = atomic_load_memo_hit(key, |word| word.written().clone()) {
        return hit;
    }
    let ((result, slot), charge) = MemoCharge::compute([], || {
        let result = compute();
        let slot = result.atomic_memo_slot();
        (result.into_word(), slot)
    });
    without_charging(|| {
        ATOMIC_LOADS_CACHE.with(|cache| cache.borrow_mut().insert(key.clone(), (slot, charge)));
    });
    result
}

/// Use the existing atomic memo while keeping a read result in its descriptor.
/// A read key's slot is always root-shaped ([`CanonicalWordMemo::root_read_value`]).
pub(in crate::kernel) fn canonicalize_atomic_written_read(
    read: &WrittenMachineRead,
    key: &CanonicalWordKey,
    carrier: MachineIntegerType,
) -> RootReadValue {
    use crate::instrumentation::{MemoCharge, without_charging};

    if let Some(hit) = atomic_load_memo_hit(key, CanonicalWordMemo::root_read_value) {
        return hit;
    }
    let ((result, slot), charge) = MemoCharge::compute([], || {
        crate::instrumentation::measure_operation(
            "kernel",
            "canonical form",
            "canonicalize atomic loads: miss",
            || {
                #[cfg(test)]
                ATOMIC_CANONICALIZATION_TERM_VISITS.with(|visits| visits.set(visits.get() + 1));
                let (point, address, kind) = read.written_read_parts();
                if let Some(result) =
                    canonicalize_root_read(point, address, kind, read.borrowed_identity().0)
                {
                    let slot = result.atomic_memo_slot();
                    (result, slot)
                } else {
                    let slot = CanonicalWordMemo::Word(crate::kernel::WrittenWordSlot::Read(
                        read.clone(),
                        std::sync::OnceLock::new(),
                    ));
                    (RootReadValue::Read(carrier, read.clone()), slot)
                }
            },
        )
    });
    without_charging(|| {
        ATOMIC_LOADS_CACHE.with(|cache| cache.borrow_mut().insert(key.clone(), (slot, charge)));
    });
    result
}

/// The structural pass of a bare read, as the written pass resolves a read
/// word: the value its chain of cells resolves to, or `None` when the read
/// is its own value. An integer read shares its read key's memo slot.
pub(in crate::kernel) fn structural_read_value(read: &WrittenMachineRead) -> Option<RootReadValue> {
    let (point, address, kind) = read.written_read_parts();
    match kind.written_integer_format() {
        Some(carrier) => Some(canonicalize_atomic_written_read(
            read,
            &canonical_written_read_key(read),
            carrier,
        )),
        // A float or algebraic cell holds no machine-integer value.
        None => canonicalize_root_read(point, address, kind, read.borrowed_identity().0),
    }
}

impl RootReadValue {
    /// The read this value is, when it is a read.
    pub(in crate::kernel) fn as_read(&self) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
        match self {
            Self::Read(_, read) | Self::Produced(_, read) => Some(std::borrow::Cow::Borrowed(read)),
            Self::Operand(root) => root.held_written_machine_read(),
        }
    }

    /// The variable this value is, when it is a variable.
    pub(in crate::kernel) fn as_variable(&self) -> Option<&Variable> {
        let Self::Operand(root) = self else {
            return None;
        };
        MachineOperandView::Shared(root).variable()
    }
}

fn atomic_load_memo_hit<T>(
    key: &CanonicalWordKey,
    inspect: impl FnOnce(&CanonicalWordMemo) -> T,
) -> Option<T> {
    use crate::instrumentation::{MemoCharge, without_charging};
    let (result, charge) = without_charging(|| {
        ATOMIC_LOADS_CACHE.with(|cache| {
            cache
                .borrow()
                .get(key)
                .map(|(word, charge)| (inspect(word), charge.clone()))
        })
    })?;
    MemoCharge::hit(&charge);
    Some(result)
}

/// A bare read in the existing memo can go straight into a narrow union
/// view. The ordinary decoder remains the only producer on a miss.
fn memoized_narrow_union_read(value: &StoredMemoryValue) -> Option<StoredMemoryValue> {
    use crate::instrumentation::{MemoCharge, without_charging};
    use crate::kernel::WrittenWordSlot;

    let (stored, charge) = without_charging(|| {
        let input = value.written_machine_read()?;
        value.narrow_read_carrier(&input)?;
        let (point, address, kind) = input.written_read_parts();
        let (load, _) = input.identity();
        let key = canonical_read_key(point, address, kind, &load);
        ATOMIC_LOADS_CACHE.with(|cache| {
            let cache = cache.borrow();
            let (CanonicalWordMemo::Word(WrittenWordSlot::Read(result, _)), charge) =
                cache.get(&key)?
            else {
                return None;
            };
            Some((value.with_memoized_narrow_read(result)?, charge.clone()))
        })
    })?;
    MemoCharge::hit(&charge);
    Some(stored)
}

/// Canonicalize a union view that already owns an exact 64-bit read. Only
/// checked read results cross back into storage through this entry point.
fn canonicalize_stored_wide_read(value: &StoredMemoryValue) -> Option<StoredMemoryValue> {
    use crate::instrumentation::{MemoCharge, without_charging};
    use crate::kernel::WrittenWordSlot;

    let carrier = MachineIntegerType::from_program_type(value.program_type())?;
    if !matches!(
        carrier,
        MachineIntegerType::Int64 | MachineIntegerType::UInt64
    ) {
        return None;
    }
    let input =
        StoredMachineTerm::from_written_read(carrier, value.written_machine_read()?.into_owned());
    let (_, read) = input.exact_written_read()?;
    let (point, address, kind) = read.written_read_parts();
    let (load, _) = read.identity();
    let key = canonical_read_key(point, address, kind, &load);
    if let Some(result) = atomic_load_memo_hit(&key, |slot| match slot {
        CanonicalWordMemo::Word(WrittenWordSlot::Produced(producer)) => {
            value.with_checked_machine_read(producer)
        }
        _ => None,
    }) {
        return result;
    }

    let (slot, charge) = MemoCharge::compute([], || {
        crate::instrumentation::measure_operation(
            "kernel",
            "canonical form",
            "canonicalize atomic loads: miss",
            || {
                #[cfg(test)]
                ATOMIC_CANONICALIZATION_TERM_VISITS.with(|visits| visits.set(visits.get() + 1));
                canonicalize_root_read(point, address, kind, &load)
                    .map(|result| result.atomic_memo_slot())
                    .unwrap_or_else(|| {
                        CanonicalWordMemo::Word(WrittenWordSlot::Produced(input.clone()))
                    })
            },
        )
    });
    let result = match &slot {
        CanonicalWordMemo::Word(WrittenWordSlot::Produced(producer)) => {
            value.with_checked_machine_read(producer)
        }
        _ => None,
    };
    without_charging(|| {
        ATOMIC_LOADS_CACHE.with(|cache| cache.borrow_mut().insert(key, (slot, charge)));
    });
    result
}

type DeepMemoryCacheKey = (SharedMemory, Option<(usize, usize, usize, usize, usize)>);

thread_local! {
    static DEEP_MEMORY_CACHE: std::cell::RefCell<
        std::collections::HashMap<DeepMemoryCacheKey, SymbolicMemory>,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    static ATOMIC_LOADS_CACHE: std::cell::RefCell<
        std::collections::HashMap<
            CanonicalWordKey,
            (CanonicalWordMemo, std::rc::Rc<crate::instrumentation::MemoCharge>),
        >,
    > = std::cell::RefCell::new(std::collections::HashMap::new());
    #[cfg(test)]
    static ATOMIC_CANONICALIZATION_TERM_VISITS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_atomic_canonicalization_term_visits() {
    ATOMIC_CANONICALIZATION_TERM_VISITS.with(|visits| visits.set(0));
}

#[cfg(test)]
pub(crate) fn atomic_canonicalization_term_visits() -> usize {
    ATOMIC_CANONICALIZATION_TERM_VISITS.with(std::cell::Cell::get)
}

#[cfg(test)]
pub(crate) fn atomic_canonicalization_keeps_owned_uint64(term: &OldMachineTerm) -> bool {
    atomic_canonicalization_keeps_owned_read(term, MachineIntegerType::UInt64)
}

#[cfg(test)]
pub(crate) fn atomic_canonicalization_keeps_owned_read(
    term: &OldMachineTerm,
    carrier: MachineIntegerType,
) -> bool {
    let CanonicalWordInput::Rewrite(Some(key)) = canonical_word_key(term) else {
        return false;
    };
    ATOMIC_LOADS_CACHE.with(|cache| {
        matches!(cache.borrow().get(&key),
            Some((CanonicalWordMemo::Retained(value) | CanonicalWordMemo::Word(crate::kernel::WrittenWordSlot::Produced(value)), _))
                if value.format() == carrier && !value.has_written_output())
    })
}

pub(crate) fn clear_canonical_form_caches() {
    DEEP_MEMORY_CACHE.with(|cache| cache.borrow_mut().clear());
    ATOMIC_LOADS_CACHE.with(|cache| cache.borrow_mut().clear());
    // The resource tracker's per-state version memos are canonical-form
    // caches too: they answer which point a term's name embeds.
    crate::kernel::resource_tracker::clear_version_memos();
}

/// A canonicalization memo stores a complete transformed output. Equal words
/// may share the scalar projection only when their selected producers agree.
#[derive(Clone, Eq, PartialEq, Hash)]
pub(in crate::kernel) enum CanonicalWordKey {
    Atom(ScalarAtom),
    SelectedAtom(ScalarAtom, CanonicalSource),
    Syntax(ScalarStorageKey, Vec<CanonicalSource>),
    /// A compound retained root canonicalized without export, by its
    /// identity. Its `Syntax` sources would need the compatibility word's
    /// shape, so it does not share the written word's slot; a read inside it
    /// still shares its read's slot.
    Root(CanonicalSource),
}

#[derive(Clone)]
pub(in crate::kernel) enum CanonicalSource {
    Read(ProgramPoint, Address),
    Address(Address, Option<crate::kernel::effective_type::CAccessClass>),
    Count(SharedPureApplication),
    Root(KernelTerm),
}

// The enclosing key owns each handle while its local identity is in use.
#[derive(Eq, PartialEq, Hash)]
enum SourceIdentity<'a, R> {
    Read(R, usize),
    Address(
        usize,
        &'a Option<crate::kernel::effective_type::CAccessClass>,
    ),
    Count(usize),
    Root(u64),
}

impl CanonicalSource {
    fn identity(&self) -> SourceIdentity<'_, impl Eq + Hash + '_> {
        match self {
            Self::Read(point, address) => SourceIdentity::Read(
                point.written_read_key(),
                address.shared().written_handle_id(),
            ),
            Self::Address(address, class) => {
                SourceIdentity::Address(address.shared().written_handle_id(), class)
            }
            Self::Count(application) => SourceIdentity::Count(application.payload_id()),
            Self::Root(root) => SourceIdentity::Root(root.id()),
        }
    }
}
impl PartialEq for CanonicalSource {
    fn eq(&self, other: &Self) -> bool {
        self.identity() == other.identity()
    }
}
impl Eq for CanonicalSource {}
impl Hash for CanonicalSource {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.identity().hash(state)
    }
}

pub(in crate::kernel) enum CanonicalWordInput {
    Unchanged,
    Rewrite(Option<CanonicalWordKey>),
}

fn canonical_read_key(
    point: &ProgramPoint,
    address: &Address,
    kind: LoadKind,
    load: &Load,
) -> CanonicalWordKey {
    CanonicalWordKey::SelectedAtom(
        ScalarAtom::Read(load.clone(), kind),
        CanonicalSource::Read(point.clone(), address.clone()),
    )
}

pub(in crate::kernel) fn canonical_written_read_key(read: &WrittenMachineRead) -> CanonicalWordKey {
    let (point, address, kind) = read.written_read_parts();
    canonical_read_key(point, address, kind, read.borrowed_identity().0)
}

pub(in crate::kernel) fn canonical_word_key(term: &OldMachineTerm) -> CanonicalWordInput {
    use CanonicalWordInput::{Rewrite, Unchanged};
    if let Some(atom) = ScalarAtom::native(term) {
        let source = match term {
            OldMachineTerm::MemoryLoad(point, cell, kind) => {
                return Rewrite(Some(canonical_read_key(
                    point.point(),
                    cell.address(),
                    *kind,
                    cell.load(),
                )));
            }
            OldMachineTerm::PureApplicationCount(app) => CanonicalSource::Count(app.clone()),
            OldMachineTerm::SharedLeaf(leaf) => CanonicalSource::Root(leaf.root().clone()),
            OldMachineTerm::RetainedVariable(variable) => {
                CanonicalSource::Root(variable.root().clone())
            }
            _ => return Rewrite(Some(CanonicalWordKey::Atom(atom))),
        };
        return Rewrite(Some(CanonicalWordKey::SelectedAtom(atom, source)));
    }
    if SharedMachineIntegerTerm::read_free_arithmetic_depth(term).is_some() {
        return Unchanged;
    }
    let mut sources = Vec::new();
    if !shallow_canonical_sources(term, &mut sources) {
        return Rewrite(None);
    }
    Rewrite(Some(CanonicalWordKey::Syntax(
        ScalarStorageKey::native(term),
        sources,
    )))
}

/// Recursive `Hash` and `Eq` implementations make a whole-term cache key
/// unsafe at arbitrary depth. This iterative preflight controls only whether
/// memoization is used. Shared address indices are retained children whose
/// keys hash by identity; this preflight does not reopen their expressions.
/// The remaining explicit native term and offset structure determines depth.
#[cfg(test)]
pub(crate) fn term_is_shallow_structural_cache_key(term: &OldMachineTerm) -> bool {
    shallow_canonical_sources(term, &mut Vec::new())
}

const MAX_RECURSIVE_KEY_DEPTH: usize = 256;

fn shallow_canonical_sources(term: &OldMachineTerm, sources: &mut Vec<CanonicalSource>) -> bool {
    enum Node<'a> {
        Term(&'a OldMachineTerm, usize),
        Condition(&'a StoredConditionTerm, usize),
        Offset(&'a AddressOffset, usize),
    }
    let mut pending = vec![Node::Term(term, 1)];
    while let Some(node) = pending.pop() {
        let depth = match node {
            Node::Term(_, depth) | Node::Condition(_, depth) | Node::Offset(_, depth) => depth,
        };
        if depth > MAX_RECURSIVE_KEY_DEPTH {
            return false;
        }
        if let Node::Condition(condition, _) = &node
            && let Some(root) = condition.root()
        {
            sources.push(CanonicalSource::Root(root.clone()));
        }
        match node {
            Node::Term(term, depth) => match term {
                OldMachineTerm::SharedLeaf(leaf) => {
                    sources.push(CanonicalSource::Root(leaf.root().clone()))
                }
                OldMachineTerm::RetainedVariable(variable) => {
                    sources.push(CanonicalSource::Root(variable.root().clone()))
                }
                OldMachineTerm::RetainedLiteral(_) => {}
                OldMachineTerm::MemoryLoad(point, pointer, _) => {
                    sources.push(CanonicalSource::Read(
                        point.point().clone(),
                        pointer.address().clone(),
                    ));
                    pending.push(Node::Offset(&pointer.offset, depth + 1));
                }
                OldMachineTerm::IntegerAddress(pointer, class) => {
                    sources.push(CanonicalSource::Address(
                        pointer.as_ref().clone(),
                        class.class(),
                    ));
                    pending.push(Node::Offset(&pointer.offset, depth + 1));
                }
                OldMachineTerm::RetainedBinary { left, right, .. } => {
                    sources.push(CanonicalSource::Root(left.root().clone()));
                    sources.push(CanonicalSource::Root(right.root().clone()));
                }
                OldMachineTerm::RetainedUnary(unary) => {
                    sources.push(CanonicalSource::Root(unary.root()));
                }
                OldMachineTerm::FloatArithmetic(operation) => pending.extend(
                    operation
                        .written_operands()
                        .rev()
                        .map(|operand| Node::Term(operand, depth + 1)),
                ),
                OldMachineTerm::Cast { value, .. } => {
                    pending.push(Node::Term(value, depth + 1));
                }
                OldMachineTerm::BoolCast { value, .. } => {
                    // A cached rewrite keyed by semantic call identity could return
                    // a different producer's argument descriptors, even inside a cast.
                    if value.root().is_some() && value.operand_view().is_bool_value_form() {
                        return false;
                    }
                    pending.push(Node::Condition(value, depth + 1));
                }
                OldMachineTerm::If {
                    condition,
                    then_term,
                    else_term,
                } => {
                    pending.push(Node::Term(else_term, depth + 1));
                    pending.push(Node::Term(then_term, depth + 1));
                    if condition.root().is_some() && condition.operand_view().is_bool_value_form() {
                        return false;
                    }
                    pending.push(Node::Condition(condition, depth + 1));
                }
                OldMachineTerm::RangeFold {
                    start,
                    end,
                    initial,
                    body,
                    ..
                } => {
                    pending.push(Node::Term(body, depth + 1));
                    pending.push(Node::Term(initial, depth + 1));
                    pending.push(Node::Term(end, depth + 1));
                    pending.push(Node::Term(start, depth + 1));
                }
                OldMachineTerm::PureFunctionApplication { arguments, .. } => {
                    pending.extend(
                        arguments
                            .iter()
                            .map(|argument| Node::Term(argument, depth + 1)),
                    );
                }
                OldMachineTerm::PureApplicationCount(application) => {
                    sources.push(CanonicalSource::Count(application.clone()))
                }
                OldMachineTerm::IntegerToMachine { value, .. } => {
                    sources.push(CanonicalSource::Root(value.root().clone()))
                }
                OldMachineTerm::ClickFunctionApplication { .. }
                | OldMachineTerm::AlgebraicMatch { .. } => return false,
            },
            Node::Condition(condition, _) if condition.producer_view().constant().is_some() => {}
            Node::Condition(condition, depth)
                if let Some((_, [left, right])) =
                    condition.written_machine_predicate_operands() =>
            {
                pending.push(Node::Term(right, depth + 1));
                pending.push(Node::Term(left, depth + 1));
            }
            Node::Condition(condition, depth)
                if let Some(predicate) = condition.producer_view().float_predicate() =>
            {
                for operand in predicate.operands().rev() {
                    pending.push(Node::Term(
                        operand.written_operand().expect("float operand"),
                        depth + 1,
                    ));
                }
            }
            Node::Condition(condition, depth) => {
                // Structural equality omits address declarations and Boolean call
                // descriptors. Rebuild those guards from the queried producer.
                let Some([left, right]) = condition.operand_view().written_offset_operands() else {
                    return false;
                };
                pending.push(Node::Offset(right, depth + 1));
                pending.push(Node::Offset(left, depth + 1));
            }
            Node::Offset(offset, depth) => match offset.view() {
                OffsetView::Constant(_) | OffsetView::Variable(_) => {}
                OffsetView::Add(left, right) => {
                    pending.push(Node::Offset(right, depth + 1));
                    pending.push(Node::Offset(left, depth + 1));
                }
                // Scaled indices hash by retained identity, including legacy
                // operands; they add no recursive native-key depth.
                OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. } => {}
            },
        }
    }
    true
}

/// A cache of canonical forms that lives for one operation, such as one
/// equality rewrite, and is dropped when it ends. Canonicalizing a term
/// records the canonical form of each of its integer operation subterms at
/// both stages of `canonical_term` (the deep load walk and read selection),
/// so canonicalizing such a subterm again inside the same operation looks it
/// up instead of walking it again. Each stage walks a subterm the same way
/// wherever it meets it: read selection returns a read-free term unchanged
/// before its walk starts, so its walk, and every lookup, only meets a term
/// the walk rebuilds node by node. A hit therefore returns exactly what the
/// walk would. The cache is scoped to one
/// operation, so a hit costs a lookup without making the work depend on what
/// ran before it, unlike a cache that outlives a function's verification.
pub(in crate::kernel) struct CanonicalFormScope {
    owner: bool,
}

type CanonicalFormKey = (
    crate::kernel::MachineBinaryOp,
    crate::kernel::MachineIntegerType,
    u64,
    u64,
);

#[derive(Default)]
struct CanonicalFormCaches {
    loads: std::collections::HashMap<CanonicalFormKey, OldMachineTerm>,
    selected: std::collections::HashMap<CanonicalFormKey, OldMachineTerm>,
}

thread_local! {
    static CANONICAL_FORM_SCOPE: std::cell::RefCell<Option<CanonicalFormCaches>> =
        const { std::cell::RefCell::new(None) };
}

/// Which of the scope's two stages a cache entry belongs to.
#[derive(Clone, Copy)]
pub(in crate::kernel) enum CanonicalFormStage {
    Loads,
    Selected,
}

impl CanonicalFormScope {
    /// Opens a scope unless one is already open; the scope that opened the
    /// cache drops it.
    pub(in crate::kernel) fn enter() -> Self {
        let owner = CANONICAL_FORM_SCOPE.with(|scope| {
            let mut scope = scope.borrow_mut();
            let owner = scope.is_none();
            if owner {
                *scope = Some(CanonicalFormCaches::default());
            }
            owner
        });
        Self { owner }
    }

    /// The key of an integer operation, by its operands' identities; other
    /// terms are not cached.
    fn key(term: &OldMachineTerm) -> Option<CanonicalFormKey> {
        let OldMachineTerm::RetainedBinary {
            op,
            format,
            left,
            right,
        } = term
        else {
            return None;
        };
        Some((*op, *format, left.root().id(), right.root().id()))
    }

    /// Whether `term` would be cached by an open scope.
    pub(in crate::kernel) fn records(term: &OldMachineTerm) -> bool {
        CANONICAL_FORM_SCOPE.with(|scope| scope.borrow().is_some()) && Self::key(term).is_some()
    }

    /// The canonical form `stage` recorded for `term` in the open scope.
    pub(in crate::kernel) fn lookup(
        stage: CanonicalFormStage,
        term: &OldMachineTerm,
    ) -> Option<OldMachineTerm> {
        let key = Self::key(term)?;
        let hit = CANONICAL_FORM_SCOPE.with(|scope| {
            let scope = scope.borrow();
            let caches = scope.as_ref()?;
            match stage {
                CanonicalFormStage::Loads => caches.loads.get(&key),
                CanonicalFormStage::Selected => caches.selected.get(&key),
            }
            .cloned()
        })?;
        crate::instrumentation::record_deterministic_work(1);
        Some(hit)
    }

    /// Records the canonical form `stage` computed for `term`.
    pub(in crate::kernel) fn record(
        stage: CanonicalFormStage,
        term: &OldMachineTerm,
        canonical: &OldMachineTerm,
    ) {
        let Some(key) = Self::key(term) else {
            return;
        };
        CANONICAL_FORM_SCOPE.with(|scope| {
            if let Some(caches) = scope.borrow_mut().as_mut() {
                match stage {
                    CanonicalFormStage::Loads => caches.loads.insert(key, canonical.clone()),
                    CanonicalFormStage::Selected => caches.selected.insert(key, canonical.clone()),
                };
            }
        });
    }

    #[cfg(test)]
    pub(crate) fn is_open() -> bool {
        CANONICAL_FORM_SCOPE.with(|scope| scope.borrow().is_some())
    }
}

impl Drop for CanonicalFormScope {
    fn drop(&mut self) {
        if self.owner {
            CANONICAL_FORM_SCOPE.with(|scope| scope.borrow_mut().take());
        }
    }
}

enum AtomicCanonicalizationTask<'a> {
    Visit(&'a OldMachineTerm),
    VisitCondition(&'a crate::kernel::StoredConditionTerm),
    VisitOffset(&'a AddressOffset),
    RebuildBinary(BitvectorBinaryOp),
    RebuildUnary(BitvectorUnaryOp),
    RebuildConditionBinary(BitvectorComparisonOp),
    RebuildFloatCondition(FloatCondition<FloatOperandView<'a>>, usize),
    RebuildAddressOffsetEqual,
    RebuildAddressEqual {
        left_block: AddressBase,
        right_block: AddressBase,
    },
    RebuildOffsetAdd,
    RebuildIf,
    RebuildRangeFold {
        accumulator: Variable,
        item: Variable,
    },
    RebuildPureFunction {
        name: String,
        argument_count: usize,
    },
    /// Records the result of the subterm just rebuilt in the open
    /// [`CanonicalFormScope`].
    Record(&'a OldMachineTerm),
}

pub(in crate::kernel) enum CanonicalReadValue {
    Written(OldMachineTerm),
    /// A read-free integer producer already canonical in its written form.
    RetainedOperand(StoredMachineTerm),
    RetainedRead(MachineIntegerType, WrittenMachineRead),
}

pub(in crate::kernel) enum CanonicalWordMemo {
    Word(crate::kernel::WrittenWordSlot),
    Retained(StoredMachineTerm),
}

impl CanonicalWordMemo {
    pub(in crate::kernel) fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Word(slot) => slot.written(),
            Self::Retained(value) => value.old_form(),
        }
    }
}

impl CanonicalWordMemo {
    /// The value an integer read key's slot holds, in either memo. In the
    /// structural memo only a read's own structural pass writes under a read
    /// key: the written path keys a rewritten word by its syntax, and a bare
    /// written read resolves through [`canonicalize_root_read`], whose
    /// values are roots. In the selection memo only
    /// [`crate::kernel::eval::canonical_selected_read_value`] writes a
    /// versioned read's key. So the slot is a retained root or a read.
    pub(in crate::kernel) fn root_read_value(&self) -> RootReadValue {
        use crate::kernel::WrittenWordSlot;
        let read = |read: &WrittenMachineRead| {
            let carrier = read
                .borrowed_identity()
                .1
                .written_integer_format()
                .expect("an integer read key");
            RootReadValue::Read(carrier, read.clone())
        };
        match self {
            Self::Retained(value) => RootReadValue::Operand(
                value
                    .root()
                    .cloned()
                    .expect("a read key's retained value is a root"),
            ),
            Self::Word(WrittenWordSlot::Read(selected, _)) => read(selected),
            Self::Word(WrittenWordSlot::Produced(producer)) => {
                let (carrier, selected) = producer
                    .exact_written_read()
                    .expect("a read key's produced value is a read");
                RootReadValue::Produced(carrier, selected.into_owned())
            }
            Self::Word(_) => unreachable!("a read key holds a root or a read"),
        }
    }
}

/// A read's value after the structural pass: a retained machine-integer
/// root, or the read it selects (itself when nothing resolves it).
pub(in crate::kernel) enum RootReadValue {
    Operand(KernelTerm),
    /// A read the chain followed to, memoized as a bare read slot.
    Read(MachineIntegerType, WrittenMachineRead),
    /// A stored cell's checked wide or count producer's read, memoized as
    /// that producer.
    Produced(MachineIntegerType, WrittenMachineRead),
}

impl RootReadValue {
    fn operand(value: StoredMachineTerm) -> Self {
        Self::Operand(
            value
                .root()
                .cloned()
                .expect("a retained stored value is a root"),
        )
    }

    /// The written path's value for the same read.
    pub(in crate::kernel) fn into_canonical(self) -> CanonicalReadValue {
        match self {
            Self::Operand(root) => CanonicalReadValue::RetainedOperand(
                StoredMachineTerm::from_root(root).expect("a machine-integer root"),
            ),
            Self::Read(carrier, read) | Self::Produced(carrier, read) => {
                CanonicalReadValue::RetainedRead(carrier, read)
            }
        }
    }

    /// The selection memo's slot for this value.
    pub(in crate::kernel) fn selected_memo_slot(&self) -> CanonicalWordMemo {
        match self {
            Self::Operand(root) => CanonicalWordMemo::Retained(
                StoredMachineTerm::from_root(root.clone()).expect("a machine-integer root"),
            ),
            Self::Read(_, read) | Self::Produced(_, read) => CanonicalWordMemo::Word(
                crate::kernel::WrittenWordSlot::Read(read.clone(), std::sync::OnceLock::new()),
            ),
        }
    }

    fn atomic_memo_slot(&self) -> CanonicalWordMemo {
        match self {
            Self::Operand(root) => CanonicalWordMemo::Retained(
                StoredMachineTerm::from_root(root.clone()).expect("a machine-integer root"),
            ),
            // A followed read keeps the bare read slot a narrow union view
            // takes from the memo; a checked producer keeps its producer.
            Self::Read(_, read) => CanonicalWordMemo::Word(crate::kernel::WrittenWordSlot::Read(
                read.clone(),
                std::sync::OnceLock::new(),
            )),
            Self::Produced(carrier, read) => CanonicalWordMemo::Word(
                StoredMachineTerm::from_written_read(*carrier, read.clone()).into(),
            ),
        }
    }

    fn read_parts(&self) -> Option<(&ProgramPoint, &Address, LoadKind, Load)> {
        let (Self::Read(_, read) | Self::Produced(_, read)) = self else {
            return None;
        };
        let (point, address, kind) = read.written_read_parts();
        Some((point, address, kind, read.identity().0))
    }
}

impl CanonicalReadValue {
    pub(in crate::kernel) fn into_word(self) -> OldMachineTerm {
        match self {
            Self::Written(word) => word,
            Self::RetainedOperand(value) => value.old_form().clone(),
            Self::RetainedRead(_, read) => read.into_word(),
        }
    }

    fn atomic_memo_slot(&self) -> CanonicalWordMemo {
        match self {
            Self::RetainedOperand(value) => CanonicalWordMemo::Retained(value.clone()),
            Self::RetainedRead(carrier, read) => CanonicalWordMemo::Word(
                StoredMachineTerm::from_written_read(*carrier, read.clone()).into(),
            ),
            Self::Written(word) => CanonicalWordMemo::Word(word.clone().into()),
        }
    }
}

/// The stored whole slice supplies its own count producer. Only a completed
/// SliceCount read can carry a checked load through this path.
fn exact_stored_slice_count(stored: &StoredMemoryValue) -> Option<WrittenMachineRead> {
    if !stored.program_type().is_slice_pointer()
        || stored.byte_width() != crate::kernel::WIDE_POINTER_BYTE_WIDTH
    {
        return None;
    }
    stored
        .value()
        .shared_pointer()?
        .element_count_root()?
        .slice_count_read()
}

fn plain_canonical_read_operand(
    operand: Option<(MachineIntegerType, MachineOperandView<'_>)>,
) -> Option<StoredMachineTerm> {
    let (carrier, MachineOperandView::Shared(root)) = operand? else {
        return None;
    };
    if carrier.format().bits() > 64 {
        return None;
    }
    root.plain_word_depth()?;
    // A stored expression takes the structural pass once even without
    // reads: the legacy decoder normalizes literals at every written parent.
    let canonical =
        canonicalize_retained_tree(root, |_, _, _| None, RetainedTreeMode::StoredArithmetic)?;
    StoredMachineTerm::from_root(canonical)
}

/// Resolve exact reads in a stored expression when every input comes from a
/// matching, read-free cell or has no stored replacement. Such a read still
/// receives comparison selection in the next pass.
fn canonicalize_stored_integer_expression(
    operand: Option<(MachineIntegerType, MachineOperandView<'_>)>,
) -> Option<StoredMachineTerm> {
    let (carrier, MachineOperandView::Shared(root)) = operand? else {
        return None;
    };
    if carrier.format().bits() > 64 || !root.has_machine_reads() {
        return None;
    }
    let resolve = |read: &WrittenMachineRead, carrier, _| {
        let (point, address, kind) = read.written_read_parts();
        // Only inspect a cell where the structural pass leaves the address
        // alone. Scaled legacy indices can require their own read walk.
        if !matches!(address.offset.view(), OffsetView::Constant(_)) {
            return None;
        }
        if point.is_entry_read() {
            return Some(CanonicalReadValue::RetainedRead(carrier, read.clone()));
        }
        let memory = point.seen_memory();
        // Compact run decoding can name a fresh load. A tentative walk
        // inspects only already-stored cells so a fallback has no side effects.
        let cells = &memory.memory().cells;
        let Some(cell) = cells.concrete().get(address) else {
            return (!cells.contains_key(address))
                .then(|| CanonicalReadValue::RetainedRead(carrier, read.clone()));
        };
        if cell.has_pointer_integer_payload()
            || LoadKind::of_type(cell.program_type()) != Some(kind)
        {
            return None;
        }
        let value = plain_canonical_read_operand(cell.value().written_machine())?;
        (value.format() == carrier).then_some(CanonicalReadValue::RetainedOperand(value))
    };
    StoredMachineTerm::from_root(canonicalize_retained_tree(
        root,
        resolve,
        RetainedTreeMode::StoredArithmetic,
    )?)
}

/// Select surviving reads after the structural pass: the selection pass of
/// the root walk, using the same selection policy as a standalone read.
pub(in crate::kernel) fn select_stored_integer_expression(
    root: &KernelTerm,
    select: impl FnMut(&WrittenMachineRead, MachineIntegerType, RootStage) -> Option<CanonicalReadValue>,
) -> KernelTerm {
    if root.plain_word_depth().is_some() {
        return root.clone();
    }
    canonicalize_root_at_stage(root, RootStage::Selection, select)
}

/// A stored cell's retained value after the structural pass: a bare read
/// stays a read, for the caller to follow; any other root takes the root
/// walk's structural pass.
fn structural_cell_root(root: &KernelTerm) -> RootReadValue {
    let read_value = |term: &KernelTerm| {
        let read = term.held_written_machine_read()?;
        let carrier = read.borrowed_identity().1.written_integer_format()?;
        Some(RootReadValue::Read(carrier, read.into_owned()))
    };
    if let Some(read) = read_value(root) {
        return read;
    }
    let walked = structural_root(root);
    read_value(&walked).unwrap_or(RootReadValue::Operand(walked))
}

/// Decode the cell at the selected address. A checked read producer can
/// supply its count or ordinary 64-bit result without exporting the cell.
fn canonical_read_cell_value(
    memory: &SymbolicMemory,
    pointer: &Address,
    kind: LoadKind,
) -> Option<RootReadValue> {
    if let Some(stored) = memory.cells.concrete().get(pointer) {
        if kind == LoadKind::SliceCount {
            if let Some(read) = exact_stored_slice_count(stored) {
                return Some(RootReadValue::Produced(MachineIntegerType::UInt64, read));
            }
        } else if let Some(carrier @ (MachineIntegerType::Int64 | MachineIntegerType::UInt64)) =
            MachineIntegerType::from_program_type(stored.program_type())
            && LoadKind::of_type(carrier.program_type()) == Some(kind)
            && let Some(read) = stored.written_machine_read()
        {
            let (point, _, read_kind) = read.written_read_parts();
            if read_kind == kind && point.read_version_id().is_some() {
                return Some(RootReadValue::Produced(carrier, read.clone().into_owned()));
            }
        }
    }
    let cell = memory.cells.get_retained(pointer)?;
    if !cell.is_pointer_integer()
        && LoadKind::of_type(cell.program_type()) == Some(kind)
        && let Some(value) = plain_canonical_read_operand(cell.written_machine())
            .or_else(|| canonicalize_stored_integer_expression(cell.written_machine()))
    {
        return Some(RootReadValue::operand(value));
    }
    // A character read of a one-byte cell of the other signedness reads
    // the same bits (`LoadKind::read_cell`).
    let cell = kind.read_cell(&cell.into_native())?;
    if let Some(value) = plain_canonical_read_operand(cell.written_integer_operand()) {
        return Some(RootReadValue::operand(value));
    }
    let root = match &cell {
        ProgramValue::Int64(word) => word.operand_root(),
        ProgramValue::UInt64(word) => word.operand_root(),
        ProgramValue::Int32(word) => word.operand_root(),
        ProgramValue::UInt32(word) => word.operand_root(),
        ProgramValue::Int16(word) => word.operand_root(),
        ProgramValue::UInt16(word) => word.operand_root(),
        ProgramValue::Int8(word) => word.operand_root(),
        ProgramValue::UInt8(word) => word.operand_root(),
        _ => return None,
    };
    Some(structural_cell_root(root))
}

fn canonicalize_root_read(
    point: &ProgramPoint,
    address: &Address,
    kind: LoadKind,
    load: &Load,
) -> Option<RootReadValue> {
    let resolve = |point: &ProgramPoint, address: &Address, kind, load: &Load| {
        if point.is_entry_read() {
            return None;
        }
        let memory = point.seen_memory();
        let canonical = canonicalize_pointer_loads(address);
        let cell_value = |pointer| {
            canonical_read_cell_value(memory.memory(), pointer, kind).filter(|value| {
                !value
                    .read_parts()
                    .is_some_and(|(_, _, candidate_kind, candidate)| {
                        candidate_kind == kind && &candidate == load
                    })
            })
        };
        cell_value(&canonical).or_else(|| cell_value(address))
    };
    let mut value = resolve(point, address, kind, load)?;
    loop {
        let Some((point, address, kind, load)) = value.read_parts() else {
            return Some(value);
        };
        let Some(next) = resolve(point, address, kind, &load) else {
            return Some(value);
        };
        value = next;
    }
}

/// Whether two reads have one comparison form. An integer read is a
/// machine-integer root and takes the root walk; a float or algebraic read
/// has no root form yet. Reads of an integer and a non-integer kind are
/// reads of two kinds, never one value.
fn reads_have_one_canonical_value(left: &WrittenMachineRead, right: &WrittenMachineRead) -> bool {
    let root = |read: &WrittenMachineRead, carrier| {
        crate::kernel::eval::canonical_root(&KernelTerm::from_owned_machine_read(
            carrier,
            read.clone(),
        ))
    };
    match (
        left.borrowed_identity().1.written_integer_format(),
        right.borrowed_identity().1.written_integer_format(),
    ) {
        (Some(left_carrier), Some(right_carrier)) => {
            let left = root(left, left_carrier);
            let right = root(right, right_carrier);
            MachineOperandView::Shared(&left)
                .same_predicate_operand(MachineOperandView::Shared(&right))
        }
        // TODO(M5-delete): X root node for a float or algebraic read
        (None, None) => {
            crate::kernel::canonical_term(&left.clone().into_word())
                == crate::kernel::canonical_term(&right.clone().into_word())
        }
        _ => false,
    }
}

fn canonical_read_values_equal(left: &WrittenMachineRead, right: &WrittenMachineRead) -> bool {
    let (left_point, left_address, left_kind) = left.written_read_parts();
    let (right_point, right_address, right_kind) = right.written_read_parts();
    reads_have_one_canonical_value(left, right)
        && left_address == right_address
        && left_kind == right_kind
        && !crate::kernel::reasoning::loads_lack_recorded_equality(
            left_point,
            right_point,
            left_address,
            left_kind,
        )
}

#[test]
fn decoded_canonical_integer_atoms_stay_retained_in_both_memos() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    for (format, value) in [
        (
            MachineIntegerType::Int32,
            ProgramValue::Int32(RetainedInt32::literal(13)),
        ),
        (MachineIntegerType::UInt64, ProgramValue::uint64_literal(29)),
    ] {
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let cell = SymbolicMemory::global_pointer("canonical-atom");
        let entry = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("global:canonical-atom", 8))
            .begin_function_entry_memory();
        let stored = entry
            .clone()
            .with_memory(entry.memory().clone().store(cell.clone(), value.clone()));
        let read =
            KernelMemoryRead::at(stored.program_point().for_exact_read(), &cell).written_read(kind);
        let key = canonical_written_read_key(&read);
        let exports = KernelTermExport::machine_export_count();
        for actual in [
            canonicalize_atomic_written_read(&read, &key, format).into_canonical(),
            canonicalize_atomic_written_read(&read, &key, format).into_canonical(),
            crate::kernel::eval::canonical_selected_read_value(&read).unwrap(),
            crate::kernel::eval::canonical_selected_read_value(&read).unwrap(),
        ] {
            let CanonicalReadValue::RetainedOperand(operand) = actual else {
                panic!("decoded cell atom should retain its written producer");
            };
            assert_eq!(operand.format(), format);
            let (_, expected) = value.written_integer_operand().unwrap();
            assert!(operand.operand_view().same_predicate_operand(expected));
            assert!(!operand.has_written_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let legacy = canonicalize_atomic_loads(&read.into_word());
        let (_, expected) = value.written_integer_operand().unwrap();
        assert!(MachineOperandView::Old(&legacy).same_predicate_operand(expected));
    }
}

#[test]
fn decoded_canonical_integer_expression_stays_retained_in_both_memos() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt32;
    let kind = LoadKind::UInt32;
    let variable = KernelTerm::variable(KernelType::Program(format.program_type()), Variable(9152));
    let inner = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [
            variable,
            KernelTerm::machine_word(MachineIntegerType::Int32, 13),
        ],
    );
    let root =
        KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [inner.clone(), inner]);
    let value = ProgramValue::from_word32_root(&root).expect("typed UInt32 expression");
    let cell = SymbolicMemory::global_pointer("canonical-expression");
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("global:canonical-expression", 8))
        .begin_function_entry_memory();
    let stored = entry
        .clone()
        .with_memory(entry.memory().clone().store(cell.clone(), value));
    let read =
        KernelMemoryRead::at(stored.program_point().for_exact_read(), &cell).written_read(kind);
    let key = canonical_written_read_key(&read);
    let exports = KernelTermExport::machine_export_count();
    let actual = [
        canonicalize_atomic_written_read(&read, &key, format).into_canonical(),
        canonicalize_atomic_written_read(&read, &key, format).into_canonical(),
        crate::kernel::eval::canonical_selected_read_value(&read).unwrap(),
        crate::kernel::eval::canonical_selected_read_value(&read).unwrap(),
    ];
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for result in &actual {
        let CanonicalReadValue::RetainedOperand(operand) = result else {
            panic!("decoded compound should retain its written producer");
        };
        assert_eq!(operand.format(), format);
        assert!(!operand.has_written_output());
        let KernelTermNode::MachineBinary { arguments, .. } = operand.root().unwrap().node() else {
            panic!("outer addition must stay written");
        };
        assert_eq!(arguments[0], arguments[1]);
        let KernelTermNode::MachineBinary { arguments, .. } = arguments[0].node() else {
            panic!("inner addition must stay written");
        };
        assert_eq!(arguments[1], KernelTerm::machine_word(format, 13));
    }
    let legacy = canonicalize_atomic_loads_deep(&read.into_word());
    for result in actual {
        assert_eq!(result.into_word(), legacy);
    }
}

#[test]
fn stored_integer_expression_resolves_selected_inputs_without_export() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::of_type(format.program_type()).unwrap();
    let source = SymbolicMemory::global_pointer("nested-canonical-source");
    let target = source.offset_by_bytes(8);
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("global:nested-canonical-source", 16))
        .begin_function_entry_memory();
    let source_state = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .store(source.clone(), ProgramValue::uint64_literal(13)),
    );
    let read = |state: &ExecutionState, address: &Address| {
        KernelMemoryRead::at(state.program_point().for_exact_read(), address).written_read(kind)
    };
    let build = |input| {
        let operand = KernelTerm::from_owned_machine_read(format, input);
        KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [operand.clone(), operand])
    };
    let root = build(read(&source_state, &source));
    let stored = source_state.clone().with_memory(
        source_state
            .memory()
            .clone()
            .store(source.clone(), ProgramValue::uint64_literal(29))
            .store_retained(target.clone(), ExecutionValue::Shared(root.clone())),
    );
    let outer = read(&stored, &target);
    let key = canonical_written_read_key(&outer);
    let exports = KernelTermExport::machine_export_count();
    let results = [
        canonicalize_atomic_written_read(&outer, &key, format).into_canonical(),
        canonicalize_atomic_written_read(&outer, &key, format).into_canonical(),
        crate::kernel::eval::canonical_selected_read_value(&outer).unwrap(),
        crate::kernel::eval::canonical_selected_read_value(&outer).unwrap(),
    ];
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let expected = KernelTerm::machine_word(format, 13);
    for result in &results {
        let CanonicalReadValue::RetainedOperand(operand) = result else {
            panic!("a stored sum of resolved reads stays retained");
        };
        assert!(!operand.has_written_output());
        let KernelTermNode::MachineBinary { arguments, .. } = operand.root().unwrap().node() else {
            panic!("the stored addition stays written");
        };
        assert_eq!(arguments, &[expected.clone(), expected.clone()]);
    }
    let written = KernelTermExport::condition_machine_operand(&root).unwrap();
    let legacy = canonicalize_atomic_loads_deep(&written);
    for result in results {
        assert_eq!(result.into_word(), legacy);
    }

    let unresolved = build(read(&entry, &source));
    let stored = stored.clone().with_memory(
        stored
            .memory()
            .clone()
            .store_retained(target.clone(), ExecutionValue::Shared(unresolved.clone())),
    );
    let outer = read(&stored, &target);
    let key = canonical_written_read_key(&outer);
    let exports = KernelTermExport::machine_export_count();
    let atomic =
        [(); 2].map(|_| canonicalize_atomic_written_read(&outer, &key, format).into_canonical());
    let selected =
        [(); 2].map(|_| crate::kernel::eval::canonical_selected_read_value(&outer).unwrap());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    for result in atomic.iter().chain(&selected) {
        let CanonicalReadValue::RetainedOperand(operand) = result else {
            panic!("a stored sum with an unresolved exact read stays retained");
        };
        assert!(!operand.has_written_output());
    }
    let written = KernelTermExport::condition_machine_operand(&unresolved).unwrap();
    let legacy_atomic = canonicalize_atomic_loads_deep(&written);
    let legacy_selected = crate::kernel::canonical_term(&written);
    for result in atomic {
        assert_eq!(result.into_word(), legacy_atomic);
    }
    for result in selected {
        assert_eq!(result.into_word(), legacy_selected);
    }
}

#[test]
fn retained_arithmetic_canonicalizes_one_read_and_preserves_the_other() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::of_type(format.program_type()).unwrap();
    let cell = SymbolicMemory::global_pointer("canonical-arithmetic");
    let other = cell.offset_by_bytes(8);
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("global:canonical-arithmetic", 16))
        .begin_function_entry_memory();
    let stored = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .store(cell.clone(), ProgramValue::uint64_literal(13)),
    );
    let read = |state: &ExecutionState, address: &Address| {
        KernelMemoryRead::at(state.program_point().for_exact_read(), address).written_read(kind)
    };
    let left = read(&stored, &cell);
    let right = read(&entry, &other);
    let sum = KernelTerm::machine_binary_shared(
        format,
        MachineBinaryOp::Add,
        [left.clone(), right.clone()].map(|read| KernelTerm::from_owned_machine_read(format, read)),
    );
    let output = canonicalize_retained_arithmetic(&sum, structural_arithmetic_read)
        .expect("retained arithmetic");
    let KernelTermNode::MachineBinary { arguments, .. } = output.node() else {
        panic!("the addition must stay written");
    };
    assert_eq!(arguments[0], KernelTerm::machine_word(format, 13));
    let held = arguments[1].held_written_machine_read().unwrap();
    assert!(canonical_written_read_key(&held) == canonical_written_read_key(&right));

    let legacy =
        canonicalize_atomic_loads_deep(&KernelTermExport::condition_machine_operand(&sum).unwrap());
    assert_eq!(
        KernelTermExport::condition_machine_operand(&output).unwrap(),
        legacy
    );
    let selected = canonicalize_retained_arithmetic(&sum, |read, _| {
        crate::kernel::eval::canonical_selected_read_value(read)
    })
    .expect("selected arithmetic");
    let written = KernelTermExport::condition_machine_operand(&sum).unwrap();
    assert_eq!(
        KernelTermExport::condition_machine_operand(&selected).unwrap(),
        crate::kernel::canonical_term(&written)
    );
}

#[test]
fn retained_casts_and_conditionals_keep_the_legacy_written_operands() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    let narrow = MachineIntegerType::UInt32;
    let wide = MachineIntegerType::Int64;
    let kind = LoadKind::of_type(narrow.program_type()).unwrap();
    let cell = SymbolicMemory::global_pointer("canonical-cast");
    let entry = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("global:canonical-cast", 8))
        .begin_function_entry_memory();
    let stored = entry.clone().with_memory(entry.memory().clone().store(
        cell.clone(),
        ProgramValue::UInt32(RetainedUInt32::literal(u32::MAX.into())),
    ));
    let read =
        KernelMemoryRead::at(stored.program_point().for_exact_read(), &cell).written_read(kind);
    let read = KernelTerm::from_owned_machine_read(narrow, read);
    let cast = KernelTerm::machine_cast_shared(
        MachineCastSpelling::Int64FromUInt32,
        narrow,
        wide,
        read.clone(),
    );
    let guard = KernelTerm::variable(KernelType::Bool, Variable(985_184));
    let conditional = KernelTerm::machine_if_shared(
        wide,
        [guard.clone(), cast, KernelTerm::machine_word(wide, 1)],
    );
    let sum = KernelTerm::machine_binary_shared(
        narrow,
        MachineBinaryOp::Add,
        [read, KernelTerm::int32_literal(3)],
    );
    let arithmetic_guard = KernelTerm::boolean_comparison_raw(
        narrow,
        CompareRelation::LessThan,
        [sum.clone(), KernelTerm::machine_word(narrow, 4)],
    );
    let narrowed = KernelTerm::machine_cast_shared(
        MachineCastSpelling::Generic,
        narrow,
        MachineIntegerType::UInt8,
        sum.clone(),
    );
    let guarded_cast = KernelTerm::machine_if_shared(
        MachineIntegerType::UInt8,
        [
            arithmetic_guard,
            narrowed,
            KernelTerm::machine_word(MachineIntegerType::UInt8, 0),
        ],
    );
    for input in [&conditional, &sum, &guarded_cast] {
        let written = KernelTermExport::condition_machine_operand(input).unwrap();
        let structural = canonicalize_retained_arithmetic(input, structural_arithmetic_read)
            .expect("retained structural operand");
        let selected = canonicalize_retained_arithmetic(input, |read, _| {
            crate::kernel::eval::canonical_selected_read_value(read)
        })
        .expect("retained selected operand");
        assert_eq!(
            KernelTermExport::condition_machine_operand(&structural).unwrap(),
            canonicalize_atomic_loads_deep(&written)
        );
        assert_eq!(
            KernelTermExport::condition_machine_operand(&selected).unwrap(),
            crate::kernel::canonical_term(&written)
        );
    }
}

#[test]
fn selected_wide_canonical_equality_requires_a_complete_recorded_read() {
    use crate::kernel::{ExecutionState, KernelMemoryRead, VerificationSession};

    let _session = VerificationSession::enter();
    let cell = SymbolicMemory::global_pointer("canonical-wide-read");
    let initial = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block("global:canonical-wide-read", 16))
        .begin_function_entry_memory();
    let word = |n| ProgramValue::uint64_literal(n);
    let stored = initial
        .clone()
        .with_memory(initial.memory().clone().store(cell.clone(), word(u64::MAX)));
    let neighbour = stored.clone().with_memory(
        stored
            .memory()
            .clone()
            .store(cell.offset_by_bytes(8), word(42)),
    );
    let overlapping =
        stored
            .clone()
            .with_memory(stored.memory().clone().store_invalidating_with_context(
                cell.offset_by_bytes(4),
                crate::kernel::test_terms::int32_literal_value(0),
                &PureFactContext::new(),
            ));
    let kind = LoadKind::of_type(ProgramType::UInt64).expect("wide word");
    let read = |state: &ExecutionState| {
        KernelMemoryRead::at(state.program_point().for_exact_read(), &cell).written_read(kind)
    };
    let origin = read(&stored);
    let preserved = read(&neighbour);
    let changed = read(&overlapping);
    assert!(stored.memory().cells.concrete().get(&cell).is_some());
    assert!(overlapping.memory().cells.concrete().get(&cell).is_none());
    let native_origin = origin.clone().into_word();
    for (read, expected) in [(preserved, true), (changed, false)] {
        let native_read = read.clone().into_word();
        let same_native = crate::kernel::canonical_term(&native_origin)
            == crate::kernel::canonical_term(&native_read)
            && !crate::kernel::reasoning::load_equality_lacks_recorded_evidence(
                (&native_origin).into(),
                (&native_read).into(),
            );
        assert_eq!(same_native, expected);
        assert_eq!(canonical_read_values_equal(&origin, &read), expected);
        assert_eq!(
            wide_loads_have_same_canonical_value(&native_origin, &native_read),
            expected,
        );
    }
}

/// Compare only the two named wide reads, retaining their kind and recorded
/// history. Do not route wide arithmetic through the int32 equality graph.
pub(crate) fn wide_loads_have_same_canonical_value(
    left: &OldMachineTerm,
    right: &OldMachineTerm,
) -> bool {
    let read = |term: &OldMachineTerm| {
        if let Some(variable) = term.written_variable() {
            crate::kernel::eval::registered_load_origin_read_for_variable(variable)
        } else if matches!(term, OldMachineTerm::MemoryLoad(..)) {
            WrittenMachineRead::from_word(term.clone()).ok()
        } else {
            None
        }
    };
    let (Some(left), Some(right)) = (read(left), read(right)) else {
        return false;
    };
    let kind = LoadKind::of_type(ProgramType::UInt64).expect("wide word read kind");
    left.borrowed_identity().1 == kind
        && right.borrowed_identity().1 == kind
        && canonical_read_values_equal(&left, &right)
}

/// Check a wide read against its recorded value under explicitly selected
/// premises. The typed memory walk must preserve the complete eight-byte
/// access across every effect; it cannot infer a value from a partial store.
pub(crate) fn wide_read_has_recorded_value<'a>(
    left: impl Into<MachineOperandView<'a>>,
    right: impl Into<MachineOperandView<'a>>,
    assumptions: &PureFactContext,
) -> bool {
    let operands = [left.into(), right.into()];
    let compatibility = operands.map(|operand| {
        let MachineOperandView::Shared(root) = operand else {
            return None;
        };
        let plain_word = matches!(
            root.ty(),
            KernelType::Program(ProgramType::Int64 | ProgramType::UInt64)
        );
        let selected_read = operand
            .written_read_parts()
            .is_some_and(|(point, _, _)| point.read_version_id().is_some());
        let atom = matches!(
            root.node(),
            KernelTermNode::Variable(_)
                | KernelTermNode::MachineLiteral(_)
                | KernelTermNode::IntegerAddress { .. }
        );
        // Other expressions can hide a legacy head (for example, a captured
        // call argument). Keep the existing projection for those producers.
        (!(plain_word && (selected_read || atom))).then(|| operand.written_predicate_operand())
    });
    let [left, right] = std::array::from_fn(|i| {
        compatibility[i]
            .as_deref()
            .map_or(operands[i], MachineOperandView::Old)
    });
    let written_read = |operand| match operand {
        MachineOperandView::Old(word @ OldMachineTerm::MemoryLoad(..)) => {
            WrittenMachineRead::from_word(word.clone()).ok()
        }
        MachineOperandView::Old(_) => None,
        MachineOperandView::Shared(root) => {
            let (point, pointer, kind) = operand.written_read_parts()?;
            let stored = StoredMachineTerm::from_root(root.clone())?;
            if let Some((_, read)) = stored.exact_written_read() {
                return Some(read.into_owned());
            }
            Some(crate::kernel::KernelMemoryRead::at(point.clone(), pointer).written_read(kind))
        }
    };
    let origin = |operand: MachineOperandView<'_>| {
        if let Some(variable) = operand.variable() {
            return crate::kernel::eval::registered_load_origin_read_for_variable(variable);
        }
        let read = crate::kernel::eval::scalar_read_observation(operand)?;
        Some(
            read.origin
                .unwrap_or(read.point)
                .symbolic_scalar_read_descriptor(&read.pointer, read.kind),
        )
    };
    let left_read = written_read(left);
    let right_read = written_read(right);
    let left_origin = origin(left);
    let right_origin = origin(right);
    // A load identity can occur in several model arms. A producer records
    // the complete load expression it just named, independently of the name's
    // first live origin. Check those selected observations, then retain the
    // original route for facts whose earlier origin is the useful one.
    let latest = |operand: MachineOperandView<'_>, read| {
        if let Some(variable) = operand.variable() {
            return crate::kernel::eval::latest_wide_load_read(variable);
        }
        let read = read?;
        crate::kernel::eval::latest_scalar_read_observation(&read).or(Some(read))
    };
    let latest_left = latest(left, left_read);
    let latest_right = latest(right, right_read);
    if (latest_left
        .as_ref()
        .is_some_and(|load| Some(load) != left_origin.as_ref())
        || latest_right
            .as_ref()
            .is_some_and(|load| Some(load) != right_origin.as_ref()))
        && wide_read_observations_have_value(
            left,
            right,
            latest_left.as_ref().or(left_origin.as_ref()),
            latest_right.as_ref().or(right_origin.as_ref()),
            assumptions,
        )
    {
        return true;
    }
    wide_read_observations_have_value(
        left,
        right,
        left_origin.as_ref(),
        right_origin.as_ref(),
        assumptions,
    )
}

fn wide_read_observations_have_value(
    left: MachineOperandView<'_>,
    right: MachineOperandView<'_>,
    left_origin: Option<&WrittenMachineRead>,
    right_origin: Option<&WrittenMachineRead>,
    assumptions: &PureFactContext,
) -> bool {
    if left_origin.is_none() && right_origin.is_none() {
        return false;
    }
    if left_origin
        .iter()
        .chain(right_origin.iter())
        .any(|read| read.written_read_parts().2 != LoadKind::Bits64)
    {
        return false;
    }
    // Wide reads do not enter the int32 congruence graph. Two spellings of
    // one address can nevertheless read the same eight bytes: first check
    // the selected pointer equality, then retain both reads' memory history.
    // A cached read may name an earlier state than its surface expression,
    // so a shared current state is sufficient but not necessary.
    if let (
        Some((left_point, left_pointer, LoadKind::Bits64)),
        Some((right_point, right_pointer, LoadKind::Bits64)),
    ) = (
        left_origin.map(WrittenMachineRead::written_read_parts),
        right_origin.map(WrittenMachineRead::written_read_parts),
    ) && crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
        left_pointer,
        right_pointer,
        assumptions,
    ) && (left_point == right_point
        || wide_reads_share_a_version(left_point, left_pointer, right_point, right_pointer))
    {
        return true;
    }
    let stored_value_matches = |read: Option<&WrittenMachineRead>,
                                other: MachineOperandView<'_>| {
        let Some(read) = read else {
            return false;
        };
        // The touch index names the step that last changed the read's eight
        // bytes; only that step's complete store, or the shown cell, gives
        // the value. No older step is consulted.
        let (point, pointer, kind) = read.written_read_parts();
        let version = point.unchanged_since(pointer, 8);
        let value = version_read_value(point, pointer, kind, 8, assumptions);
        // Compare only a complete typed word in the current native-width graph.
        let equal = value
            .as_ref()
            .map(ProgramValue::numeric_value)
            .and_then(ProgramValue::written_integer_operand)
            .is_some_and(|(carrier, operand)| {
                matches!(
                    carrier,
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64
                ) && assumptions.equality_graph.are_uint64_equal(operand, other)
            });
        READ_RESOLUTION_DIAGNOSTICS.with(|slot| {
            if let Some(diagnostics) = slot.borrow_mut().as_mut() {
                if diagnostics.len() >= 16 {
                    return;
                }
                let reason = touch_version_reason(version.as_ref(), 8);
                let query = StoredConditionTerm::written_read_equality(
                    MachineIntegerType::Int64,
                    read,
                    other,
                );
                diagnostics.push(ReadResolutionDiagnostic {
                    query,
                    producer: point.seen_memory(),
                    version: version.map(|version| version.seen_memory()),
                    reason,
                    recovered: value,
                    expected: match other {
                        MachineOperandView::Old(word) => StoredMachineTerm::from_written_word(
                            MachineIntegerType::UInt64,
                            word.clone(),
                        ),
                        MachineOperandView::Shared(root) => StoredMachineTerm::from_root(
                            root.with_machine_observation_type(MachineIntegerType::UInt64),
                        )
                        .expect("admitted wide machine operand"),
                    },
                    equal,
                });
            }
        });
        equal
    };
    stored_value_matches(left_origin, right) || stored_value_matches(right_origin, left)
}

/// Whether two reads of one cell's `bytes`, made at `left` and `right`
/// through equal pointers, see one version of it in the touch index: one
/// recorded change, or one read's version is the state the other read is
/// made of.
fn wide_reads_share_a_version(
    left: &ProgramPoint,
    left_pointer: &Address,
    right: &ProgramPoint,
    right_pointer: &Address,
) -> bool {
    let left_version = left.unchanged_since(left_pointer, 8);
    let right_version = right.unchanged_since(right_pointer, 8);
    if let (Some(a), Some(b)) = (&left_version, &right_version)
        && same_version(a, b)
    {
        return true;
    }
    left_version.is_some_and(|version| version.seen_memory() == right.seen_memory())
        || right_version.is_some_and(|version| version.seen_memory() == left.seen_memory())
}

/// What the step the touch index names as a read's version did to the read's
/// `bytes`, for the read-resolution diagnostic.
fn touch_version_reason(version: Option<&ProgramPoint>, bytes: u32) -> &'static str {
    let Some(version) = version else {
        return "the read has no path point";
    };
    let Some(step) = version.seen_memory().derivation() else {
        return "no step changed these bytes";
    };
    match step.as_ref() {
        MemoryDerivation::Store { value, .. } if value.byte_width() >= bytes => {
            "a store of the whole cell"
        }
        MemoryDerivation::CellsSeeded { run, .. } if run.value_width() >= bytes => {
            "a store of the whole cell"
        }
        MemoryDerivation::Store { .. }
        | MemoryDerivation::CellsSeeded { .. }
        | MemoryDerivation::RepresentationWrite { .. }
        | MemoryDerivation::ObjectInitializationRecorded { .. } => "a narrower store to the cell",
        MemoryDerivation::CallHavoc { .. } | MemoryDerivation::LoopHavoc { .. } => {
            "a call or loop havoc"
        }
        MemoryDerivation::BranchJoin { .. } => "a branch join where the arms differ",
        MemoryDerivation::HeapAllocated { .. }
        | MemoryDerivation::HeapFreed { .. }
        | MemoryDerivation::ContractAllocationRetired { .. }
        | MemoryDerivation::LocalLifetimeEnded { .. } => {
            "an allocation or lifetime change of the object"
        }
        _ => "no step changed these bytes",
    }
}

/// A read of at most four bytes whose recorded stored value is `other`, read
/// from its touch-index version as the 64-bit rule above reads it, against the
/// cited conditions only. The store a frame ends at must write the read's whole
/// width: `t[j + 1] = 0` under a cited `j == 2` is the value `t[3]` reads.
pub(crate) fn narrow_read_has_recorded_value<'a>(
    left: impl Into<MachineOperandView<'a>>,
    right: impl Into<MachineOperandView<'a>>,
    assumptions: &PureFactContext,
) -> bool {
    let operands = [left.into(), right.into()];
    let selected_read = |operand: MachineOperandView<'_>| {
        operand
            .written_read_parts()
            .is_some_and(|(point, _, _)| point.read_version_id().is_some())
    };
    let compatibility = operands.map(|operand| {
        let MachineOperandView::Shared(root) = operand else {
            return None;
        };
        let small_word = matches!(
            root.ty(),
            KernelType::Program(
                ProgramType::Int8
                    | ProgramType::UInt8
                    | ProgramType::Int16
                    | ProgramType::UInt16
                    | ProgramType::Int32
                    | ProgramType::UInt32
            )
        );
        let atom = matches!(
            root.node(),
            KernelTermNode::Variable(_) | KernelTermNode::MachineLiteral(_)
        );
        // Other producers use their existing written projection.
        let supported = small_word
            && (atom
                || selected_read(operand)
                || operand
                    .narrow_widening32_operand()
                    .is_some_and(|(source, read)| {
                        read.written_read_parts().is_some_and(|(point, _, kind)| {
                            point.read_version_id().is_some()
                                && LoadKind::of_type(source.program_type()) == Some(kind)
                        })
                    }));
        (!supported).then(|| operand.written_predicate_operand())
    });
    let [mut left, mut right] = std::array::from_fn(|i| {
        compatibility[i]
            .as_deref()
            .map_or(operands[i], MachineOperandView::Old)
    });
    // Identical conversions preserve equality of the selected raw reads.
    // Signed narrow reads are represented by an unsigned read wrapped in
    // a machine conversion. Walk only the two explicitly named terms.
    fn unary(
        operand: MachineOperandView<'_>,
    ) -> Option<(BitvectorUnaryOp, MachineOperandView<'_>)> {
        if let MachineOperandView::Old(word) = operand {
            return word
                .as_unary()
                .map(|(op, child)| (op, MachineOperandView::Old(child)));
        }
        operand.cast().map(|(spelling, from, to, child)| {
            (BitvectorUnaryOp::Cast { spelling, from, to }, child)
        })
    }
    while let (Some((left_op, left_value)), Some((right_op, right_value))) =
        (unary(left), unary(right))
    {
        if left_op != right_op {
            break;
        }
        crate::instrumentation::record_deterministic_work(1);
        left = left_value;
        right = right_value;
    }
    // A read compared through its 32-bit widening (as C promotes it) has
    // its stored value compared through the same widening.
    let stored_value_matches = |term: MachineOperandView<'_>, other: MachineOperandView<'_>| {
        let (term, widening) = match unary(term) {
            Some((
                BitvectorUnaryOp::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                },
                value,
            )) if crate::kernel::is_narrow_widening32(source, destination) => {
                (value, Some((source, destination)))
            }
            _ => (term, None),
        };
        let named = term
            .variable()
            .and_then(crate::kernel::eval::registered_load_origin_read_for_variable);
        let Some((point, pointer, kind)) = named
            .as_ref()
            .map(WrittenMachineRead::written_read_parts)
            .or_else(|| term.written_read_parts())
        else {
            return false;
        };
        if !matches!(
            kind,
            LoadKind::Int8 | LoadKind::UInt8 | LoadKind::Int16 | LoadKind::UInt16 | LoadKind::Int32
        ) {
            return false;
        }
        let Some(value) = version_read_value(point, pointer, kind, kind.byte_width(), assumptions)
        else {
            return false;
        };
        let word = match &value {
            ProgramValue::Bool(word) => word.operand_view(),
            value => {
                let Some((format, operand)) = value.written_integer_operand() else {
                    return false;
                };
                if format.format().bits() > 32 {
                    return false;
                }
                operand
            }
        };
        // The same promotion applies to the recovered word. Its source is
        // narrower than 32 bits, so only a literal at the root can fold.
        let widened;
        let (word, format) = match (widening, kind) {
            (Some((source, destination)), _) => {
                crate::instrumentation::record_deterministic_work(1);
                widened = if let Some(constant) = word
                    .written_literal()
                    .and_then(|literal| literal.constant_at(source))
                {
                    KernelTerm::written_machine_literal(
                        destination,
                        constant.convert_modulo(destination.format()).bits(),
                    )
                } else {
                    KernelTerm::machine_cast_shared(
                        MachineCastSpelling::Generic,
                        source,
                        destination,
                        KernelTerm::retained_machine_operand(source, word),
                    )
                };
                (
                    MachineOperandView::Shared(&widened),
                    MachineIntegerType::Int32,
                )
            }
            (None, LoadKind::Int8) => (word, MachineIntegerType::Int8),
            (None, LoadKind::UInt8) => (word, MachineIntegerType::UInt8),
            (None, LoadKind::Int16) => (word, MachineIntegerType::Int16),
            (None, LoadKind::UInt16) => (word, MachineIntegerType::UInt16),
            (None, _) => (word, MachineIntegerType::Int32),
        };
        word.same_predicate_operand(other)
            || assumptions.decide_boolean_operand(
                StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    [word, other],
                )
                .producer_view(),
            ) == Some(true)
    };
    stored_value_matches(left, right) || stored_value_matches(right, left)
}

/// Whether the read of `value_type` at `pointer` in `memory`, at `point`,
/// is of written bytes: the step the touch index names as the last change of
/// them stored the read's whole width, read against the cited conditions
/// only ([`version_read_value`]).
pub(crate) fn read_is_of_a_recorded_store(
    memory: &SymbolicMemory,
    point: &crate::kernel::program_point::PathLink,
    pointer: &Address,
    value_type: ProgramType,
    assumptions: &PureFactContext,
) -> bool {
    let Some(kind) = LoadKind::of_type(value_type) else {
        return false;
    };
    let point = ProgramPoint::of_fact(memory, point);
    let bytes = kind.byte_width();
    let Some(version) = point.unchanged_since(pointer, bytes) else {
        return false;
    };
    matches!(
        version.seen_memory().derivation().as_deref(),
        Some(MemoryDerivation::Store { .. })
    ) && version_read_value(&point, pointer, kind, bytes, assumptions).is_some()
}

/// Deep, assumption-free canonical form for a term: every load resolves its
/// cached cell or canonicalizes its state and pointer, at every depth,
/// including inside conditionals, folds, and pointer offsets. Two forms
/// of the same value produced from different memory states canonicalize
/// identically whenever the difference is representational. The walk is
/// over the term and the values its loads resolve to, each recorded before
/// the state that holds it, so it is finite with no depth cut.
pub(super) fn canonicalize_atomic_loads_deep(term: &OldMachineTerm) -> OldMachineTerm {
    let mut tasks = vec![AtomicCanonicalizationTask::Visit(term)];
    let mut results = Vec::new();
    let mut condition_results = Vec::new();
    let mut offset_results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            AtomicCanonicalizationTask::Visit(term) => {
                #[cfg(test)]
                ATOMIC_CANONICALIZATION_TERM_VISITS.with(|visits| visits.set(visits.get() + 1));
                if let OldMachineTerm::MemoryLoad(point, cell, kind) = term {
                    let word =
                        canonicalize_root_read(point.point(), cell.address(), *kind, cell.load())
                            .map_or_else(
                                || term.clone(),
                                |value| value.into_canonical().into_word(),
                            );
                    results.push(word);
                    continue;
                }
                match term {
                    OldMachineTerm::SharedLeaf(_) => results.push(term.clone()),
                    OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {
                        results.push(term.clone())
                    }
                    OldMachineTerm::IntegerAddress(_, _) => results.push(term.clone()),
                    OldMachineTerm::If {
                        condition,
                        then_term,
                        else_term,
                    } => {
                        tasks.push(AtomicCanonicalizationTask::RebuildIf);
                        tasks.push(AtomicCanonicalizationTask::Visit(else_term));
                        tasks.push(AtomicCanonicalizationTask::Visit(then_term));
                        tasks.push(AtomicCanonicalizationTask::VisitCondition(condition));
                    }
                    OldMachineTerm::RangeFold {
                        start,
                        end,
                        initial,
                        accumulator,
                        item,
                        body,
                    } => {
                        tasks.push(AtomicCanonicalizationTask::RebuildRangeFold {
                            accumulator: *accumulator,
                            item: *item,
                        });
                        tasks.push(AtomicCanonicalizationTask::Visit(body));
                        tasks.push(AtomicCanonicalizationTask::Visit(initial));
                        tasks.push(AtomicCanonicalizationTask::Visit(end));
                        tasks.push(AtomicCanonicalizationTask::Visit(start));
                    }
                    OldMachineTerm::PureFunctionApplication { name, arguments } => {
                        tasks.push(AtomicCanonicalizationTask::RebuildPureFunction {
                            name: name.clone(),
                            argument_count: arguments.len(),
                        });
                        for argument in arguments.iter().rev() {
                            tasks.push(AtomicCanonicalizationTask::Visit(argument));
                        }
                    }
                    // A `Bool`'s cast is kept as built, as the `Bool` forms are.
                    OldMachineTerm::ClickFunctionApplication { .. }
                    | OldMachineTerm::PureApplicationCount(_)
                    | OldMachineTerm::AlgebraicMatch { .. }
                    | OldMachineTerm::BoolCast { .. }
                    | OldMachineTerm::IntegerToMachine { .. } => results.push(term.clone()),
                    term => match (term.as_binary(), term.as_unary()) {
                        (Some((op, left, right)), _) => {
                            if let Some(canonical) =
                                CanonicalFormScope::lookup(CanonicalFormStage::Loads, term)
                            {
                                results.push(canonical);
                                continue;
                            }
                            if CanonicalFormScope::records(term) {
                                tasks.push(AtomicCanonicalizationTask::Record(term));
                            }
                            tasks.push(AtomicCanonicalizationTask::RebuildBinary(op));
                            tasks.push(AtomicCanonicalizationTask::Visit(right));
                            tasks.push(AtomicCanonicalizationTask::Visit(left));
                        }
                        (_, Some((op, value))) => {
                            tasks.push(AtomicCanonicalizationTask::RebuildUnary(op));
                            tasks.push(AtomicCanonicalizationTask::Visit(value));
                        }
                        _ => unreachable!("every other variant has its own arm"),
                    },
                }
            }
            AtomicCanonicalizationTask::VisitCondition(field)
                if field.producer_view().is_bool_value_form()
                    || field.producer_view().constant().is_some()
                    || field.operand_view().pointer_values().is_some()
                    || field.producer_view().is_integer_comparison()
                    || field.operand_view().algebraic_equality().is_some() =>
            {
                condition_results.push(field.clone())
            }
            AtomicCanonicalizationTask::VisitCondition(field)
                if let Some((op, [left, right])) = field.written_machine_predicate_operands() =>
            {
                tasks.push(AtomicCanonicalizationTask::RebuildConditionBinary(op));
                tasks.push(AtomicCanonicalizationTask::Visit(right));
                tasks.push(AtomicCanonicalizationTask::Visit(left));
            }
            AtomicCanonicalizationTask::VisitCondition(field)
                if let Some(predicate) = field.producer_view().float_predicate() =>
            {
                tasks.push(AtomicCanonicalizationTask::RebuildFloatCondition(
                    predicate,
                    results.len(),
                ));
                tasks.extend(predicate.operands().rev().map(|operand| {
                    AtomicCanonicalizationTask::Visit(
                        operand.written_operand().expect("float operand"),
                    )
                }));
            }
            AtomicCanonicalizationTask::VisitCondition(field)
                if let Some([left, right]) = field.operand_view().written_offset_operands() =>
            {
                tasks.push(AtomicCanonicalizationTask::RebuildAddressOffsetEqual);
                tasks.push(AtomicCanonicalizationTask::VisitOffset(right));
                tasks.push(AtomicCanonicalizationTask::VisitOffset(left));
            }
            AtomicCanonicalizationTask::VisitCondition(field)
                if let Some([left, right]) = field.operand_view().written_address_operands() =>
            {
                tasks.push(AtomicCanonicalizationTask::RebuildAddressEqual {
                    left_block: left.base.clone(),
                    right_block: right.base.clone(),
                });
                tasks.push(AtomicCanonicalizationTask::VisitOffset(&right.offset));
                tasks.push(AtomicCanonicalizationTask::VisitOffset(&left.offset));
            }
            AtomicCanonicalizationTask::VisitCondition(field) => {
                condition_results.push(field.clone());
            }
            AtomicCanonicalizationTask::VisitOffset(offset) => match offset.view() {
                OffsetView::Constant(_) | OffsetView::Variable(_) => {
                    offset_results.push(offset.clone())
                }
                OffsetView::Add(left, right) => {
                    tasks.push(AtomicCanonicalizationTask::RebuildOffsetAdd);
                    tasks.push(AtomicCanonicalizationTask::VisitOffset(right));
                    tasks.push(AtomicCanonicalizationTask::VisitOffset(left));
                }
                OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. } => {
                    // A shared index retains its chosen read states. Its
                    // stored values are comparison evidence, not address syntax.
                    offset_results.push(offset.clone());
                }
            },
            // Integer operators and conversions are rebuilt as bare nodes;
            // float operators and the machine cast through their smart
            // constructors.
            AtomicCanonicalizationTask::Record(term) => {
                let canonical = results.last().expect("rebuilt subterm");
                CanonicalFormScope::record(CanonicalFormStage::Loads, term, canonical);
            }
            AtomicCanonicalizationTask::RebuildBinary(op) => {
                let right = results.pop().expect("visited right term");
                let left = results.pop().expect("visited left term");
                results.push(if op.is_float() {
                    op.build(left, right)
                } else {
                    op.build_raw(left, right)
                });
            }
            AtomicCanonicalizationTask::RebuildUnary(op) => {
                let value = results.pop().expect("visited unary term");
                let smart = op.is_float()
                    || matches!(
                        op,
                        BitvectorUnaryOp::Cast {
                            spelling: MachineCastSpelling::Generic,
                            ..
                        }
                    );
                results.push(if smart {
                    op.build(value)
                } else {
                    op.build_raw(value)
                });
            }
            AtomicCanonicalizationTask::RebuildConditionBinary(op) => {
                let right = results.pop().expect("visited right condition operand");
                let left = results.pop().expect("visited left condition operand");
                condition_results.push(
                    op.build_written([&left, &right].map(crate::kernel::MachineOperandView::Old)),
                );
            }
            AtomicCanonicalizationTask::RebuildFloatCondition(predicate, first) => {
                condition_results.push(predicate.rebuild_written(results.drain(first..)));
            }
            AtomicCanonicalizationTask::RebuildAddressOffsetEqual => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                condition_results.push(crate::kernel::StoredConditionTerm::written_offset_equal(
                    &left, &right,
                ));
            }
            AtomicCanonicalizationTask::RebuildAddressEqual {
                left_block,
                right_block,
            } => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                condition_results.push(crate::kernel::StoredConditionTerm::written_address_equal(
                    &Address::new(left_block, left),
                    &Address::new(right_block, right),
                ));
            }
            AtomicCanonicalizationTask::RebuildOffsetAdd => {
                let right = offset_results.pop().expect("visited right pointer offset");
                let left = offset_results.pop().expect("visited left pointer offset");
                offset_results.push(AddressOffset::add(left, right));
            }
            AtomicCanonicalizationTask::RebuildIf => {
                let else_term = results.pop().expect("visited else term");
                let then_term = results.pop().expect("visited then term");
                let condition = condition_results.pop().expect("visited condition");
                results.push(OldMachineTerm::If {
                    condition,
                    then_term: Box::new(then_term),
                    else_term: Box::new(else_term),
                });
            }
            AtomicCanonicalizationTask::RebuildRangeFold { accumulator, item } => {
                let body = results.pop().expect("visited fold body");
                let initial = results.pop().expect("visited fold initial value");
                let end = results.pop().expect("visited fold end");
                let start = results.pop().expect("visited fold start");
                results.push(OldMachineTerm::RangeFold {
                    start: Box::new(start),
                    end: Box::new(end),
                    initial: Box::new(initial),
                    accumulator,
                    item,
                    body: Box::new(body),
                });
            }
            AtomicCanonicalizationTask::RebuildPureFunction {
                name,
                argument_count,
            } => {
                let first = results.len() - argument_count;
                let arguments = results.split_off(first);
                results.push(OldMachineTerm::rebuild_pure_application(name, arguments));
            }
        }
    }
    assert_eq!(results.len(), 1, "canonicalization produces one term");
    assert!(condition_results.is_empty());
    assert!(offset_results.is_empty());
    results.pop().unwrap()
}

/// Rebuilds the offset's sums; every scaled index is a machine root and is kept.
pub(super) fn canonicalize_pointer_loads(pointer: &Address) -> Address {
    pointer.with_offset(map_written_offset_indices(&pointer.offset))
}

/// Rebuild sums iteratively without reopening shared indices or changing their read states.
pub(super) fn map_written_offset_indices(offset: &AddressOffset) -> AddressOffset {
    enum Task<'a> {
        Visit(&'a AddressOffset),
        RebuildAdd,
    }
    let mut tasks = vec![Task::Visit(offset)];
    let mut results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(offset) => match offset.view() {
                OffsetView::Constant(_) | OffsetView::Variable(_) => results.push(offset.clone()),
                OffsetView::Add(left, right) => {
                    tasks.push(Task::RebuildAdd);
                    tasks.push(Task::Visit(right));
                    tasks.push(Task::Visit(left));
                }
                OffsetView::Int32Scaled { .. } | OffsetView::Int64Scaled { .. } => {
                    // A shared index retains its chosen read states. Its
                    // stored values are comparison evidence, not address syntax.
                    results.push(offset.clone());
                }
            },
            Task::RebuildAdd => {
                let right = results.pop().expect("visited right offset");
                let left = results.pop().expect("visited left offset");
                results.push(AddressOffset::add(left, right));
            }
        }
    }
    results.pop().expect("canonicalization produces one offset")
}

/// Compares two condition facts operandwise under memory-resolution
/// equality, so forms that differ only in provably-irrelevant cached
/// cells compare equal.
pub(crate) fn program_condition_facts_equivalent_for_memory_resolution(
    left: &Proposition,
    right: &Proposition,
    assumptions: &PureFactContext,
) -> bool {
    let (Proposition::ConditionIs(left, left_value), Proposition::ConditionIs(right, right_value)) =
        (left, right)
    else {
        return false;
    };
    if left_value != right_value {
        return false;
    }
    let Some((left_format, left_relation, [a, b])) = left.producer_view().comparison() else {
        return false;
    };
    let Some((right_format, right_relation, [c, d])) = right.producer_view().comparison() else {
        return false;
    };
    if left_relation != right_relation {
        return false;
    }
    let compatible = match left_relation {
        CompareRelation::Equal => [left_format, right_format].into_iter().all(|format| {
            matches!(
                format,
                MachineIntegerType::Int32 | MachineIntegerType::UInt32
            )
        }),
        CompareRelation::LessThan
        | CompareRelation::LessEqual
        | CompareRelation::GreaterThan
        | CompareRelation::GreaterEqual => {
            left_format == MachineIntegerType::Int32 && right_format == MachineIntegerType::Int32
        }
    };
    compatible
        && int32_operand_values_equal_for_memory_resolution(a, c, assumptions)
        && int32_operand_values_equal_for_memory_resolution(b, d, assumptions)
}

#[cfg(test)]
mod condition_fact_graph_equivalence_tests {
    use super::*;
    use crate::kernel::test_terms::{
        folded_add, int32_literal, int32_var, root_condition, scale_int32_root,
    };

    fn var(id: u64) -> KernelTerm {
        int32_var(Variable(id))
    }

    fn less_than(left: KernelTerm, right: KernelTerm) -> Proposition {
        Proposition::condition_is(root_condition::signed_less_than(left, right), true)
    }

    #[test]
    fn condition_fact_operands_use_graph_with_state_scope() {
        let _session = crate::kernel::VerificationSession::enter();
        let before =
            crate::kernel::intern_memory(SymbolicMemory::new().with_block("fact-graph", 8));
        let pointer = |index| Address::new("fact-graph".into(), scale_int32_root(index, 4));
        let load = |memory: &SharedMemory, index| {
            int32_var(crate::kernel::load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
                &pointer(index),
                crate::kernel::LoadKind::Int32,
                4,
                &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            ))
        };
        let (a, b) = (var(91), var(92));
        let after = crate::kernel::intern_memory(before.memory().clone().store(
            pointer(b.clone()),
            crate::kernel::test_terms::int32_literal_value(9),
        ));
        let sum = |value| folded_add(value, int32_literal(1));
        let source = less_than(sum(load(&before, a.clone())), var(93));
        let target = less_than(sum(load(&before, b.clone())), var(93));
        let later = less_than(sum(load(&after, b.clone())), var(93));
        let premise = root_condition::int32_equal(a, b.clone());
        let parent = PureFactContext::new();
        let branch = parent.clone().assume_condition_field(premise.clone(), true);
        let _scope = branch.enter_id_scope();

        PureFactContext::reset_bitvector_equality_index_fact_visits();
        assert!(program_condition_facts_equivalent_for_memory_resolution(
            &source, &target, &branch,
        ));
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &source, &later, &branch,
        ));
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &source, &target, &parent,
        ));
        let false_target = Proposition::condition_is(
            root_condition::signed_less_than(sum(load(&before, b.clone())), var(93)),
            false,
        );
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &source,
            &false_target,
            &branch,
        ));
        let equal_target = Proposition::condition_is(
            root_condition::int32_equal(sum(load(&before, b.clone())), var(93)),
            true,
        );
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &source,
            &equal_target,
            &branch,
        ));
        let right_premise = root_condition::int32_equal(var(93), var(94));
        let both = branch.clone().assume_condition_field(right_premise, true);
        let target_right = less_than(sum(load(&before, b.clone())), var(94));
        assert!(program_condition_facts_equivalent_for_memory_resolution(
            &source,
            &target_right,
            &both,
        ));
        let equal_source = Proposition::condition_is(
            root_condition::int32_equal(sum(load(&before, var(91))), var(93)),
            true,
        );
        let equal_target = Proposition::condition_is(
            root_condition::uint32_equal(sum(load(&before, b.clone())), var(94)),
            true,
        );
        assert!(program_condition_facts_equivalent_for_memory_resolution(
            &equal_source,
            &equal_target,
            &both,
        ));
        let reversed_target = Proposition::condition_is(
            root_condition::uint32_equal(var(94), sum(load(&before, b))),
            true,
        );
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &equal_source,
            &reversed_target,
            &both,
        ));
        assert!(!program_condition_facts_equivalent_for_memory_resolution(
            &source,
            &target_right,
            &branch,
        ));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../scaling_tests/kernel/memory_history/condition_fact_graph_equivalence_tests.rs"
        );
    }
}

/// Exports each certified store as the condition fact its record proves:
/// loading the stored pointer from the post-store memory yields the stored
/// value. These are execution-certified equations usable by check.
pub(crate) fn certified_store_equations(
    facts: &(impl ExecutionFactSource + ?Sized),
) -> Vec<Proposition> {
    facts
        .fact_iter()
        .filter_map(|fact| {
            fact.certified_store_equation()
                .map(|equation| equation.as_ref().clone())
        })
        .collect()
}

/// Construct the value equation from this one store's operands at admission.
/// Later consumers reuse the retained equation instead of naming its read again.
#[cfg(test)]
pub(super) fn store_value_equation(
    after: &SymbolicMemory,
    pointer: &Address,
    value: &ProgramValue,
) -> Option<Proposition> {
    store_value_equation_at(&ProgramPoint::of_memory(after), pointer, value)
}

pub(super) fn store_value_equation_at(
    after: &ProgramPoint,
    pointer: &Address,
    value: &ProgramValue,
) -> Option<Proposition> {
    if let ProgramValue::Pointer(value) = value
        && matches!(value.program_type(), ProgramType::FunctionPointer(_))
    {
        // The producer knows this exact store's value. Retain its read equation;
        // registration relates aliases by congruence, without looking in cells.
        let read = Pointer::new(
            Address::loaded_value_at(after, pointer),
            value.program_type(),
        );
        return Some(Proposition::condition_is(
            StoredConditionTerm::reduced_pointer_equal(&read, value),
            true,
        ));
    }
    let (format, stored_bits) = match value.numeric_value() {
        ProgramValue::Bool(term) => (MachineIntegerType::UInt8, term.operand_view()),
        value => value.written_integer_operand()?,
    };
    // What the store wrote is the read of its own kind there,
    // equated at the stored value's format. Bool uses its byte carrier.
    let kind = LoadKind::of_value(value)?;
    Some(store_machine_equation_at(
        after,
        pointer,
        format,
        kind,
        value.byte_width(),
        stored_bits,
    ))
}

pub(super) fn store_machine_equation_at(
    after: &ProgramPoint,
    pointer: &Address,
    format: MachineIntegerType,
    kind: LoadKind,
    byte_width: u32,
    stored_bits: MachineOperandView<'_>,
) -> Proposition {
    // The store wrote a cell of the value's width; the read naming it
    // records that width as it is built.
    // For an indexed store, publish the same typed read that ordinary
    // lowering selects at the written point.
    let read = if let Some(version) = after.indexed_integer_version(pointer, kind)
        && version.read_version_id() == after.id()
    {
        crate::kernel::eval::scalar_read_for_exact_cell_at(&version, pointer, kind, byte_width)
    } else {
        crate::kernel::eval::canonical_form_of_load_at(after, pointer.clone(), kind)
    };
    // Use the language comparison constructor as well as its width:
    // 64/128-bit equality has one sign-free, signed-format spelling.
    let operands = [MachineOperandView::Old(&read), stored_bits];
    let condition = if format == MachineIntegerType::Int64
        && let MachineOperandView::Shared(root) = stored_bits
        && let Some(held) = root.owned_integer_read()
        && let OldMachineTerm::MemoryLoad(_, cell, written_kind) = &read
    {
        // For two registered reads the load and kind decide reflexivity.
        // The general comparison's shape queries ask for the signed word.
        let (load, held_kind) = held.identity();
        if cell.load() == &load && *written_kind == held_kind {
            StoredConditionTerm::constant(true)
        } else {
            StoredConditionTerm::written_machine_comparison_with_raw_reads(
                format,
                CompareRelation::Equal,
                operands,
            )
        }
    } else {
        StoredConditionTerm::machine_compare_views(format, CompareRelation::Equal, operands)
    };
    Proposition::condition_is(condition, true)
}

pub(crate) fn certified_store_loadability_facts(
    facts: &(impl ExecutionFactSource + ?Sized),
) -> Vec<Proposition> {
    facts
        .fact_iter()
        .filter_map(|fact| {
            let store = fact.certified_store_data()?;
            // The store materializes one cell of the value's own width; a
            // pointer is `C_POINTER_BYTE_WIDTH` bytes, not four.
            if store.value.program_type() == ProgramType::Void {
                return None;
            }
            let byte_width = store.value.byte_width();
            Some(Proposition::memory_loadable(
                &store.after,
                store.after_point.path_link().clone(),
                store.pointer.clone(),
                crate::kernel::StoredMachineTerm::from(byte_width),
                false,
            ))
        })
        .collect()
}

#[cfg(test)]
pub(crate) fn program_condition_fact_memories(fact: &Proposition) -> Vec<SymbolicMemory> {
    let Proposition::ConditionIs(condition, _) = fact else {
        return Vec::new();
    };
    let mut memories = Vec::new();
    collect_condition_operand_read_points(condition.producer_view(), &mut memories);
    memories
        .into_iter()
        .map(|point| point.seen_memory().memory().clone())
        .collect()
}

fn collect_condition_operand_read_points(
    condition: crate::kernel::BooleanOperandView<'_>,
    points: &mut Vec<ProgramPoint>,
) {
    condition.for_each_dependency_leaf(|leaf| {
        // Connectives were opened by the walk. A call's arguments are
        // opaque to memory candidate selection in either representation.
        if leaf.is_bool_value_form() || leaf.constant().is_some() || leaf.variable().is_some() {
            return;
        }

        if let Some((_, operands)) = leaf.machine_arguments() {
            let mut seen = BTreeSet::new();
            for operand in operands {
                collect_operand_read_points(operand, points, &mut seen);
            }
        } else if let Some(predicate) = leaf.float_predicate() {
            collect_float_read_points(predicate, points);
        } else if let Some(values) = leaf.pointer_values() {
            for value in &values {
                for address in value.addresses() {
                    collect_integer_address_read_points(address.atom(), points);
                    let mut seen = BTreeSet::new();
                    address.offset().visit_root_in_order(false, |node| {
                        if let Some(index) = node.index() {
                            collect_operand_read_points(
                                crate::kernel::MachineOperandView::Shared(index),
                                points,
                                &mut seen,
                            );
                        }
                    });
                }
            }
            let mut seen = BTreeSet::new();
            for count in values.iter().filter_map(|value| value.len()) {
                collect_operand_read_points(
                    crate::kernel::MachineOperandView::Shared(count),
                    points,
                    &mut seen,
                );
            }
        } else if let Some(addresses) = leaf.pointer_addresses() {
            for address in addresses {
                collect_equality_address_base_read_points(address.atom(), points);
                let mut seen = BTreeSet::new();
                address.offset().visit_root_in_order(false, |node| {
                    if let Some(index) = node.index() {
                        collect_operand_read_points(
                            crate::kernel::MachineOperandView::Shared(index),
                            points,
                            &mut seen,
                        );
                    }
                });
            }
        } else if let Some(offsets) = leaf.pointer_offsets() {
            let mut seen = BTreeSet::new();
            crate::kernel::SharedAddressOffset::visit_pair(&offsets, |node| {
                if let Some(index) = node.index() {
                    collect_operand_read_points(
                        crate::kernel::MachineOperandView::Shared(index),
                        points,
                        &mut seen,
                    );
                }
            });
        } else if let Some((operator, operands)) =
            crate::kernel::machine_integer::comparison::written_integer_comparison(leaf)
        {
            if let Some(view) =
                crate::kernel::machine_integer::comparison::structural_integer_comparison_view(
                    operator,
                    operands.each_ref(),
                )
            {
                let mut seen = BTreeSet::new();
                for operand in &view.operands {
                    collect_operand_read_points(operand.operand_view(), points, &mut seen);
                }
            }
        } else if let Some(operands) = leaf.algebraic_equality_operands() {
            let mut seen = BTreeSet::new();
            for term in operands {
                term.for_each_algebraic_machine_operand(|view| {
                    collect_operand_read_points(view, points, &mut seen)
                });
            }
        }
    });
}

fn collect_float_read_points(
    predicate: FloatCondition<FloatOperandView<'_>>,
    points: &mut Vec<ProgramPoint>,
) {
    collect_float_operand_read_points(predicate.operands(), points, &mut BTreeSet::new());
}

fn collect_float_operand_read_points<'a>(
    operands: impl DoubleEndedIterator<Item = FloatOperandView<'a>>,
    points: &mut Vec<ProgramPoint>,
    seen: &mut BTreeSet<u64>,
) {
    let mut pending: Vec<_> = operands.rev().collect();
    while let Some(operand) = pending.pop() {
        crate::instrumentation::record_deterministic_work(1);
        if let FloatOperandView::Shared(root) = operand {
            if !seen.insert(root.id()) {
                continue;
            }
            match root.node() {
                KernelTermNode::FloatRead(read) => {
                    let (point, _) = read.parts();
                    if !points.contains(point) {
                        points.push(point.clone());
                    }
                    continue;
                }
                KernelTermNode::FloatLiteral { .. }
                | KernelTermNode::Variable(_)
                | KernelTermNode::FloatCall(_) => continue,
                KernelTermNode::FloatNegate { operand } => {
                    pending.push(FloatOperandView::Shared(operand));
                    continue;
                }
                KernelTermNode::FloatBinary { arguments, .. } => {
                    pending.extend(arguments.iter().rev().map(FloatOperandView::Shared));
                    continue;
                }
                KernelTermNode::Match(matched) => {
                    // Candidate search visits the written arm bodies, in order.
                    pending.extend(
                        matched.arguments[1..]
                            .iter()
                            .rev()
                            .map(FloatOperandView::Shared),
                    );
                    continue;
                }
                KernelTermNode::FloatConvert { operand, .. } => {
                    if let Some(source) = FloatOperandView::from_shared(operand) {
                        pending.push(source);
                    } else {
                        collect_operand_read_points(
                            MachineOperandView::Shared(operand),
                            points,
                            seen,
                        );
                    }
                    continue;
                }
                _ => {}
            }
        }
        collect_bitvector_read_points(
            operand.written_operand().expect("written float operand"),
            points,
        );
    }
}

fn collect_integer_address_read_points(block: &AddressBase, points: &mut Vec<ProgramPoint>) {
    if let AddressBase::PureFunctionApplication(application) = block
        && let Some(word) = application.integer_address_word()
    {
        collect_operand_read_points(word, points, &mut BTreeSet::new());
    }
}

fn collect_equality_address_base_read_points(block: &AddressBase, points: &mut Vec<ProgramPoint>) {
    collect_integer_address_read_points(block, points);
    if let AddressBase::Symbolic(variable) = block
        && let Some((origin, _)) =
            crate::kernel::eval::registered_load_origin_point_for_variable(variable)
        && !points.contains(&origin)
    {
        points.push(origin);
    }
}

fn collect_pointer_offset_read_points(offset: &AddressOffset, points: &mut Vec<ProgramPoint>) {
    let mut seen = BTreeSet::new();
    offset.for_each_scaled_operand(|value| {
        collect_operand_read_points(value.operand_view(), points, &mut seen)
    });
}

fn collect_written_call_read_points(
    slots: &[crate::kernel::WrittenWordSlot],
    points: &mut Vec<ProgramPoint>,
    seen: &mut BTreeSet<u64>,
) {
    use crate::kernel::{WrittenCompoundPart as Part, WrittenWordSlot as Slot};

    let mut pending = vec![slots.iter()];
    while let Some(slots) = pending.last_mut() {
        let Some(slot) = slots.next() else {
            pending.pop();
            continue;
        };
        crate::instrumentation::record_deterministic_work(1);
        match slot {
            Slot::Call(call) => pending.push(call.parts().1.iter()),
            Slot::MixedCall(_) | Slot::Address(..) | Slot::IntegerConversion(..) => {}
            Slot::Produced(producer) => {
                collect_operand_read_points(producer.operand_view(), points, seen);
            }
            Slot::Read(read, _) => {
                let (point, _, _) = read.written_read_parts();
                if !points.contains(point) {
                    points.push(point.clone());
                }
            }
            Slot::Compound(compound) => {
                for part in compound.parts() {
                    crate::instrumentation::record_deterministic_work(1);
                    match part {
                        Part::Leaf(slot) => {
                            collect_written_call_read_points(
                                std::slice::from_ref(slot),
                                points,
                                seen,
                            );
                        }
                        Part::Choice(condition) => {
                            collect_condition_operand_read_points(
                                condition.producer_view(),
                                points,
                            );
                        }
                        // Only arm bodies contribute search points. Their
                        // prefix children are visited by this same iterator.
                        Part::Match(..) | Part::Fold(..) | Part::Cast(..) | Part::Atom(_) => {}
                    }
                }
            }
            _ => collect_bitvector_read_points(slot.written(), points),
        }
    }
}

fn collect_operand_read_points(
    view: crate::kernel::MachineOperandView<'_>,
    points: &mut Vec<ProgramPoint>,
    seen: &mut BTreeSet<u64>,
) {
    use crate::kernel::MachineOperandView as V;
    // These points are search candidates: retain the native walk's first
    // occurrence order, while visiting shared arithmetic nodes only once.
    {
        let mut pending = vec![view];
        while let Some(operand) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let V::Shared(root) = operand else {
                let V::Old(term) = operand else {
                    unreachable!()
                };
                collect_bitvector_read_points(term, points);
                continue;
            };
            if !seen.insert(root.id()) {
                continue;
            }
            if let crate::kernel::KernelTermNode::MachineWordCall { arguments, .. } = root.node() {
                pending.extend(arguments.iter().rev().map(V::Shared));
            } else if let Some((_, slots)) = match root.node() {
                crate::kernel::KernelTermNode::MachineObservationInput { observation, .. } => {
                    observation.written_call_parts()
                }
                node => node.written_word_slots(),
            } {
                collect_written_call_read_points(slots, points, seen);
            } else if root.captured_machine_application().is_some()
                || matches!(root.node(), KernelTermNode::Call { .. })
            {
                // The written mixed application is opaque to this search.
                continue;
            } else if let KernelTermNode::Match(matched) = root.node() {
                pending.extend(matched.arguments[1..].iter().rev().map(V::Shared));
            } else if let KernelTermNode::FloatConvert { operand, .. } = root.node()
                && let Some(source) = FloatOperandView::from_shared(operand)
            {
                collect_float_operand_read_points(std::iter::once(source), points, seen);
            } else if let Some((_, _, children)) = operand.fold() {
                pending.extend(children.into_iter().rev());
            } else if let Some(leaf) = root.machine_conversion_leaf() {
                collect_bitvector_read_points(leaf, points);
            } else if let Some((point, _, _)) = operand.read_point() {
                if !points.contains(point) {
                    points.push(point.clone());
                }
            } else if let Some((condition, [left, right])) = operand.conditional_view() {
                collect_condition_operand_read_points(condition, points);
                pending.push(right);
                pending.push(left);
            } else if let Some((_, _, [left, right])) = operand.binary() {
                pending.push(right);
                pending.push(left);
            } else if let Some((_, _, child)) = operand.unary() {
                pending.push(child);
            } else if let Some((_, _, _, child)) = operand.cast() {
                pending.push(child);
            }
        }
    }
}

fn collect_bitvector_read_points(term: &OldMachineTerm, points: &mut Vec<ProgramPoint>) {
    match term {
        OldMachineTerm::SharedLeaf(_) => {}
        OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {}
        OldMachineTerm::IntegerAddress(_, _) => {}
        OldMachineTerm::MemoryLoad(point, _, _) => {
            if !points.contains(point) {
                points.push(ProgramPoint::clone(point));
            }
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            collect_condition_operand_read_points(condition.producer_view(), points);
            collect_bitvector_read_points(then_term, points);
            collect_bitvector_read_points(else_term, points);
        }
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            body,
            ..
        } => {
            collect_bitvector_read_points(start, points);
            collect_bitvector_read_points(end, points);
            collect_bitvector_read_points(initial, points);
            collect_bitvector_read_points(body, points);
        }
        OldMachineTerm::PureFunctionApplication { arguments, .. } => {
            for argument in arguments {
                collect_bitvector_read_points(argument, points);
            }
        }
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_) => {}
        OldMachineTerm::IntegerToMachine { .. } => {}
        OldMachineTerm::BoolCast { value, .. } => {
            collect_condition_operand_read_points(value.producer_view(), points)
        }
        OldMachineTerm::AlgebraicMatch { arms, .. } => {
            for arm in arms {
                collect_bitvector_read_points(&arm.body, points);
            }
        }
        term => {
            if let Some((_, left, right)) = term.as_binary() {
                collect_bitvector_read_points(left, points);
                collect_bitvector_read_points(right, points);
            } else {
                let (_, value) = term
                    .as_unary()
                    .expect("every other term is binary or unary");
                collect_bitvector_read_points(value, points);
            }
        }
    }
}

/// Retained Boolean transport preserves the native authority and refusal rules.
/// Ineligible common roots are declined before any expression export. Selected
/// primitive comparisons retain their operands and use the shared equivalent
/// of native constructors. Other admitted families keep their selected native
/// compatibility reader.
pub(in crate::kernel) fn transport_framed_common_condition(
    condition: &crate::kernel::KernelTerm,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<crate::kernel::KernelTerm> {
    use crate::kernel::KernelTermNode as Node;
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    match condition.node() {
        Node::BoolLiteral(_)
        | Node::Variable(_)
        | Node::If { .. }
        | Node::BoolEqual { .. }
        | Node::Call { .. } => None,
        Node::FloatIdentity { .. } | Node::FloatCompare { .. } | Node::FloatClassify { .. } => {
            transport_float_predicate(
                BooleanOperandView::Shared(condition).float_predicate()?,
                after,
                assumptions,
            )
        }
        Node::PointerEqual(pair) => {
            let [a, b] = pair.arguments();
            let mapped = crate::kernel::KernelTerm::pointer_equal_raw([
                shared_pointer_transport::transport_pointer(a, after, assumptions)?,
                shared_pointer_transport::transport_pointer(b, after, assumptions)?,
            ]);
            Some(
                if crate::kernel::BooleanOperandView::Shared(condition)
                    .syntax_equal(crate::kernel::BooleanOperandView::Shared(&mapped))
                {
                    condition.clone()
                } else {
                    mapped
                },
            )
        }
        Node::AddressEqual { arguments, .. } => Some(crate::kernel::KernelTerm::address_equal(
            shared_pointer_transport::transport_addresses(arguments, after, assumptions)?,
        )),
        Node::AddressOffsetEqual { arguments } => {
            Some(crate::kernel::KernelTerm::address_offset_equal(
                shared_pointer_transport::transport_offsets(arguments, after, assumptions)?,
            ))
        }
        Node::BoolCompare {
            format, arguments, ..
        }
        | Node::BoolOverflow {
            format, arguments, ..
        } => {
            let mut mapped = Vec::with_capacity(2);
            for argument in arguments {
                let value = crate::kernel::MachineOperandView::Shared(argument).retain(*format);
                let value = transport_framed_index(&value, after, assumptions)?;
                mapped.push(crate::kernel::KernelTerm::retained_machine_operand(
                    *format,
                    value.operand_view(),
                ));
            }
            let arguments = [mapped[0].clone(), mapped[1].clone()];
            let mapped = match condition.node() {
                Node::BoolCompare { relation, .. } => {
                    crate::kernel::KernelTerm::boolean_comparison(*format, *relation, arguments)
                }
                Node::BoolOverflow { operation, .. } => {
                    crate::kernel::KernelTerm::boolean_overflow(*format, *operation, arguments)
                }
                _ => unreachable!(),
            };
            Some(
                if crate::kernel::BooleanOperandView::Shared(condition)
                    .syntax_equal(crate::kernel::BooleanOperandView::Shared(&mapped))
                {
                    condition.clone()
                } else {
                    mapped
                },
            )
        }
        _ => {
            let field = StoredConditionTerm::from_root(condition.clone())?;
            let mapped = transport_framed_atomic_condition(&field, after, assumptions)?;
            Some(if mapped.is_pointer_equality() && field == mapped {
                // Match the existing index mapper's unchanged-guard rule.
                condition.clone()
            } else {
                crate::kernel::KernelTermImport::for_exact_field_inputs().stored_condition(&mapped)
            })
        }
    }
}

fn transport_framed_atomic_condition(
    field: &StoredConditionTerm,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<StoredConditionTerm> {
    use crate::kernel::machine_integer::comparison::{
        condition_for_operand_views, structural_integer_comparison_view, written_integer_comparison,
    };
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    if let Some((operator, operands)) = written_integer_comparison(field.producer_view()) {
        let view = structural_integer_comparison_view(operator, operands.each_ref())?;
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view().retain(view.format));
        let left = transport_framed_index(&left, after, assumptions)?;
        let right = transport_framed_index(&right, after, assumptions)?;
        return Some(if view.negated {
            crate::kernel::IntegerComparisonOperator::NotEqual
                .condition(IntegerTerm::Machine(left), IntegerTerm::Machine(right))
        } else {
            condition_for_operand_views(
                view.format,
                view.relation,
                [left.operand_view(), right.operand_view()],
            )
        });
    }
    if let Some(predicate) = field.producer_view().float_predicate() {
        return StoredConditionTerm::from_root(transport_float_predicate(
            predicate,
            after,
            assumptions,
        )?);
    }
    if let Some(root) = field.root()
        && let crate::kernel::KernelTermNode::BoolCompare { arguments, .. } = root.node()
        && arguments.iter().any(|argument| {
            matches!(
                argument.node(),
                crate::kernel::KernelTermNode::MachineWordCall { .. }
            )
        })
        && let Some(transported) = transport_framed_common_condition(root, after, assumptions)
    {
        return StoredConditionTerm::from_root(transported);
    }
    if let Some((op, [left, right])) = field.written_machine_predicate_operands() {
        return Some(op.build(
            transport_framed_atomic_bitvector(left, after, assumptions)?,
            transport_framed_atomic_bitvector(right, after, assumptions)?,
        ));
    }
    let view = field.operand_view();
    if let Some([left, right]) = view.pointer_values() {
        let transport = |p: &crate::kernel::SharedPointer| {
            transport_framed_atomic_pointer_value(&p.export().ok()?, after, assumptions)
        };
        return Some(
            crate::kernel::WrittenPointerEquality::Pointer([
                &transport(&left)?,
                &transport(&right)?,
            ])
            .stored(),
        );
    }
    if let Some([a, b]) = view.written_offset_operands() {
        return Some(crate::kernel::StoredConditionTerm::address_offset_equal(
            &transport_framed_atomic_pointer_offset(a, after, assumptions)?,
            &transport_framed_atomic_pointer_offset(b, after, assumptions)?,
        ));
    }
    if let Some([a, b]) = view.written_address_operands() {
        return Some(crate::kernel::StoredConditionTerm::address_equal(
            &transport_framed_atomic_pointer(a, after, assumptions)?,
            &transport_framed_atomic_pointer(b, after, assumptions)?,
        ));
    }
    // An opaque algebraic value supplies no state bridge.
    None
}

fn transport_float_predicate(
    predicate: FloatCondition<FloatOperandView<'_>>,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<KernelTerm> {
    let mut import = KernelTermImport::for_exact_field_inputs();
    predicate.try_rewrite(|operand| {
        if operand.literal().is_some() || operand.is_call() {
            return Some(operand.retained_operand());
        }
        let mapped =
            transport_framed_atomic_bitvector(operand.written_operand()?, after, assumptions)?;
        Some(import.float(operand.format(), &mapped))
    })
}

fn transport_framed_atomic_pointer_value(
    value: &Pointer,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<Pointer> {
    // Only reconstructed complete words need their read provenance moved
    // alongside their numeric address. Ordinary pointers keep their origin.
    let reconstructed_word = value.address().shared().integer_address_word().is_some();
    let map_address = |pointer: &Address| {
        if reconstructed_word && let Some(read) = pointer.as_loaded_value() {
            // The supplied endpoint names this observation. Check its one
            // immediate frame; discovering an older version would be a hidden
            // history search even if a previous query happened to cache it.
            let mut target = Address::loaded_value_at(after, &read.defining_address);
            target.set_offset(pointer.offset.clone());
            return assumptions
                .is_some_and(|(context, _)| {
                    complete_pointer_reads_equal_across_frame(pointer, &target, context)
                })
                .then_some(target);
        }
        transport_framed_atomic_pointer(pointer, after, assumptions)
    };
    // A counted application retains its producer across a frame just like its data block.
    if value.counted_application().is_some() {
        let mapped = value.try_map_address_fields(map_address)?;
        return (!crate::kernel::assumptions::reasoning_interrupted()).then_some(mapped);
    }
    value.try_map_pointers(
        map_address,
        // A wide pointer's count is a numeric child, transported as the
        // loads in an offset are: a count read across the same checked frame
        // (`design/rust-slice-values.md`, step 2b-ii-b). A slice read's data
        // pointer keeps its load, as a pointer read's base does.
        |count| shared_index_transport::transport_framed_machine_root(count, after, assumptions),
    )
}

fn transport_framed_atomic_pointer(
    pointer: &Address,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<Address> {
    let block = if let AddressBase::Symbolic(variable) = &pointer.base {
        // An opaque pointer-typed read puts its load identity in the block,
        // rather than in an offset within the storage object's provenance.
        // Transport that identity using the same checked load-frame rule as
        // scalar load variables. Ordinary symbolic pointers have no producer
        // metadata and stay unchanged.
        AddressBase::Symbolic(transport_framed_load_variable(
            *variable,
            after,
            assumptions,
        )?)
    } else if let AddressBase::PureFunctionApplication(application) = &pointer.base
        && let Some((MachineIntegerType::UInt64, read)) = application
            .integer_address_operand()
            .and_then(RetainedProgramValue::written_machine_read)
    {
        let read = transport_framed_read(&read, after, assumptions)?;
        Address::from_registered_word_address(RetainedUInt64::from_read(read).ok()?)
            .base
            .clone()
    } else if let AddressBase::PureFunctionApplication(application) = &pointer.base
        && let Some(bits) = application.integer_address_bits()
    {
        // Numeric pointer reconstruction is a pure function of its complete
        // word. Carry loads inside that word across the same checked frame
        // as offset loads; cloning the block would retain the old state.
        let word = transport_framed_atomic_bitvector(bits, after, assumptions)?;
        Address::from_integer_address(crate::kernel::MachineOperandView::Old(&word))?
            .base
            .clone()
    } else {
        pointer.base.clone()
    };
    Some(Address::new(
        block,
        transport_framed_atomic_pointer_offset(&pointer.offset, after, assumptions)?,
    ))
}

fn transport_framed_atomic_pointer_offset(
    offset: &AddressOffset,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<AddressOffset> {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    Some(match offset.view() {
        OffsetView::Constant(_) | OffsetView::Variable(_) => offset.clone(),
        OffsetView::Add(left, right) => AddressOffset::add(
            transport_framed_atomic_pointer_offset(left, after, assumptions)?,
            transport_framed_atomic_pointer_offset(right, after, assumptions)?,
        ),
        OffsetView::Int32Scaled { index, byte_width } => transported_scaled_index(
            transport_framed_index(&index, after, assumptions)?,
            byte_width,
            None,
        ),
        OffsetView::Int64Scaled {
            index,
            byte_width,
            unsigned,
        } => transported_scaled_index(
            transport_framed_index(&index, after, assumptions)?,
            byte_width,
            Some(unsigned),
        ),
    })
}

mod shared_index_transport;
// Prepared shared pointer transport; consumers activate after spelling.
#[allow(dead_code)]
mod shared_pointer_transport;
pub(in crate::kernel) use shared_index_transport::{
    index_syntax_equal as pointer_index_syntax_equal, map_index as map_shared_pointer_index,
    map_index_with_borrowed_leaves as map_shared_pointer_index_with_borrowed_leaves,
    map_index_with_selected_roots as map_shared_pointer_index_with_selected_roots,
    map_index_with_selected_roots_and_cache as map_shared_machine_substitution_with_cache,
    map_index_with_written_reads as map_shared_pointer_index_with_written_reads,
    map_root_with_written_reads as map_machine_root_with_written_reads,
    normalize_exact_index as normalize_exact_machine_operand,
    transported_scaled_index as rebuild_scaled_pointer_index,
};
use shared_index_transport::{
    normalize_exact_index, transport_framed_index, transported_scaled_index,
};

fn framed_atomic_read_target(
    memory: &ProgramPoint,
    pointer: &Address,
    kind: LoadKind,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
    checked_equality: impl FnOnce(&crate::kernel::KernelMemoryRead) -> bool,
) -> Option<(crate::kernel::KernelMemoryRead, bool)> {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    let target = pointer.with_offset(transport_framed_atomic_pointer_offset(
        &pointer.offset,
        after,
        assumptions,
    )?);
    let cell = crate::kernel::KernelMemoryRead::at(
        after
            .point_for_read(&target, kind)
            .unwrap_or_else(|| after.clone().for_exact_read()),
        &target,
    );
    let unchanged = memories_match_for_pointer_load(
        memory.seen_memory().memory(),
        after.seen_memory().memory(),
        pointer,
    ) || memory_materializes_atomic_load(
        after.seen_memory().memory(),
        memory.seen_memory().memory(),
        pointer,
        kind,
    ) || assumptions.is_some_and(|(facts, direct)| {
        if direct {
            memory_load_is_directly_unchanged(
                memory.seen_memory().memory(),
                after.seen_memory().memory(),
                pointer,
                crate::kernel::load_term_access_width_at(memory, pointer, kind),
                facts,
            )
        } else {
            checked_equality(&cell)
        }
    });
    Some((cell, unchanged))
}

fn transport_framed_read(
    read: &WrittenMachineRead,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<WrittenMachineRead> {
    let (point, address, kind) = read.written_read_parts();
    let (target, unchanged) =
        framed_atomic_read_target(point, address, kind, after, assumptions, |target| {
            checked_selected_load_equality(read.clone(), target.written_read(kind))
        })?;
    Some(if unchanged {
        target.written_read(kind)
    } else {
        read.clone()
    })
}

fn transport_framed_load_variable(
    variable: Variable,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<Variable> {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    // Use the live origin the frame can traverse. A canonical form may
    // have been shared across different selections of the same read.
    let Some(read) = crate::kernel::eval::registered_load_origin_read_for_variable(&variable)
    else {
        return Some(variable);
    };
    let transported = transport_framed_read(&read, after, assumptions)?;
    if transported == read {
        return Some(variable);
    }
    Some(crate::kernel::eval::name_written_load(&transported).0)
}

fn transport_framed_atomic_bitvector(
    term: &OldMachineTerm,
    after: &ProgramPoint,
    assumptions: Option<(&PureFactContext, bool)>,
) -> Option<OldMachineTerm> {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return None;
    }
    if matches!(term, OldMachineTerm::MemoryLoad(..)) {
        let read = WrittenMachineRead::from_word(term.clone()).expect("written load");
        return transport_framed_read(&read, after, assumptions).map(WrittenMachineRead::into_word);
    }
    Some(match term {
        OldMachineTerm::SharedLeaf(_) => term.clone(),
        OldMachineTerm::RetainedLiteral(_) => term.clone(),
        OldMachineTerm::IntegerAddress(_, _) => term.clone(),
        OldMachineTerm::RetainedVariable(variable) => {
            let source = *variable.variable();
            let renamed = transport_framed_load_variable(source, after, assumptions)?;
            if renamed == source {
                term.clone()
            } else {
                OldMachineTerm::var(renamed)
            }
        }
        OldMachineTerm::If {
            condition,
            then_term,
            else_term,
        } => OldMachineTerm::If {
            condition: transport_framed_atomic_condition(condition, after, assumptions)?,
            then_term: Box::new(transport_framed_atomic_bitvector(
                then_term,
                after,
                assumptions,
            )?),
            else_term: Box::new(transport_framed_atomic_bitvector(
                else_term,
                after,
                assumptions,
            )?),
        },
        OldMachineTerm::RangeFold {
            start,
            end,
            initial,
            accumulator,
            item,
            body,
        } => OldMachineTerm::RangeFold {
            start: Box::new(transport_framed_atomic_bitvector(
                start,
                after,
                assumptions,
            )?),
            end: Box::new(transport_framed_atomic_bitvector(end, after, assumptions)?),
            initial: Box::new(transport_framed_atomic_bitvector(
                initial,
                after,
                assumptions,
            )?),
            accumulator: *accumulator,
            item: *item,
            body: Box::new(transport_framed_atomic_bitvector(body, after, assumptions)?),
        },
        OldMachineTerm::PureFunctionApplication { name, arguments } => {
            OldMachineTerm::rebuild_pure_application(
                name.clone(),
                arguments
                    .iter()
                    .map(|argument| transport_framed_atomic_bitvector(argument, after, assumptions))
                    .collect::<Option<Vec<_>>>()?,
            )
        }
        OldMachineTerm::BoolCast { to, value } => OldMachineTerm::BoolCast {
            to: *to,
            value: transport_framed_atomic_condition(value, after, assumptions)?,
        },
        OldMachineTerm::ClickFunctionApplication { .. }
        | OldMachineTerm::PureApplicationCount(_)
        | OldMachineTerm::AlgebraicMatch { .. }
        | OldMachineTerm::IntegerToMachine { .. } => term.clone(),
        term => match (term.as_binary(), term.as_unary()) {
            // The 32-bit word operators are rebuilt as bare nodes, the rest
            // through their smart constructors.
            (Some((op, left, right)), _) if op.is_bitvector32() => op.build_raw(
                transport_framed_atomic_bitvector(left, after, assumptions)?,
                transport_framed_atomic_bitvector(right, after, assumptions)?,
            ),
            (Some((op, left, right)), _) => op.build(
                transport_framed_atomic_bitvector(left, after, assumptions)?,
                transport_framed_atomic_bitvector(right, after, assumptions)?,
            ),
            (_, Some((op, value))) if op.is_bitvector32() => op.build_raw(
                transport_framed_atomic_bitvector(value, after, assumptions)?,
            ),
            (_, Some((op, value))) => op.build(transport_framed_atomic_bitvector(
                value,
                after,
                assumptions,
            )?),
            _ => unreachable!("every other variant has its own arm"),
        },
    })
}

pub(crate) fn program_pointer_offsets_proven_equal_for_effect(
    left: &AddressOffset,
    right: &AddressOffset,
    assumptions: &PureFactContext,
) -> bool {
    if crate::kernel::assumptions::reasoning_interrupted() {
        return false;
    }
    let left = normalize_exact_memory_loads_in_pointer_offset(left, assumptions);
    if crate::kernel::assumptions::reasoning_interrupted() {
        return false;
    }
    let right = normalize_exact_memory_loads_in_pointer_offset(right, assumptions);
    if crate::kernel::assumptions::reasoning_interrupted() {
        return false;
    }
    left == right || pointer_offsets_proven_equal_for_memory_resolution(&left, &right, assumptions)
}

pub(super) fn normalize_exact_memory_loads_in_pointer_offset(
    offset: &AddressOffset,
    assumptions: &PureFactContext,
) -> AddressOffset {
    enum Task {
        Visit(AddressOffset),
        RebuildAdd,
    }

    let mut tasks = vec![Task::Visit(offset.clone())];
    let mut results = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(offset) => {
                crate::instrumentation::record_deterministic_work(1);
                if crate::kernel::assumptions::reasoning_interrupted() {
                    results.push(offset);
                    continue;
                }
                let offset = match offset.into_add() {
                    Ok((left, right)) => {
                        tasks.push(Task::RebuildAdd);
                        tasks.push(Task::Visit(right));
                        tasks.push(Task::Visit(left));
                        continue;
                    }
                    Err(offset) => offset,
                };
                let scaled = match offset.view() {
                    OffsetView::Constant(_) | OffsetView::Variable(_) => None,
                    OffsetView::Add(..) => unreachable!("sums are split above"),
                    OffsetView::Int32Scaled { index, byte_width } => {
                        let normalized =
                            normalize_exact_index(&index, assumptions).unwrap_or(index);
                        Some(
                            if let Some(bits) = normalized.operand_view().word32_constant() {
                                AddressOffset::constant((bits as i32 as i64) * byte_width)
                            } else {
                                AddressOffset::int32_scaled(normalized, byte_width)
                            },
                        )
                    }
                    OffsetView::Int64Scaled {
                        index,
                        byte_width,
                        unsigned,
                    } => Some(transported_scaled_index(
                        normalize_exact_index(&index, assumptions).unwrap_or(index),
                        byte_width,
                        Some(unsigned),
                    )),
                };
                results.push(scaled.unwrap_or(offset));
            }
            Task::RebuildAdd => {
                let right = results.pop().expect("visited right pointer offset");
                let left = results.pop().expect("visited left pointer offset");
                results.push(AddressOffset::add(left, right));
            }
        }
    }
    results
        .pop()
        .expect("normalization produces one pointer offset")
}

enum ExactLoadNormalizationTask {
    Visit(OldMachineTerm),
    RebuildBinary(BitvectorBinaryOp),
    RebuildUnary(BitvectorUnaryOp),
    RebuildIf(crate::kernel::StoredConditionTerm),
    RebuildPureFunction { name: String, argument_count: usize },
    LeaveLoad(OldMachineTerm),
}

fn normalize_exact_memory_loads_in_bitvector_iterative(
    term: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> OldMachineTerm {
    fn push_binary(
        tasks: &mut Vec<ExactLoadNormalizationTask>,
        operator: BitvectorBinaryOp,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) {
        tasks.push(ExactLoadNormalizationTask::RebuildBinary(operator));
        tasks.push(ExactLoadNormalizationTask::Visit(right));
        tasks.push(ExactLoadNormalizationTask::Visit(left));
    }

    #[allow(clippy::boxed_local)]
    fn push_unary(
        tasks: &mut Vec<ExactLoadNormalizationTask>,
        operator: BitvectorUnaryOp,
        value: Box<OldMachineTerm>,
    ) {
        tasks.push(ExactLoadNormalizationTask::RebuildUnary(operator));
        tasks.push(ExactLoadNormalizationTask::Visit(*value));
    }

    let mut tasks = vec![ExactLoadNormalizationTask::Visit(term.clone())];
    let mut results = Vec::new();
    let mut active_loads = std::collections::HashSet::new();
    while let Some(task) = tasks.pop() {
        match task {
            ExactLoadNormalizationTask::Visit(term) => {
                crate::instrumentation::record_deterministic_work(1);
                if crate::kernel::assumptions::reasoning_interrupted() {
                    results.push(term);
                    continue;
                }
                match term {
                    OldMachineTerm::SharedLeaf(_) => results.push(term),
                    OldMachineTerm::Cast {
                        spelling: MachineCastSpelling::Generic,
                        value,
                        from: source,
                        to: destination,
                    } => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::Cast {
                            spelling: MachineCastSpelling::Generic,
                            from: source,
                            to: destination,
                        },
                        value,
                    ),

                    OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::RetainedVariable(_) => {
                        results.push(term)
                    }
                    OldMachineTerm::RetainedBinary {
                        format,
                        op,
                        left,
                        right,
                    } => push_binary(
                        &mut tasks,
                        BitvectorBinaryOp::Machine(format, op),
                        left.written().clone(),
                        right.written().clone(),
                    ),
                    OldMachineTerm::FloatArithmetic(operation) => {
                        if let Some((op, left, right)) = operation.binary_spelling() {
                            push_binary(&mut tasks, op, left.clone(), right.clone())
                        } else {
                            let (op, value) = operation.unary_spelling().expect("float negation");
                            push_unary(&mut tasks, op, Box::new(value.clone()))
                        }
                    }

                    cast_term!(Int64From32, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64From32),
                        value,
                    ),
                    cast_term!(UInt64From32, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64From32),
                        value,
                    ),
                    cast_term!(UInt32From64, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt32From64),
                        value,
                    ),
                    cast_term!(Int64FromUInt32, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64FromUInt32),
                        value,
                    ),
                    cast_term!(UInt64FromInt32, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt32),
                        value,
                    ),
                    cast_term!(UInt64FromInt64, value) => push_unary(
                        &mut tasks,
                        BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt64),
                        value,
                    ),
                    OldMachineTerm::RetainedUnary(unary) => {
                        let (format, op, _) = unary.parts();
                        push_unary(
                            &mut tasks,
                            BitvectorUnaryOp::Machine(format, op),
                            Box::new(unary.written_child().clone()),
                        );
                    }
                    OldMachineTerm::If {
                        condition,
                        then_term,
                        else_term,
                    } => {
                        tasks.push(ExactLoadNormalizationTask::RebuildIf(condition));
                        tasks.push(ExactLoadNormalizationTask::Visit(*else_term));
                        tasks.push(ExactLoadNormalizationTask::Visit(*then_term));
                    }
                    OldMachineTerm::RangeFold { .. } | OldMachineTerm::BoolCast { .. } => {
                        results.push(term)
                    }
                    OldMachineTerm::PureFunctionApplication { name, arguments } => {
                        let argument_count = arguments.len();
                        tasks.push(ExactLoadNormalizationTask::RebuildPureFunction {
                            name,
                            argument_count,
                        });
                        for argument in arguments.into_iter().rev() {
                            tasks.push(ExactLoadNormalizationTask::Visit(argument));
                        }
                    }
                    OldMachineTerm::ClickFunctionApplication { .. }
                    | OldMachineTerm::PureApplicationCount(_)
                    | OldMachineTerm::AlgebraicMatch { .. }
                    | OldMachineTerm::IntegerToMachine { .. } => results.push(term),
                    OldMachineTerm::IntegerAddress(_, _) => results.push(term),
                    load @ OldMachineTerm::MemoryLoad(_, _, _) => {
                        if !active_loads.insert(load.clone()) {
                            results.push(load);
                            continue;
                        }
                        let OldMachineTerm::MemoryLoad(memory, pointer, kind) = &load else {
                            unreachable!()
                        };
                        // The state's own cell answers only a read of its
                        // kind: an `int32` cell is not a byte read's value.
                        let resolved = memory
                            .seen_memory()
                            .known_value(pointer)
                            .filter(|_| kind.is_word32())
                            .and_then(|value| kind.read_cell(&value))
                            .and_then(|value| {
                                let (_, operand) = value.written_integer_operand()?;
                                if operand.same_predicate_operand(MachineOperandView::Old(&load)) {
                                    return None;
                                }
                                operand
                                    .try_written_predicate_operand()
                                    .ok()
                                    .map(|word| word.into_owned())
                            })
                            .or_else(|| {
                                assumptions
                                    .resolve_memory_load_operand(MachineOperandView::Old(&load))?
                                    .into_compatibility_word()
                            });
                        let Some(resolved) = resolved else {
                            active_loads.remove(&load);
                            results.push(load);
                            continue;
                        };
                        tasks.push(ExactLoadNormalizationTask::LeaveLoad(load));
                        tasks.push(ExactLoadNormalizationTask::Visit(resolved));
                    }
                }
            }
            ExactLoadNormalizationTask::RebuildBinary(operator) => {
                let right = results.pop().expect("visited right bitvector term");
                let left = results.pop().expect("visited left bitvector term");
                results.push(operator.build(left, right));
            }
            ExactLoadNormalizationTask::RebuildUnary(operator) => {
                let value = results.pop().expect("visited unary bitvector term");
                results.push(operator.build(value));
            }
            ExactLoadNormalizationTask::RebuildIf(condition) => {
                let else_term = results.pop().expect("visited else term");
                let then_term = results.pop().expect("visited then term");
                results.push(OldMachineTerm::If {
                    condition,
                    then_term: Box::new(then_term),
                    else_term: Box::new(else_term),
                });
            }
            ExactLoadNormalizationTask::RebuildPureFunction {
                name,
                argument_count,
            } => {
                let first = results.len() - argument_count;
                let arguments = results.split_off(first);
                results.push(OldMachineTerm::rebuild_pure_application(name, arguments));
            }
            ExactLoadNormalizationTask::LeaveLoad(load) => {
                active_loads.remove(&load);
            }
        }
    }
    results
        .pop()
        .expect("normalization produces one bitvector term")
}

pub(super) fn normalize_exact_memory_loads_in_bitvector(
    term: &OldMachineTerm,
    assumptions: &PureFactContext,
) -> OldMachineTerm {
    normalize_exact_memory_loads_in_bitvector_iterative(term, assumptions)
}

// TODO(M5-delete): these tests pin `canonicalize_atomic_loads_deep` and
// `normalize_exact_memory_loads_in_bitvector`, which take and return written
// words; they stay on the old form until those routes are deleted.
#[cfg(test)]
mod exact_load_normalization_tests {
    use super::*;

    fn load_chain(length: usize, tail: u32) -> OldMachineTerm {
        let pointer = Address::new(
            "normalization-load-chain".into(),
            AddressOffset::constant(0),
        );
        (0..length).fold(OldMachineTerm::constant(tail), |value, _| {
            let memory = SymbolicMemory::new().store(pointer.clone(), crate::kernel::int32(value));
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(memory))),
                pointer.clone(),
                crate::kernel::LoadKind::Int32,
            )
        })
    }

    fn nested_add(length: usize, tail: OldMachineTerm) -> OldMachineTerm {
        (0..length).fold(tail, |term, _| {
            binary_node!(Int32, Add, OldMachineTerm::constant(0), term)
        })
    }

    /// A state's own cell answers a load term only when the cell is that
    /// read: a word cell is not the value of a byte read at its address, and
    /// a signed byte cell is not the value of an unsigned byte read. Every
    /// route that resolves a load against the state it names — exact-load
    /// normalization, the deep canonical form, and the materialized-load
    /// frame — asks the same question, so one table pins all of them.
    #[test]
    fn a_state_cell_answers_only_a_read_of_its_own_kind() {
        use crate::kernel::LoadKind;
        let pointer = Address::new("kind-checked-cell".into(), AddressOffset::constant(0));
        let load = |memory: &SymbolicMemory, kind| {
            crate::kernel::OldMachineTerm::read_named(
                ProgramPoint::at(&(intern_memory(memory.clone()))),
                pointer.clone(),
                kind,
            )
        };
        let word = SymbolicMemory::new()
            .with_block("kind-checked-cell", 4)
            .store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(256),
            );
        let signed_byte = SymbolicMemory::new()
            .with_block("kind-checked-cell", 4)
            .store(pointer.clone(), crate::kernel::int8(u32::MAX));
        let context = PureFactContext::new();
        for (memory, own, other, value) in [
            (
                &word,
                LoadKind::Int32,
                LoadKind::UInt8,
                OldMachineTerm::constant(256),
            ),
            (
                &signed_byte,
                LoadKind::Int8,
                LoadKind::UInt8,
                OldMachineTerm::narrow_constant(MachineIntegerType::Int8, 0xFF),
            ),
        ] {
            assert_eq!(
                canonicalize_atomic_loads_deep(&load(memory, own)),
                value,
                "the cell is the value of a read of its own kind"
            );
            assert_ne!(
                canonicalize_atomic_loads_deep(&load(memory, other)),
                value,
                "the cell is not the value of a read of another kind"
            );
            assert_ne!(
                normalize_exact_memory_loads_in_bitvector(&load(memory, other), &context),
                value,
                "exact normalization answers only a read of the cell's kind"
            );
        }
        // A cell holding a read of another kind does not materialize this
        // read: storing the signed read back is not the unsigned read's cell.
        let source = SymbolicMemory::new().with_block("kind-checked-cell", 4);
        let materialized = source.clone().store(
            pointer.clone(),
            ProgramValue::Int8(crate::kernel::RetainedInt8::from_written_word(load(
                &source,
                LoadKind::Int8,
            ))),
        );
        assert!(memory_materializes_atomic_load(
            &materialized,
            &source,
            &pointer,
            LoadKind::Int8
        ));
        assert!(!memory_materializes_atomic_load(
            &materialized,
            &source,
            &pointer,
            LoadKind::UInt8
        ));
    }

    #[test]
    fn exact_load_normalization_is_complete_past_the_old_depth_limit() {
        let term = nested_add(80, load_chain(80, 29));
        assert_eq!(
            normalize_exact_memory_loads_in_bitvector(&term, &PureFactContext::new()),
            OldMachineTerm::constant(29)
        );

        let offset = (0..80).fold(
            AddressOffset::scaled_int32_node(load_chain(80, 7), 4),
            |offset, _| AddressOffset::raw_add(AddressOffset::constant(0), offset),
        );
        assert_eq!(
            normalize_exact_memory_loads_in_pointer_offset(&offset, &PureFactContext::new()),
            AddressOffset::constant(28)
        );
    }
}

#[cfg(test)]
#[test]
fn effect_pointer_equality_retains_exact_loads_and_explicit_offset_facts() {
    let pointer = Address::new("effect-offset".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new().store(
        pointer.clone(),
        crate::kernel::test_terms::int32_literal_value(7),
    );
    let loaded = crate::kernel::test_terms::scaled_int32_root(
        crate::kernel::test_terms::read_word(
            ProgramPoint::unplaced(&(intern_memory(memory))),
            pointer,
            crate::kernel::LoadKind::Int32,
        ),
        4,
    );
    assert!(program_pointer_offsets_proven_equal_for_effect(
        &loaded,
        &AddressOffset::constant(28).clone(),
        &PureFactContext::new(),
    ));
    assert!(!program_pointer_offsets_proven_equal_for_effect(
        &loaded,
        &AddressOffset::constant(32).clone(),
        &PureFactContext::new(),
    ));

    let left = AddressOffset::variable(Variable(901));
    let right = AddressOffset::variable(Variable(902));
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_offset_equal(&left.clone(), &right.clone()),
        true,
    );
    assert!(program_pointer_offsets_proven_equal_for_effect(
        &left.clone(),
        &right.clone(),
        &facts
    ));
    assert!(!program_pointer_offsets_proven_equal_for_effect(
        &left.clone(),
        &right.clone(),
        &PureFactContext::new()
    ));
    assert!(!program_pointer_offsets_proven_equal_for_effect(
        &left.clone(),
        &(AddressOffset::variable(Variable(903))).clone(),
        &facts,
    ));
}

#[cfg(test)]
#[test]
fn effect_pointer_equality_does_not_use_general_context_inconsistency() {
    // Surface planning; only this test reaches it from inside the kernel.

    let left = AddressOffset::variable(Variable(911));
    let right = AddressOffset::variable(Variable(912));
    let facts = PureFactContext::new()
        .assume_condition_field(crate::kernel::StoredConditionTerm::constant(false), true);
    let goal = Proposition::condition_is(
        StoredConditionTerm::address_offset_equal(&left.clone(), &right.clone()),
        true,
    );
    assert!(
        crate::kernel::search::ProofSearch::proves(&(facts), &goal),
        "the old general fallback could close this query"
    );
    assert!(!program_pointer_offsets_proven_equal_for_effect(
        &left.clone(),
        &right.clone(),
        &facts
    ));
}

#[cfg(test)]
#[test]
fn effect_pointer_equality_stops_at_the_verification_deadline() {
    let offset = AddressOffset::constant(0);
    crate::instrumentation::with_deadline(std::time::Duration::ZERO, || {
        assert!(!program_pointer_offsets_proven_equal_for_effect(
            &offset.clone(),
            &offset.clone(),
            &PureFactContext::new(),
        ));
    });
}

/// A lookup already in progress for a cell refuses re-entry without
/// unregistering the outer lookup: the guard is built only when its key is
/// new, so the refused path drops nothing.
#[cfg(test)]
#[test]
fn cell_lookup_guard_refuses_reentry_and_keeps_the_outer_lookup() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let pointer = Address::new("cell".into(), AddressOffset::constant(0));
    let outer = CellLookupGuard::enter(&memory, &pointer).expect("the first lookup registers");
    assert!(!memory_dag_cell_lookup_depth_is_zero());
    assert!(
        CellLookupGuard::enter(&memory, &pointer).is_none(),
        "re-entering the cell is a cycle"
    );
    assert!(
        !memory_dag_cell_lookup_depth_is_zero(),
        "the refused re-entry leaves the outer lookup registered"
    );
    drop(outer);
    assert!(memory_dag_cell_lookup_depth_is_zero());
}

/// Canonicalizes the loads inside a binary condition so forms differing
/// only in redundant cached cells compare and prove identically.
pub(super) fn condition_with_canonicalized_loads(
    condition: &crate::kernel::StoredConditionTerm,
) -> Option<crate::kernel::StoredConditionTerm> {
    let (format, relation, operands) = condition.producer_view().comparison()?;
    if !matches!(
        (format, relation),
        (MachineIntegerType::Int32, _) | (MachineIntegerType::UInt32, CompareRelation::Equal)
    ) {
        return None;
    }
    // A retained operand takes the root walk's structural pass; a written
    // operand is still a written word.
    enum Structural {
        Root(KernelTerm),
        // TODO(M5-delete): X root node for a written comparison operand
        Written(OldMachineTerm),
    }
    let operands = operands.map(|operand| match operand {
        MachineOperandView::Shared(root) => Structural::Root(structural_root(root)),
        MachineOperandView::Old(word) => Structural::Written(canonicalize_atomic_loads_deep(word)),
    });
    Some(StoredConditionTerm::written_machine_comparison(
        format,
        relation,
        operands.each_ref().map(|operand| match operand {
            Structural::Root(root) => MachineOperandView::Shared(root),
            Structural::Written(word) => MachineOperandView::Old(word),
        }),
    ))
}

#[cfg(test)]
mod opaque_pointer_frame_tests {
    use super::*;
    use crate::kernel::test_terms::{
        int32_literal, int32_var, read_word, root_condition, scale_int32_root, uint64_literal,
    };

    #[test]
    fn framed_integer_address_keeps_a_registered_read_and_refuses_a_stale_one() {
        use crate::kernel::eval::{capture_load_variable_registry, restore_load_variable_registry};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = SymbolicMemory::local_pointer("framed_integer_address_word");
        let initial = SymbolicMemory::new()
            .with_block(cell.base.clone(), 8)
            .store(cell.clone(), ProgramValue::uint64_literal(1));
        let state = crate::kernel::ExecutionState::new()
            .with_memory(initial)
            .begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let unregistered = capture_load_variable_registry();
        let kind = LoadKind::Bits64;
        let read = crate::kernel::KernelMemoryRead::at(point.clone(), &cell).written_read(kind);
        let address = Address::from_registered_word_address(
            RetainedUInt64::from_read(read.clone()).expect("a registered load is an address word"),
        );
        let AddressBase::PureFunctionApplication(source) = &address.base else {
            panic!("expected reconstructed address");
        };
        let source = source
            .integer_address_operand()
            .expect("reconstructed word");
        assert!(!source.has_written_machine_output());
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let transported = transport_framed_atomic_pointer(&address, &point, None)
            .expect("the observed cell is unchanged");
        let AddressBase::PureFunctionApplication(operand) = &transported.base else {
            panic!("expected reconstructed address");
        };
        let operand = operand.integer_address_operand().expect("transported word");
        let (format, selected) = operand
            .written_machine_read()
            .expect("transport preserves the read");
        let (selected_point, selected_cell, selected_kind) = selected.written_read_parts();
        assert_eq!(format, MachineIntegerType::UInt64);
        let expected_point = point
            .point_for_read(&cell, kind)
            .unwrap_or_else(|| point.clone());
        assert!(selected_point.written_read_key() == expected_point.written_read_key());
        assert_eq!((selected_cell, selected_kind), (&cell, kind));
        assert_eq!(selected.identity(), read.identity());
        assert!(!source.has_written_machine_output());
        assert!(!operand.has_written_machine_output());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );

        let changed = state.clone().with_memory(
            state
                .memory()
                .clone()
                .store(cell, ProgramValue::uint64_literal(2)),
        );
        restore_load_variable_registry(&unregistered);
        assert!(!read.is_registered());
        let loads = crate::kernel::interned_load_contents();
        assert!(
            transport_framed_atomic_pointer(&address, &changed.program_point(), None).is_none()
        );
        assert_eq!(crate::kernel::interned_load_contents(), loads);
    }

    /// `state` after storing `value` at `address`: one recorded step on its
    /// path, where the touch index names that store as the cell's version.
    fn after_store(
        state: &crate::kernel::ExecutionState,
        address: Address,
        value: ProgramValue,
    ) -> crate::kernel::ExecutionState {
        state
            .clone()
            .with_memory(state.memory().clone().store(address, value))
    }

    // Exercise the same explicit primitive as a Surface preserve tactic: observe
    // both endpoints, narrow the supplied separation, and apply one effect.
    fn explicit_pointer_store_frame(
        before: &SymbolicMemory,
        after: &SymbolicMemory,
        field: &Address,
        write: &Address,
        facts: &PureFactContext,
    ) -> Option<(Pointer, Proposition)> {
        let resource = |p: Address, bytes| {
            Resource::Memory(MemoryRange::new_with_element_width(
                p,
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&1u32.into()),
                bytes,
            ))
        };
        let changed = resource(write.clone(), 4);
        let kept = resource(field.clone(), 8);
        if !facts.proves_resource_separate(&changed, &kept) {
            return None;
        }
        let entry = ExecutionState::new().with_memory(before.clone());
        let exit = entry.clone().with_memory(after.clone());
        let observe = |state: &ExecutionState| {
            let paths = crate::kernel::eval::evaluate_logical_memory_load_paths(
                state.memory(),
                field.clone(),
                ProgramType::Int32Pointer,
                Default::default(),
                Vec::new(),
                &PureFactContext::new(),
            );
            let [path] = paths.as_slice() else {
                panic!("one logical read")
            };
            let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &path.outcome else {
                panic!("pointer observation")
            };
            crate::kernel::eval::typed_reads::record_at(
                &state.program_point(),
                field,
                &ProgramValue::Pointer(value.clone()),
            );
            value.clone()
        };
        let before_value = observe(&entry);
        let after_value = observe(&exit);
        let result = Proposition::condition_is(
            StoredConditionTerm::reduced_pointer_equal(&after_value.clone(), &before_value),
            true,
        );
        let footprint =
            crate::kernel::RegionFootprint::transition("selected".into(), &entry, &exit);
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: Box::new(kept),
        };
        crate::kernel::proof::preservation::apply(&separation, None, &result, None, |p| {
            p == &separation
        })
        .unwrap();
        Some((after_value, result))
    }

    #[test]
    fn complete_pointer_domains_follow_numeric_storage_equality_only() {
        let _session = crate::kernel::VerificationSession::enter();
        let [a, b, c, d] = [1, 2, 3, 4].map(|id| Address::symbolic(Variable(9_880_450 + id)));
        let memory = intern_memory(SymbolicMemory::new());
        let left = Address::loaded_value(&memory, &a);
        let right = Address::loaded_value(&memory, &d);
        let address_equality = |a: &Address, b: &Address| {
            root_condition::uint64_equal(
                crate::kernel::test_terms::integer_address(a),
                crate::kernel::test_terms::integer_address(b),
            )
        };
        let numbers_only =
            PureFactContext::new().assume_condition_field(address_equality(&left, &right), true);
        assert!(!pointer_read_provenance_equal(&left, &right, &numbers_only));
        let mut same_storage = PureFactContext::new();
        for (a, b) in [(&a, &b), (&c, &d), (&b, &c)] {
            same_storage = same_storage.assume_condition_field(address_equality(a, b), true);
        }
        assert!(pointer_read_provenance_equal(&left, &right, &same_storage));
        assert!(pointer_read_bounds_equal(&left, &right, &same_storage));
        let overwritten = intern_memory(memory.memory().clone().store(
            a.offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ));
        let changed = Address::loaded_value(&overwritten, &d);
        assert!(!pointer_read_provenance_equal(
            &left,
            &changed,
            &same_storage
        ));
        assert!(!pointer_read_bounds_equal(&left, &changed, &same_storage));
    }

    #[test]
    fn complete_pointer_read_addresses_follow_a_shared_unchanged_source() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_880_490));
        let base = intern_memory(SymbolicMemory::new());
        let left = intern_memory(
            base.memory()
                .clone()
                .store(field.offset_by_bytes(8), ProgramValue::uint64_literal(1)),
        );
        let a = Address::loaded_value(&left, &field);
        let context = PureFactContext::new();
        let changed = intern_memory(base.memory().clone().store(
            field.offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ));
        assert!(!complete_pointer_reads_equal_across_frame(
            &a,
            &Address::loaded_value(&changed, &field),
            &context,
        ));
    }

    #[test]
    fn complete_pointer_read_addresses_use_exact_retained_typed_producers() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_880_491));
        let base = SymbolicMemory::new();
        let left = intern_memory(
            base.clone()
                .store(field.offset_by_bytes(8), ProgramValue::uint64_literal(1)),
        );
        let right =
            intern_memory(base.store(field.offset_by_bytes(16), ProgramValue::uint64_literal(2)));
        let cell_bits = |memory: &SharedMemory| {
            read_word(ProgramPoint::at(memory), field.clone(), LoadKind::Int32)
        };
        let read = |memory: &SharedMemory| {
            Address::loaded_from_operand(MachineOperandView::Shared(&cell_bits(memory))).unwrap()
        };
        let a = read(&left);
        let b = read(&right);
        // A pointer read names its typed producer's exact definition.
        for value in [&a, &b] {
            let definition = value.as_loaded_value().expect("a typed pointer read");
            assert_eq!(definition.defining_address, field);
            assert_eq!(definition.displacement, AddressOffset::constant(0));
        }
        let context = PureFactContext::new();
        assert!(!complete_pointer_reads_equal_across_frame(
            &a,
            &b.offset_by_bytes(8),
            &context
        ));
        // Arithmetic resemblance to a typed producer supplies no read
        // identity: an address indexed by the cell's scalar is not the read.
        let scalar_indexed =
            field.offset_by_elements(MachineOperandView::Shared(&cell_bits(&right)), 4);
        assert!(!complete_pointer_reads_equal_across_frame(
            &a,
            &scalar_indexed,
            &context
        ));
        let changed = intern_memory(right.memory().clone().store(
            field.offset_by_bytes(4),
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::from_written_word(
                0u32.into(),
            )),
        ));
        let c = read(&changed);
        assert!(c.as_loaded_value().is_some());
        assert!(!complete_pointer_reads_equal_across_frame(&a, &c, &context));
    }

    #[test]
    fn complete_pointer_domain_uses_explicit_whole_header_separation() {
        let _session = crate::kernel::VerificationSession::enter();
        let header = Address::symbolic(Variable(9_880_410));
        let field = header.clone().offset_by_bytes(8);
        let buffer = Address::symbolic(Variable(9_880_411));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(before.memory().clone().store(
            buffer.clone().offset_by_bytes(4),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        ));
        let read = |retained_state: &SharedMemory| Address::loaded_value(retained_state, &field);
        let separation = |header_words: u32| Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(MemoryRange::new(
                header.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&header_words.into()),
            ))),
            right: Box::new(Resource::Memory(MemoryRange::new(
                buffer.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&8u32.into()),
            ))),
        };
        let empty = PureFactContext::new();
        let context = empty.clone().assume_proposition(separation(4));
        assert!(!pointer_read_provenance_equal(
            &read(&before),
            &read(&after),
            &empty
        ));
        let too_short = empty.assume_proposition(separation(1));
        assert!(!pointer_read_provenance_equal(
            &read(&before),
            &read(&after),
            &too_short
        ));
        let overwritten = intern_memory(after.memory().clone().store(
            field.clone().offset_by_bytes(4),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(0u32.into())),
        ));
        assert!(!pointer_read_provenance_equal(
            &read(&before),
            &read(&overwritten),
            &context
        ));
        assert!(!pointer_read_bounds_equal(
            &read(&before),
            &read(&overwritten),
            &context
        ));
    }

    #[test]
    fn copied_pointer_value_uses_explicit_whole_header_separation() {
        let _session = crate::kernel::VerificationSession::enter();
        let _reads = crate::kernel::TransportReadScope::enter();
        let header = Address::symbolic(Variable(9_880_420));
        let field = header.clone().offset_by_bytes(8);
        let buffer = Address::symbolic(Variable(9_880_421));
        let target = Address::symbolic(Variable(9_880_422));
        let stored = Pointer::new(target.clone(), ProgramType::Int32Pointer).with_bounds(Some(
            SubobjectBounds::new(target, crate::kernel::MachineOperandView::Old(&4u32.into())),
        ));
        let before =
            SymbolicMemory::new().store(field.clone(), ProgramValue::Pointer(stored.clone()));
        let write = buffer.clone().offset_by_bytes(4);
        let memory = intern_memory(
            before
                .clone()
                .without_possible_aliasing_cells(&write, 4, &PureFactContext::new())
                .store(
                    write.clone(),
                    ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(
                        7u32.into(),
                    )),
                ),
        );
        let read = |memory: &SharedMemory| {
            Pointer::from_read(
                stored.address().clone(),
                ProgramType::Int32Pointer,
                memory,
                &field,
            )
        };
        let separation = |words: u32| Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(MemoryRange::new(
                header.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&words.into()),
            ))),
            right: Box::new(Resource::Memory(MemoryRange::new(
                buffer.clone(),
                crate::kernel::MachineOperandView::Old(&0u32.into()),
                crate::kernel::MachineOperandView::Old(&8u32.into()),
            ))),
        };
        let empty = PureFactContext::new();
        assert!(!empty.pointer_provenance_match(&read(&memory), &stored));
        let context = empty.clone().assume_proposition(separation(4));
        let (observed, equality) =
            explicit_pointer_store_frame(&before, memory.memory(), &field, &write, &context)
                .unwrap();
        let context = context.assume_proposition(equality);
        assert!(context.pointer_provenance_match(&observed, &stored));
        // Provenance matching includes the complete pointer's subobject bounds.
        let too_short = empty.assume_proposition(separation(1));
        assert!(
            explicit_pointer_store_frame(&before, memory.memory(), &field, &write, &too_short)
                .is_none()
        );
        assert!(!too_short.pointer_provenance_match(&read(&memory), &stored));
        let partial = intern_memory(memory.memory().clone().store(
            field.clone().offset_by_bytes(4),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(0u32.into())),
        ));
        assert!(!context.pointer_provenance_match(&read(&partial), &stored));
    }

    fn setup() -> (Address, Address, Address, Proposition, Proposition) {
        let field = Address::new(
            AddressBase::Concrete("local:opaque-frame".into()),
            AddressOffset::constant(0),
        );
        let write = Address::symbolic(Variable(9_880_001));
        let argument = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(128));
        let alias = Proposition::condition_is(
            StoredConditionTerm::address_equal(&write.clone(), &argument.clone()),
            true,
        );
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                field.clone(),
                MachineOperandView::Shared(&int32_literal(0)),
                MachineOperandView::Shared(&int32_literal(1)),
                8,
            ))),
            right: Box::new(Resource::Memory(MemoryRange::new_with_element_width(
                argument.clone(),
                MachineOperandView::Shared(&int32_literal(0)),
                MachineOperandView::Shared(&int32_literal(1)),
                4,
            ))),
        };
        (field, write, argument, alias, separation)
    }

    #[test]
    fn aliased_store_frame_selects_an_exact_alias_and_separation() {
        let (field, write, _, alias, separation) = setup();
        let assumptions = PureFactContext::new()
            .assume_proposition(alias.clone())
            .assume_proposition(separation.clone());
        assert!(
            typed_store_separated_ranges_evidence(&write, 4, &field, 8, &assumptions).is_some(),
            "one exact alias must select the stated range separation"
        );
        for remaining in [alias, separation] {
            let missing = PureFactContext::new().assume_proposition(remaining);
            assert!(
                typed_store_separated_ranges_evidence(&write, 4, &field, 8, &missing).is_none()
            );
        }
    }

    #[test]
    fn bounded_pointer_read_preserves_value_across_forgotten_cache() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(128));
        let possible_write = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(9_880_201)), 4),
        );
        let stored = Address::symbolic(Variable(9_880_202));
        let memory = SymbolicMemory::new().store(
            field.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int32Pointer),
        );
        let memory =
            memory.without_possible_aliasing_cells(&possible_write, 4, &PureFactContext::new());
        let retained_state = intern_memory(memory);
        assert!(matches!(
            retained_state.derivation().as_deref(),
            Some(MemoryDerivation::CellsForgotten { .. })
        ));
        let context = PureFactContext::new();
        // Each read is made at a point on a path, where the touch index names
        // the step that last changed its cell.
        let written = ExecutionState::new().with_memory(SymbolicMemory::new().store(
            field.clone(),
            ProgramValue::typed_pointer(stored.clone(), ProgramType::Int32Pointer),
        ));
        let forgotten =
            written
                .clone()
                .with_memory(written.memory().clone().without_possible_aliasing_cells(
                    &possible_write,
                    4,
                    &PureFactContext::new(),
                ));
        let read_from = |memory: SymbolicMemory| {
            let point = forgotten.clone().with_memory(memory).program_point();
            Address::loaded_value_at(&point, &field)
        };
        let read = Address::loaded_value_at(&forgotten.program_point(), &field);
        assert!(pointer_read_has_recorded_value(&read, &stored, &context));
        let replacement = Address::symbolic(Variable(9_880_203));
        let changed = read_from(forgotten.memory().clone().store(
            field.clone(),
            ProgramValue::typed_pointer(replacement.clone(), ProgramType::Int32Pointer),
        ));
        assert!(!pointer_read_has_recorded_value(
            &changed, &stored, &context
        ));
        assert!(pointer_read_has_recorded_value(
            &changed,
            &replacement,
            &context
        ));
        for address in [field.clone(), field.offset_by_bytes(4), possible_write] {
            let changed = read_from(
                forgotten
                    .memory()
                    .clone()
                    .store(address, crate::kernel::test_terms::int32_literal_value(7)),
            );
            assert!(!pointer_read_has_recorded_value(
                &changed, &stored, &context
            ));
        }
    }

    #[test]
    fn opaque_pointer_transport_requires_unchanged_field_bytes() {
        let (field, _, argument, _, separation) = setup();
        let before = intern_memory(SymbolicMemory::default().with_block("local:opaque-frame", 8));
        let read = WrittenMachineRead::named(
            ProgramPoint::at(&before),
            Box::new(field.clone()),
            LoadKind::Int32,
        );
        let variable = crate::kernel::eval::name_written_load(&read).0;
        let pointer = Address::symbolic(variable);
        let source = Proposition::condition_is(
            StoredConditionTerm::address_equal(&pointer.clone(), &argument.clone()),
            true,
        );
        let assumptions = PureFactContext::new()
            .assume_proposition(source.clone())
            .assume_proposition(separation.clone());
        let changed = before
            .memory()
            .clone()
            .store(field, ProgramValue::pointer(argument));
        assert!(
            prove_program_condition_fact_transport(
                &source,
                &crate::kernel::ProgramPoint::of_memory(&changed),
                &assumptions
            )
            .is_none()
        );
    }

    #[test]
    fn wide_alias_reads_share_one_version_on_a_path() {
        let _session = crate::kernel::VerificationSession::enter();
        let left_pointer = Address::symbolic(Variable(9_880_610));
        let right_pointer = Address::symbolic(Variable(9_880_611));
        let alias = Proposition::condition_is(
            StoredConditionTerm::address_equal(&left_pointer.clone(), &right_pointer.clone()),
            true,
        );
        let context = PureFactContext::new().assume_proposition(alias);
        // Both reads see the store through the left pointer as their cell's
        // version: one recorded change, read through two equal pointers.
        let written = after_store(
            &crate::kernel::ExecutionState::new(),
            left_pointer.clone(),
            ProgramValue::uint64_literal(5),
        );
        let left = read_word(
            written.program_point(),
            left_pointer.clone(),
            LoadKind::Bits64,
        );
        let right = read_word(
            written.program_point(),
            right_pointer.clone(),
            LoadKind::Bits64,
        );
        assert!(wide_read_has_recorded_value(&left, &right, &context));
        assert!(wide_read_has_recorded_value(&right, &left, &context));
        assert!(!wide_read_has_recorded_value(
            &left,
            &right,
            &PureFactContext::new(),
        ));
        let narrow = read_word(
            written.program_point(),
            right_pointer.clone(),
            LoadKind::Int32,
        );
        assert!(!wide_read_has_recorded_value(&left, &narrow, &context));
        let overwritten = after_store(
            &written,
            right_pointer.clone(),
            ProgramValue::uint64_literal(7),
        );
        let overwritten = read_word(overwritten.program_point(), right_pointer, LoadKind::Bits64);
        assert!(!wide_read_has_recorded_value(&left, &overwritten, &context));
    }

    #[test]
    fn wide_value_uses_the_versions_store_and_rejects_overwrites() {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(9_880_401)), 4),
        );
        let write = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(9_880_402)), 4),
        );
        let alias = Proposition::condition_is(
            StoredConditionTerm::address_equal(&write.clone(), &address.clone()),
            true,
        );
        let context = PureFactContext::new().assume_proposition(alias);
        let value = uint64_literal(42);
        let entry = crate::kernel::ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block("local:wide-unrelated", 4));
        let unrelated = after_store(
            &entry,
            Address::new(
                AddressBase::Concrete("local:wide-unrelated".into()),
                AddressOffset::constant(0),
            ),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let source = after_store(&unrelated, write.clone(), ProgramValue::uint64_literal(42));
        let read_at = |state: &crate::kernel::ExecutionState| {
            read_word(state.program_point(), address.clone(), LoadKind::Bits64)
        };
        let direct = read_at(&source);
        assert!(wide_read_has_recorded_value(&direct, &value, &context));
        assert!(!wide_read_has_recorded_value(
            &direct,
            &value,
            &PureFactContext::new()
        ));
        let replacement = uint64_literal(7);
        let changed = read_at(&after_store(
            &source,
            write.clone(),
            ProgramValue::uint64_literal(7),
        ));
        assert!(!wide_read_has_recorded_value(&changed, &value, &context));
        assert!(wide_read_has_recorded_value(
            &changed,
            &replacement,
            &context
        ));
        for at in [write.clone(), write.offset_by_bytes(4)] {
            let changed = read_at(&after_store(
                &source,
                at,
                crate::kernel::test_terms::int32_literal_value(7),
            ));
            assert!(!wide_read_has_recorded_value(&changed, &value, &context));
        }
        let unknown = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(9_880_403)), 4),
        );
        let forgotten =
            source
                .clone()
                .with_memory(source.memory().without_possible_aliasing_cells(
                    &unknown,
                    4,
                    &PureFactContext::new(),
                ));
        assert!(wide_read_has_recorded_value(
            &read_at(&forgotten),
            &value,
            &context
        ));
        let changed = read_at(&after_store(
            &source,
            unknown,
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        let (proved, diagnostics) =
            capture_read_resolutions(|| wide_read_has_recorded_value(&changed, &value, &context));
        assert!(!proved);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(diagnostics[0].reason, "a narrower store to the cell");
        assert!(diagnostics[0].recovered.is_none());
        // Nested capture consumes only its own query; the outer written check
        // is restored and never inherits a speculative inner query.
        let (_, outer) = capture_read_resolutions(|| {
            let (_, inner) = capture_read_resolutions(|| {
                wide_read_has_recorded_value(&changed, &value, &context)
            });
            assert_eq!(inner.len(), 1);
        });
        assert!(outer.is_empty());
    }

    #[test]
    fn a_wide_numeric_read_observes_bits_without_copying_the_pointer_record() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(9_880_490));
        let bits = uint64_literal(17);
        let number = ProgramValue::uint64_literal(17);
        let word = number
            .clone()
            .complete_word(Address::symbolic(Variable(9_880_491)));
        let context = PureFactContext::new();
        let same_value = || {
            crate::kernel::reasoning::program_values_proven_equal_for_memory_resolution(
                &word, &number, &context,
            )
        };
        assert!(!same_value());
        let state = after_store(
            &crate::kernel::ExecutionState::new(),
            field.clone(),
            word.clone(),
        );
        let read = read_word(state.program_point(), field, LoadKind::Bits64);
        assert!(wide_read_has_recorded_value(&read, &bits, &context));
        assert!(wide_read_has_recorded_value(&bits, &read, &context));
        assert!(!same_value());
    }

    // TODO(M5-delete): pins `canonicalize_atomic_loads` and `canonical_term`,
    // which take and return written words; delete with those routes.
    #[test]
    fn cached_canonical_words_keep_each_integer_address_declaration() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Int, CScalarClass::Char],
            [CScalarClass::Char, CScalarClass::Int],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let address = Address::symbolic(Variable(998897));
            let inputs = classes.map(|class| {
                OldMachineTerm::IntegerAddress(
                    Box::new(address.clone()),
                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                )
            });
            for (input, class) in inputs.iter().zip(classes).cycle().take(4) {
                for selected in [
                    canonicalize_atomic_loads(input),
                    crate::kernel::canonical_term(input),
                ] {
                    let OldMachineTerm::IntegerAddress(selected, declaration) = selected else {
                        panic!("integer address")
                    };
                    assert_eq!(*selected, address);
                    assert_eq!(declaration.class(), Some(CAccessClass::Scalar(class)));
                }
            }
        }
    }

    #[test]
    fn narrow_widening_checks_a_selected_read_without_exporting_it() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(192));
        let state = after_store(
            &crate::kernel::ExecutionState::new(),
            field.clone(),
            ProgramValue::UInt8(RetainedUInt8::literal(129)),
        );
        let source = MachineIntegerType::UInt8;
        let destination = MachineIntegerType::Int32;
        let read =
            crate::kernel::KernelMemoryRead::at(state.program_point().for_exact_read(), &field)
                .scalar_operand(source, LoadKind::UInt8);
        let promoted = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            source,
            destination,
            read.clone(),
        );
        let context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        for (bits, expected) in [(129, true), (7, false)] {
            let value = KernelTerm::written_machine_literal(destination, bits);
            assert_eq!(
                narrow_read_has_recorded_value(
                    MachineOperandView::Shared(&promoted),
                    MachineOperandView::Shared(&value),
                    &context,
                ),
                expected,
            );
        }
        assert!(!read.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    // TODO(M5-delete): the second half pins the written route's diagnostic
    // (a written-word query) and `uint64_values_known_equal`, which takes
    // written words; convert when that route and API take roots.
    #[test]
    fn recovered_wide_word_uses_current_equality_closure() {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(128));
        let parent = Address::symbolic(Variable(9_880_501));
        let alias = Address::symbolic(Variable(9_880_502));
        let equality = Proposition::condition_is(
            StoredConditionTerm::address_equal(&parent.clone(), &alias.clone()),
            true,
        );
        let context = PureFactContext::new().assume_proposition(equality);
        let stored = OldMachineTerm::IntegerAddress(
            Box::new(parent.clone()),
            crate::kernel::AddressObjectClass::NONE,
        );
        let wanted = OldMachineTerm::IntegerAddress(
            Box::new(alias),
            crate::kernel::AddressObjectClass::NONE,
        );
        assert_ne!(stored, wanted);
        assert!(context.uint64_values_known_equal(&stored, &wanted));
        let state = after_store(
            &crate::kernel::ExecutionState::new(),
            field.clone(),
            ProgramValue::UInt64(
                RetainedUInt64::from_operator_result(KernelTerm::numeric_address_term(
                    MachineIntegerType::UInt64,
                    &parent,
                    crate::kernel::AddressObjectClass::NONE,
                ))
                .expect("explicit UInt64 address projection"),
            ),
        );
        let shared_read =
            crate::kernel::KernelMemoryRead::at(state.program_point().for_exact_read(), &field)
                .scalar_operand(MachineIntegerType::Int64, LoadKind::Bits64);
        let shared_wanted = KernelTerm::written_machine_operand(MachineIntegerType::Int64, &wanted);
        let left = MachineOperandView::Shared(&shared_read);
        let right = MachineOperandView::Shared(&shared_wanted);
        let exports = KernelTermExport::machine_export_count();
        assert!(wide_read_has_recorded_value(left, right, &context));
        assert!(wide_read_has_recorded_value(right, left, &context));
        let (proved, diagnostics) = capture_read_resolutions(|| {
            wide_read_has_recorded_value(left, right, &PureFactContext::new())
        });
        assert!(!proved);
        assert_eq!(diagnostics.len(), 1);
        assert_eq!(
            diagnostics[0].expected,
            StoredMachineTerm::from_written_word(MachineIntegerType::UInt64, wanted.clone()),
        );
        assert!(!shared_read.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let read = crate::kernel::OldMachineTerm::read_named(
            state.program_point(),
            field,
            LoadKind::Bits64,
        );
        assert!(wide_read_has_recorded_value(&read, &wanted, &context));
        assert!(wide_read_has_recorded_value(&wanted, &read, &context));
        let (proved, diagnostics) = capture_read_resolutions(|| {
            wide_read_has_recorded_value(&read, &wanted, &PureFactContext::new())
        });
        assert!(!proved);
        assert_eq!(diagnostics.len(), 1);
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.reason, "a store of the whole cell");
        assert!(diagnostic.recovered.is_some());
        assert!(!diagnostic.equal);
        assert_eq!(
            diagnostic.expected,
            StoredMachineTerm::from_written_word(MachineIntegerType::UInt64, wanted.clone()),
        );
        assert_eq!(
            diagnostic.query,
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int64,
                CompareRelation::Equal,
                [&read, &wanted].map(MachineOperandView::Old),
            ),
        );
        assert_eq!(diagnostic.version.as_ref(), Some(&diagnostic.producer));
        let mut labels = crate::surface::proof_diagnostics::render::MemoryStateLabels::ambient();
        let rendered = crate::surface::proof_diagnostics::render::render_read_resolution(
            diagnostic,
            &mut labels,
        );
        assert!(rendered.contains("recovered word equality:"), "{rendered}");
        assert!(
            rendered.contains("equality check: not proved"),
            "{rendered}"
        );
        assert!(rendered.contains("producer source: state#"), "{rendered}");
        assert!(!rendered.contains("…"), "{rendered}");
        assert!(wide_read_has_recorded_value(&read, &wanted, &context));
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/memory_history/opaque_pointer_frame_tests.rs");
    }
}

#[cfg(test)]
mod canonical_numeric_run_tests {
    use super::*;
    use crate::kernel::primitives::{CellRun, IndexIntervals, RunValueMode};

    #[test]
    fn deep_canonicalization_retains_structural_numeric_run_addresses() {
        let _session = crate::kernel::VerificationSession::enter();
        let index_cell = Address::new("canonical-index".into(), AddressOffset::constant(0));
        let source = intern_memory(
            SymbolicMemory::new()
                .with_block("canonical-index", 4)
                .store(
                    index_cell.clone(),
                    crate::kernel::test_terms::int32_literal_value(8),
                ),
        );
        let base = Address::new(
            "canonical-run".into(),
            crate::kernel::test_terms::scaled_int32_root(
                crate::kernel::test_terms::read_word(
                    ProgramPoint::at(&source),
                    index_cell,
                    LoadKind::Int32,
                ),
                1,
            ),
        );
        let canonical_base = canonicalize_pointer_loads(&base);
        assert_eq!(canonical_base, base);
        let mut holes = IndexIntervals::default();
        holes.insert(3);
        let run = CellRun::new(base, 1, ProgramType::UInt8, 8, source, holes);
        let mut memory = SymbolicMemory::new();
        std::sync::Arc::make_mut(&mut memory.cells).add_run(run.clone());
        let canonical = canonical_memory_deep(&memory);
        for index in 0..8 {
            let pointer = canonical_base.offset_by_bytes(index);
            if index == 3 {
                assert!(canonical.cells.get(&pointer).is_none());
            } else {
                assert_eq!(canonical.cells.get(&pointer), Some(run.value(index)));
            }
        }
    }

    #[test]
    fn canonical_float_cells_keep_selected_reads_and_fold_known_inputs() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("canonical-float".into(), AddressOffset::constant(0));
        let source = intern_memory(
            SymbolicMemory::new()
                .with_block("canonical-float", 8)
                .store(
                    cell.clone(),
                    crate::kernel::test_terms::int32_literal_value(8),
                ),
        );
        let input = crate::kernel::test_terms::read_word(
            ProgramPoint::at(&source),
            cell.clone(),
            LoadKind::Int32,
        );
        let machine_exports = KernelTermExport::machine_export_count();
        let float_exports = KernelTermExport::float_export_count();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let selected =
                KernelTerm::float_read(format, ProgramPoint::at(&source), cell.shared().clone());
            let converted =
                KernelTerm::float_convert(format, ProgramType::Int32, input.clone()).unwrap();
            let branch = |value: &KernelTerm| {
                let guard =
                    KernelTerm::float_classify(format, FloatClassification::Finite, value.clone())
                        .unwrap();
                KernelTerm::conditional_raw(
                    KernelType::Program(format.program_type()),
                    [guard, value.clone(), selected.clone()],
                )
            };
            let root = branch(&converted);
            let memory = SymbolicMemory::new()
                .with_block("canonical-float", 8)
                .store(cell.clone(), format.retain(root.clone()));
            let canonical = canonical_memory_deep(&memory);
            let stored = canonical.cells.get(&cell).unwrap();
            let literal = format.literal_from_bits(match format {
                KernelFloatType::Float32 => u64::from(8f32.to_bits()),
                KernelFloatType::Float64 => 8f64.to_bits(),
            });
            assert_eq!(
                FloatOperandView::from_value(&stored)
                    .unwrap()
                    .retained_operand(),
                branch(&literal)
            );
            let opaque = |arg| {
                KernelTerm::opaque_float_call(
                    format,
                    "opaque".into(),
                    vec![WrittenWordSlot::rewritten_argument(arg).unwrap()],
                )
            };
            let call = opaque(input.clone());
            // A newly built opaque call owns a distinct set of exact slots.
            // Check the selected argument, then require a second pass to keep it.
            let folded = structural_root(&call);
            let (name, [argument]) = folded.node().written_word_slots().unwrap() else {
                panic!("one retained call argument")
            };
            assert_eq!(name, "opaque");
            assert!(matches!(
                argument.written_leaf(),
                Some(crate::kernel::WrittenMachineLeaf::Literal(
                    MachineIntegerType::Int32,
                    8
                ))
            ));
            assert_eq!(structural_root(&folded), folded);
            for term in [&input, &converted, &selected, &root, &call, &folded] {
                assert!(!term.has_cached_machine_leaf(), "{term:?}");
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
        assert_eq!(KernelTermExport::float_export_count(), float_exports);
    }

    #[test]
    fn canonical_boolean_cells_keep_their_exact_roots() {
        // A Boolean cell keeps its root through the deep walk: a literal its
        // bits and a cast its condition, so distinct cells stay distinct.
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("canonical-bool".into(), AddressOffset::constant(0));
        let with_bool = |value: RetainedBool| {
            SymbolicMemory::new()
                .with_block("canonical-bool", 1)
                .store(cell.clone(), ProgramValue::Bool(value))
        };
        let cast = |id| {
            with_bool(RetainedBool::from_truth(&StoredConditionTerm::variable(
                Variable(id),
            )))
        };
        let memories = [
            with_bool(RetainedBool::literal(true)),
            with_bool(RetainedBool::literal(false)),
            cast(1_398_001),
            cast(1_398_002),
        ];
        let canonical = memories.each_ref().map(canonical_memory_deep);
        for (memory, canonical) in memories.iter().zip(&canonical) {
            assert!(canonical.cells.get(&cell) == memory.cells.get(&cell));
        }
        for (index, left) in canonical.iter().enumerate() {
            for right in &canonical[index + 1..] {
                assert!(left != right);
            }
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/memory_history/canonical_numeric_run_tests.rs");
    }
}

#[cfg(test)]
mod pointer_store_endpoint_tests {
    use super::*;

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/memory_history/pointer_store_endpoint_tests.rs");
    }
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;

    #[test]
    fn recorded_releases_keep_wide_byte_ranges() {
        let _session = crate::kernel::VerificationSession::enter();
        let allocation = Address::new(AddressBase::Heap(1), AddressOffset::constant(0));
        let size = AllocationSize::uint64(crate::kernel::test_terms::stored(
            crate::kernel::test_terms::uint64_literal(1 << 33),
        ));
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(allocation.clone(), size.clone())
            .expect("a fresh allocation claim");
        let start = ExecutionState::new()
            .with_memory(memory)
            .begin_function_entry_memory();
        let facts = PureFactContext::new();
        let freed = start
            .memory()
            .clone()
            .free_heap_block(&allocation, &facts)
            .expect("the allocation is live");
        let retired = start
            .memory()
            .clone()
            .retire_contract_heap_allocation_claim(&allocation, &size, &facts);
        for memory in [freed, retired] {
            let mut end = start.clone().with_memory(memory);
            end.complete_staged_memory();
            let writes = RecordedWrites::between(start.path_link(), end.path_link())
                .expect("the release follows the entry state");
            assert_eq!(writes.ended.len(), 1);
            assert_eq!(writes.ended[0].0, size.byte_range(allocation.clone()));
        }
    }

    // Resource comparison may see two unequal native endpoints or mixed kinds.
    #[test]
    fn wide_resource_matching_refuses_signed_endpoint_comparison() {
        let base = Address::symbolic(Variable(984_200));
        let wide = MemoryRange::new_wide(
            base.clone(),
            MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(0)),
            MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(1 << 33)),
            4,
        );
        let other = MemoryRange::new_wide(
            base.clone(),
            MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(0)),
            MachineOperandView::Shared(&crate::kernel::test_terms::uint64_literal(2 << 33)),
            4,
        );
        let narrow = MemoryRange::new(
            base,
            crate::kernel::MachineOperandView::Old(&0u32.into()),
            crate::kernel::MachineOperandView::Old(&1u32.into()),
        );
        let facts = PureFactContext::new();
        assert!(resources_directly_match(
            &Resource::Memory(wide.clone()),
            &Resource::Memory(wide.clone()),
            &facts
        ));
        for right in [other, narrow] {
            assert!(!resources_directly_match(
                &Resource::Memory(wide.clone()),
                &Resource::Memory(right),
                &facts
            ));
        }
    }
}

#[cfg(test)]
mod borrow_partition_tests {
    use super::*;
    use crate::kernel::borrows::{BorrowBinding, BorrowLedger};

    fn range(id: u64) -> MemoryRange {
        MemoryRange::new(
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(id)),
            ),
            crate::kernel::MachineOperandView::Old(&0u32.into()),
            crate::kernel::MachineOperandView::Old(&1u32.into()),
        )
    }

    fn resources() -> (ResourceContext, ResourceContext, MemoryRange, MemoryRange) {
        let write = range(901_001);
        let read = range(901_002);
        let view = ResourceFact::view_memory(read.clone());
        let bare = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_memory(write.clone()))
            .unchecked_with_fact(view.clone());
        let support = bare.occurrences_for_fact(&view)[0];
        let ledger = BorrowLedger::new();
        let holder = ledger.fresh_participant().unwrap();
        let opening = ledger
            .borrowed_contract_input(holder, support, view.clone(), None)
            .unwrap();
        let ledger = ledger.apply(&opening.transition).unwrap();
        assert!(ledger.permits_view(
            holder,
            &opening.description,
            opening.root_share,
            &PureFactContext::new()
        ));
        let bound = bare.clone().with_borrow_dependency(
            support,
            BorrowBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
                viewed: view,
                hold: None,
            },
        );
        (bare, bound, write, read)
    }

    #[test]
    fn borrow_partition_evidence_requires_live_binding_and_no_overlap() {
        let (bare, bound, write, read) = resources();
        let proposition = Proposition::ResourceComposition(bound.clone());
        let context = PureFactContext::new().assume_proposition(proposition.clone());
        assert!(
            typed_store_separated_ranges_evidence(write.base(), 4, read.base(), 4, &context)
                .is_some()
        );
        let missing = PureFactContext::new()
            .assume_proposition(Proposition::ResourceComposition(bare.clone()));
        assert!(
            typed_store_separated_ranges_evidence(write.base(), 4, read.base(), 4, &missing)
                .is_none()
        );
        let overlapping = context.assume_condition_field(
            StoredConditionTerm::address_equal(&write.base().clone(), &read.base().clone()),
            true,
        );
        assert!(
            typed_store_separated_ranges_evidence(write.base(), 4, read.base(), 4, &overlapping)
                .is_none()
        );

        // Only metadata changes: the resource store itself is shared.
        let installed = missing.assume_proposition(proposition);
        assert!(
            typed_store_separated_ranges_evidence(write.base(), 4, read.base(), 4, &installed)
                .is_some()
        );
        let occurrence = bound.occurrences_for_fact(&ResourceFact::view_memory(read.clone()))[0];
        let removed = bound
            .clone()
            .without_bound_view_occurrence(occurrence, bound.borrow_dependency(occurrence).unwrap())
            .unwrap()
            .unchecked_with_fact(ResourceFact::view_memory(read.clone()));
        assert!(!removed.proves_borrow_partition_separate(&write, &read));
    }

    #[test]
    fn borrow_partition_binding_journal_tracks_branches_and_ignores_repeated_binding() {
        let (bare, bound, _, read) = resources();
        let occurrence = bound.occurrences_for_fact(&ResourceFact::view_memory(read))[0];
        let binding = bound.borrow_dependency(occurrence).unwrap().clone();
        let initial =
            crate::kernel::borrows::BorrowBindings::from_state(bare.borrow_dependency_state());
        let left = initial.with_inserted(occurrence, binding.clone());
        let right = initial.with_inserted(occurrence, binding.clone());
        // Equal-length branches have distinct updates; neither is a prefix.
        assert_eq!(
            left.state().changed_occurrences_since(&right.state()),
            vec![occurrence, occurrence]
        );
        let removed = left.without(occurrence);
        assert_eq!(
            removed.state().changed_occurrences_since(&left.state()),
            vec![occurrence]
        );
        assert_eq!(
            left.state().changed_occurrences_since(&removed.state()),
            vec![occurrence]
        );
        let mut repeated = left.clone();
        for _ in 0..1024 {
            repeated = repeated.with_inserted(occurrence, binding.clone());
        }
        assert!(std::sync::Arc::ptr_eq(&left.state(), &repeated.state()));
        assert!(
            repeated
                .state()
                .changed_occurrences_since(&left.state())
                .is_empty()
        );
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../scaling_tests/kernel/memory_history/borrow_partition_tests.rs");
    }
}

#[cfg(test)]
mod direct_unchanged_scaling_tests {
    use super::*;

    fn cell(block: &str) -> Address {
        Address::new(AddressBase::from(block), AddressOffset::constant(0))
    }

    fn value(index: usize) -> ProgramValue {
        crate::kernel::test_terms::machine_value(
            MachineIntegerType::UInt32,
            crate::kernel::test_terms::uint32_literal(index as u32),
        )
    }

    /// The memory history's liveness query walks only the steps between its
    /// two points: unrelated stores keep a block live, the block's own
    /// lifetime ending does not, and the work grows with the steps walked,
    /// never with facts or other paths.
    #[test]
    fn recorded_writes_take_a_seeded_run_as_one_range_whatever_its_length() {
        let mut samples = Vec::new();
        for size in [16u32, 256, 4096] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(98_700));
            let source = intern_memory(SymbolicMemory::new().store(base.clone(), value(1)));
            let start = ExecutionState::new()
                .with_memory(SymbolicMemory::new())
                .begin_function_entry_memory();
            let seeded = start.memory().clone().with_seeded_cells(
                base.clone(),
                4,
                ProgramType::Int32,
                0,
                size,
                source,
            );
            let state = start.clone().with_memory(seeded);
            let (writes, work) = crate::instrumentation::measure_deterministic_work(|| {
                RecordedWrites::between(start.path_link(), state.path_link())
            });
            let writes = writes.expect("the seeded state is reached from the start");
            assert!(writes.accesses.is_empty());
            assert_eq!(writes.ranges.len(), 1, "the run is one range");
            assert_eq!(writes.ranges[0].0.base(), &base);
            samples.push((size, work));
        }
        assert!(
            samples.windows(2).all(|pair| pair[0].1 == pair[1].1),
            "recording a seeded run walked its slots: {samples:?}"
        );
    }

    #[test]
    fn liveness_walks_only_the_steps_between_its_points() {
        let block: AddressBase = "local:kept".into();
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let start = ExecutionState::new()
                .with_memory(SymbolicMemory::new().with_block(block.clone(), 4))
                .begin_function_entry_memory();
            let mut state = start.clone();
            for index in 0..size {
                let memory = state
                    .memory()
                    .clone()
                    .with_block(format!("local:other{index}"), 4)
                    .store(cell(&format!("local:other{index}")), value(index));
                state = state.with_memory(memory);
            }
            let (live, work) = crate::instrumentation::measure_deterministic_work(|| {
                liveness_preserved_between_points(start.path_link(), state.path_link(), &block)
            });
            assert_eq!(live, Some(true), "unrelated stores keep the block live");
            samples.push((size, work));
            let ended = state
                .clone()
                .with_memory(state.memory().without_local_block(&block));
            assert_eq!(
                liveness_preserved_between_points(start.path_link(), ended.path_link(), &block),
                Some(false),
                "the block's lifetime ended"
            );
        }
        let per_step = |(size, work): (usize, usize)| work / size;
        assert!(
            samples
                .iter()
                .all(|sample| per_step(*sample) == per_step(samples[0])),
            "the liveness walk is not linear in the steps between its points: {samples:?}"
        );
    }

    /// The route carrying a loadable fact across recorded effects to a later
    /// state reads the loadable facts filed under the base's block, not
    /// every proposition fact. Across the gate it never proved a fact
    /// another route had not, so this pins its miss: a stated fact at a
    /// state no effect connects is the one candidate it reads.
    #[test]
    fn carried_loadability_ignores_unrelated_loadable_facts() {
        let mut samples = Vec::new();
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let loadable = |memory: &SymbolicMemory, base: Address| Proposition::MemoryLoadable {
                point: Default::default(),
                memory: memory.clone(),
                base,
                bytes: crate::kernel::StoredMachineTerm::from(4),
                wide: false,
            };
            // The queried state holds no target object, so no other
            // route carries the fact.
            let stated = SymbolicMemory::new().with_block("target", 4);
            let queried = SymbolicMemory::new();
            let facts = (0..size)
                .fold(PureFactContext::new(), |facts, index| {
                    facts.assume_proposition(loadable(&stated, cell(&format!("unrelated-{index}"))))
                })
                .assume_proposition(loadable(&stated, cell("target")));
            CARRIED_LOADABLE_VISITS.with(|visits| visits.set(0));
            let carried = facts.proves_atomic_without_search(&loadable(&queried, cell("target")));
            assert!(!carried, "no effect connects the two states");
            samples.push((size, CARRIED_LOADABLE_VISITS.with(std::cell::Cell::get)));
        }
        let (_, smallest) = samples[0];
        assert!(smallest > 0, "the carried route read no fact: {samples:?}");
        assert!(
            samples.iter().all(|(_, visits)| *visits == smallest),
            "carried loadability read unrelated loadable facts (size, facts read): {samples:?}"
        );
    }
}

// TODO(M5-delete): the expected equation is the written comparison of the
// canonical written read and the written stored word at each width; convert
// when `canonical_form_of_load` and `wrap_exact_machine_value` take roots.
#[test]
fn certified_scalar_store_equations_name_the_read_at_its_actual_width() {
    use crate::kernel::{ExecutionFacts, ExecutionPureFact};
    let _session = crate::kernel::VerificationSession::enter();
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let address = Address::symbolic(Variable(989_777));
        let before = SymbolicMemory::new();
        let one = crate::kernel::machine_integer::range::constant_word(format, &1.into()).unwrap();
        let term = OldMachineTerm::logical_machine_binary(
            format,
            crate::kernel::MachineBinaryOp::Add,
            OldMachineTerm::var(Variable(989_778)),
            one,
        );
        let value = match format {
            MachineIntegerType::Int32 => crate::kernel::int32(term.clone()),
            MachineIntegerType::UInt32 => ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_written_word(term.clone()),
            ),
            MachineIntegerType::Int64 => {
                ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_word(term.clone()))
            }
            MachineIntegerType::UInt64 => wrap_exact_machine_value(format, term.clone()).unwrap(),
            _ => unreachable!(),
        };
        let after = before.clone().store(address.clone(), value.clone());
        let named = crate::kernel::canonical_form_of_load(
            crate::kernel::intern_memory_ref(&after),
            address.clone(),
            LoadKind::of_value(&value).unwrap(),
        );
        let facts: ExecutionFacts = vec![ExecutionPureFact::certified_store(
            before,
            ProgramPoint::of_memory(&after),
            address,
            value,
            None,
        )]
        .into();
        let equations = certified_store_equations(&facts);
        assert_eq!(
            equations,
            vec![Proposition::condition_is(
                crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                    if format == MachineIntegerType::UInt64 {
                        MachineIntegerType::Int64
                    } else {
                        format
                    },
                    CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Old(&named),
                        crate::kernel::MachineOperandView::Old(&term)
                    ]
                ),
                true
            )]
        );
        let Proposition::ConditionIs(condition, _) = &equations[0] else {
            unreachable!()
        };
        assert!(crate::kernel::condition_variable_widths(condition).is_ok());
    }
}

/// A store equation admitted before any typed read of its cell still joins
/// the equality graph as a word read. Its read was named under the unrecorded
/// fallback width, which the graph does not register as a four-byte read, and
/// a later typed read of the same cell does not revisit a context that already
/// holds the equation. A read at an index equal to the stored one then missed
/// in that context, but not in one rebuilt from the same facts, so expanding
/// `arena_write` replayed `close()` against a context that knew less.
#[test]
fn a_store_equation_admitted_before_a_typed_read_joins_reads_at_equal_indexes() {
    use crate::kernel::test_terms::{int32_value, int32_var, root_condition, scale_int32_root};
    use crate::kernel::{ExecutionFacts, ExecutionPureFact, PureFactContext};
    let _session = crate::kernel::VerificationSession::enter();
    let variable = |id| int32_var(Variable(id));
    let cell = |index| Address::new("array".into(), scale_int32_root(variable(index), 4));
    let (stored, read, value) = (989_790, 989_791, 989_792);
    let before = SymbolicMemory::new().with_block("array", 4096);
    let after = before
        .clone()
        .store(cell(stored), int32_value(variable(value)));
    let facts: ExecutionFacts = vec![ExecutionPureFact::certified_store(
        before,
        ProgramPoint::of_memory(&after),
        cell(stored),
        int32_value(variable(value)),
        None,
    )]
    .into();
    let equations = certified_store_equations(&facts);
    // The incremental order: the step admits the store equation, the index
    // equality follows, and only then does a typed C read of the stored cell
    // record its width.
    let context = equations
        .into_iter()
        .fold(PureFactContext::new(), PureFactContext::assume_proposition)
        .assume_condition_field(
            root_condition::int32_equal(variable(stored), variable(read)),
            true,
        );
    let after = crate::kernel::intern_memory(after);
    let goal = Proposition::condition_is(
        root_condition::int32_equal(
            KernelTerm::from_owned_machine_read(
                MachineIntegerType::Int32,
                crate::kernel::canonical_read_at(
                    &ProgramPoint::at(&after),
                    &cell(read),
                    LoadKind::Int32,
                ),
            ),
            variable(value),
        ),
        true,
    );
    assert!(context.contains_known(&goal));
}

#[cfg(test)]
mod store_equation_width_tests {
    use super::*;
    include!("../scaling_tests/kernel/memory_history/store_equation_width_tests.rs");
}

#[cfg(test)]
mod range_scan_accounting_tests {
    use super::*;
    include!("../scaling_tests/kernel/memory_history/range_scan_accounting_tests.rs");
}

#[cfg(test)]
mod retained_offset_evidence_tests {
    use super::*;
    use crate::kernel::test_terms::{folded_add, int32_literal, int32_var, read_word};
    use crate::kernel::{
        KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView,
        VerificationSession,
    };

    fn offset(root: &KernelTerm, width: i64) -> AddressOffset {
        AddressOffset::int32_scaled(
            MachineOperandView::Shared(root).retain(MachineIntegerType::Int32),
            width,
        )
    }

    #[test]
    fn retained_offset_matching_keeps_native_value_rules() {
        let _session = VerificationSession::enter();
        let x = int32_var(Variable(1018801));
        let y = int32_var(Variable(1018802));
        let pairs = [
            (x.clone(), y.clone()),
            (
                folded_add(x.clone(), x.clone()),
                folded_add(y.clone(), y.clone()),
            ),
            (
                folded_add(x.clone(), int32_literal(1)),
                folded_add(y.clone(), int32_literal(1)),
            ),
            (int32_literal(1), int32_literal(2)),
        ];
        let contexts = [
            PureFactContext::new(),
            PureFactContext::new().assume_condition_field(
                crate::kernel::test_terms::root_condition::int32_equal(x, y),
                true,
            ),
        ];
        for context in contexts {
            let _scope = context.enter_id_scope();
            for (left, right) in &pairs {
                let expected = int32_values_proven_equal_for_memory_resolution(
                    left.into(),
                    right.into(),
                    &context,
                ) || explicit_atomic_equality_from_memory_derivations_views(
                    MachineOperandView::Shared(left),
                    MachineOperandView::Shared(right),
                    &context,
                );
                let (a, b) = (offset(left, 4), offset(right, 4));
                let exports = KernelTermExport::machine_export_count();
                assert_eq!(
                    pointer_offsets_match_from_memory_derivations(&a, &b, &context),
                    expected
                );
                assert!(!pointer_offsets_match_from_memory_derivations(
                    &a,
                    &offset(right, 8),
                    &context
                ));
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn checked_atomic_comparison_keeps_selected_read_leaves_cold() {
        let _session = VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point().for_exact_read();
        let other = point.clone().for_indexed_cell_read();
        let cell = Address::symbolic(Variable(1_018_816));
        let make_read = |point| {
            crate::kernel::KernelMemoryRead::at(point, &cell)
                .scalar_operand(MachineIntegerType::Int32, LoadKind::Int32)
        };
        let left = make_read(point);
        let right = make_read(other);
        assert!(!left.has_cached_machine_leaf());
        assert!(!right.has_cached_machine_leaf());
        assert!(explicit_atomic_equality_from_memory_derivations_views(
            MachineOperandView::Shared(&left),
            MachineOperandView::Shared(&right),
            &PureFactContext::new(),
        ));
        assert!(!left.has_cached_machine_leaf());
        assert!(!right.has_cached_machine_leaf());
    }

    #[test]
    fn retained_offset_read_evidence_keeps_exact_states_and_widths() {
        let _session = VerificationSession::enter();
        let read = Address::new("retained-offset-source".into(), AddressOffset::constant(0));
        let base = SymbolicMemory::new().with_block("retained-offset-source", 16);
        let facts = PureFactContext::new();
        let havoc = |id| {
            base.clone().with_call_memory_havoc(
                Variable(id),
                &[MemoryRange::new(
                    read.offset_by_bytes(8),
                    crate::kernel::MachineOperandView::Old(&0u32.into()),
                    crate::kernel::MachineOperandView::Old(&8u32.into()),
                )],
                &facts,
                None,
            )
        };
        let left = havoc(1018811);
        let right = havoc(1018812);
        let load = |memory: &SymbolicMemory| {
            read_word(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                read.clone(),
                LoadKind::Int32,
            )
        };
        let a = offset(&load(&left), 4);
        let exports = KernelTermExport::machine_export_count();
        assert!(
            with_extended_dag_bridging(|| address_offset_equality_evidence(
                &a,
                &offset(&load(&right), 8),
            ))
            .is_none()
        );
        let changed = right.store(
            read.clone(),
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_written_word(7u32.into())),
        );
        let changed = offset(&load(&changed), 4);
        assert!(
            with_extended_dag_bridging(|| address_offset_equality_evidence(&a, &changed)).is_none()
        );
        let arithmetic = offset(
            &folded_add(int32_var(Variable(1018813)), int32_literal(1)),
            4,
        );
        assert!(address_offset_equality_evidence(&a, &arithmetic).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    mod scaling_tests {
        use super::*;
        include!("../scaling_tests/kernel/memory_history/retained_offset_evidence_tests.rs");
    }
}

#[cfg(test)]
mod retained_boolean_dependency_tests {
    use super::*;

    #[test]
    fn common_boolean_memories_keep_state_order_and_call_opacity() {
        use crate::kernel::{BooleanOperandView, KernelTermImport};
        let first = crate::kernel::intern_memory(SymbolicMemory::new());
        let second = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block(AddressBase::Concrete("boolean_memory".into()), 8),
        );
        let hidden = crate::kernel::intern_memory(
            SymbolicMemory::new().with_block(AddressBase::Concrete("hidden_memory".into()), 8),
        );
        use crate::kernel::test_terms::{read_word, root_condition};
        let read = |memory| {
            read_word(
                memory,
                Address::symbolic(Variable(970_010)),
                LoadKind::Int32,
            )
        };
        let source = root_condition::written_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                &read(ProgramPoint::at(&first)),
                &read(ProgramPoint::at(&second)),
            ],
        );
        let call = crate::kernel::SharedPureApplication::intern(
            "opaque_memory_dependency".into(),
            vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_read_value(
                    ProgramPoint::at(&hidden),
                    Address::symbolic(Variable(970_010)),
                ),
            )],
        );
        let root = crate::kernel::KernelTerm::boolean_equal_raw([
            KernelTermImport::default().stored_condition(&source),
            StoredConditionTerm::from_written_call(&call).kernel_operand(),
        ]);
        let mut native = Vec::new();
        let mut common = Vec::new();
        collect_condition_operand_read_points(source.producer_view(), &mut native);
        collect_condition_operand_read_points(BooleanOperandView::Shared(&root), &mut common);
        // TODO(M5-delete): `collect_bitvector_read_points` walks a written
        // word; this cast checks it against the root walk until it is deleted.
        let cast = OldMachineTerm::BoolCast {
            to: MachineIntegerType::UInt8,
            value: StoredConditionTerm::from_root(root.clone()).unwrap(),
        };
        let mut cast_memories = Vec::new();
        collect_bitvector_read_points(&cast, &mut cast_memories);
        assert_eq!(cast_memories, common);

        let memories = |points: &[ProgramPoint]| {
            points
                .iter()
                .map(|point| point.seen_memory())
                .collect::<Vec<_>>()
        };
        assert_eq!(memories(&native), vec![first, second]);
        assert_eq!(common, native);
    }
}

#[cfg(test)]
mod common_boolean_transport_tests {
    use super::*;
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType};

    #[test]
    fn comparison_frame_transports_the_selected_typed_pure_call_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = SymbolicMemory::new()
            .with_block("typed-call-frame", 8)
            .with_block("other-call-frame", 4);
        let entry = ProgramPoint::of_memory(&before);
        let cell = SymbolicMemory::global_pointer("typed-call-frame");
        let after = ProgramPoint::of_memory(&before.store(
            SymbolicMemory::global_pointer("other-call-frame"),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let kind = LoadKind::UInt16;
        let read = crate::kernel::test_terms::read_root(
            MachineIntegerType::UInt16,
            entry.clone(),
            cell.clone(),
            kind,
        );
        let sibling =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(972_031));
        let format = MachineIntegerType::Int32;
        let call = KernelTerm::machine_word_call(
            format,
            "transported_call".into(),
            vec![read, sibling.clone()],
        );
        let constant = crate::kernel::test_terms::int32_literal(9);
        let source = StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&call),
                MachineOperandView::Shared(&constant),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let result = transport_framed_atomic_condition(&source, &after, None).unwrap();
        let (found_format, relation, operands) = result.producer_view().comparison().unwrap();
        assert_eq!((found_format, relation), (format, CompareRelation::Equal));
        let (name, slots) = operands
            .into_iter()
            .find_map(|operand| operand.word_call())
            .unwrap();
        assert_eq!(name, "transported_call");
        assert_eq!(slots.len(), 2);
        let (read_format, read) = slots.argument(0).unwrap();
        assert_eq!(read_format, Some(MachineIntegerType::UInt16));
        let (point, address, read_kind) = read.written_read_point().unwrap();
        let expected_point = after
            .point_for_read(&cell, kind)
            .unwrap_or_else(|| after.clone().for_exact_read());
        assert!(point.written_read_key() == expected_point.written_read_key());
        assert_eq!((address, read_kind), (cell, kind));
        let (sibling_format, retained) = slots.argument(1).unwrap();
        assert_eq!(sibling_format, Some(MachineIntegerType::UInt64));
        assert!(matches!(retained, MachineOperandView::Shared(term) if term == &sibling));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!call.has_cached_native_argument());
    }

    #[test]
    fn common_boolean_transport_matches_native_states_and_constructors() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = SymbolicMemory::new()
            .with_block("bool-transport", 8)
            .with_block("other-transport", 4);
        let memory = crate::kernel::intern_memory(before.clone());
        let address = SymbolicMemory::global_pointer("bool-transport");
        let after = before.store(
            SymbolicMemory::global_pointer("other-transport"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let point = ProgramPoint::of_memory(&after);
        use crate::kernel::test_terms::{
            int32_literal, int32_var, old_word, read_word, root_condition, scaled_int32_root,
            scaled_int64_root,
        };
        let read = read_word(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32);
        let one = int32_literal(1);
        let format = MachineIntegerType::Int32;
        let operation = crate::kernel::OverflowOperation::Add;
        let overflow =
            crate::kernel::KernelTerm::boolean_overflow_raw(format, operation, [read, one.clone()]);
        let transported = transport_framed_common_condition(&overflow, &point, None).unwrap();
        let (written_format, written_operation, operands) =
            BooleanOperandView::Shared(&transported).overflow().unwrap();
        assert_eq!((written_format, written_operation), (format, operation));
        let [left, right] = operands.map(|operand| operand.written_predicate_operand());
        // The transported operands are compared as the written words the
        // predicate exposes.
        let expected_read = read_word(point.clone(), address.clone(), LoadKind::Int32);
        assert_eq!(left.as_ref(), &old_word(&expected_read));
        assert_eq!(right.as_ref(), &old_word(&one));

        for source in [
            StoredConditionTerm::written_pointer_equal(
                &Pointer::new(
                    Address::new(
                        AddressBase::Symbolic(Variable(972_003)),
                        scaled_int32_root(
                            read_word(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32),
                            4,
                        ),
                    ),
                    ProgramType::Int32Pointer,
                ),
                &Pointer::new(Address::null(), ProgramType::Int32Pointer),
            ),
            StoredConditionTerm::written_address_equal(
                &Address::new(
                    AddressBase::Symbolic(Variable(972_003)),
                    scaled_int32_root(
                        read_word(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32),
                        4,
                    ),
                ),
                &Address::null(),
            ),
            StoredConditionTerm::written_offset_equal(
                &AddressOffset::raw_add(
                    AddressOffset::constant(0),
                    scaled_int32_root(
                        read_word(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32),
                        4,
                    ),
                ),
                &scaled_int64_root(int32_var(Variable(972_002)), 8, true),
            ),
            root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    &read_word(ProgramPoint::at(&memory), address, LoadKind::Int32),
                    &int32_literal(0),
                ],
            ),
            root_condition::written_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::Equal,
                [&int32_var(Variable(972_001)), &int32_var(Variable(972_001))],
            ),
        ] {
            let root = source.kernel_operand();
            let expected = transport_framed_atomic_condition(
                &source,
                &crate::kernel::ProgramPoint::of_memory(&after),
                None,
            )
            .unwrap();
            let actual = transport_framed_common_condition(
                &root,
                &crate::kernel::ProgramPoint::of_memory(&after),
                None,
            )
            .unwrap();
            assert_eq!(
                KernelTermExport::stored_condition(&actual).unwrap(),
                expected
            );
        }
    }

    /// A wide pointer's count transports as a numeric child: an equality of
    /// two slices crosses a frame that leaves their counts unchanged, where
    /// it was refused before (`design/rust-slice-values.md`, step 2b-ii-b).
    #[test]
    fn framed_transport_carries_a_slice_count() {
        let _session = crate::kernel::VerificationSession::enter();
        let wide = |pointer, count| {
            Pointer::new(
                Address::symbolic(Variable(pointer)),
                ProgramType::UInt8Pointer,
            )
            .with_element_count_variable(Variable(count))
        };
        let source = StoredConditionTerm::written_pointer_equal(
            &wide(972_010, 972_011),
            &wide(972_012, 972_013),
        );
        assert_eq!(
            transport_framed_atomic_condition(
                &source.clone(),
                &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                None
            ),
            Some(source)
        );
    }

    /// A slice-valued pure application's count transports as its thin
    /// part's application block does: unchanged, as a numeric child of the
    /// slice (`design/rust-slice-values.md`, step 2b-iii-b-ii).
    #[test]
    fn framed_transport_carries_a_slice_application_count() {
        let _session = crate::kernel::VerificationSession::enter();
        let application = crate::kernel::SharedPureApplication::intern(
            "slice_of".into(),
            vec![crate::kernel::PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_variable_value(972_020),
            )],
        );
        let slice = crate::kernel::spec::pure_slice_application_value(
            &application,
            crate::kernel::SliceElement::UInt8,
            ProgramType::SlicePointer(crate::kernel::SliceElement::UInt8),
        );
        let other = Pointer::new(
            Address::symbolic(Variable(972_021)),
            ProgramType::UInt8Pointer,
        )
        .with_element_count_variable(Variable(972_022));
        let after = crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new());
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let framed = transport_framed_atomic_pointer_value(&slice, &after, None).unwrap();
        assert_eq!(framed.len(), slice.len());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        let source = StoredConditionTerm::written_pointer_equal(&slice.clone(), &other);
        assert_eq!(
            transport_framed_atomic_condition(&source.clone(), &after, None),
            Some(source)
        );
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        // The count may also be a child of arithmetic on a different
        // slice, where the complete application shortcut cannot apply.
        let count = slice.element_count().unwrap();
        let combined = crate::kernel::KernelTerm::machine_binary_shared(
            crate::kernel::MachineIntegerType::UInt64,
            crate::kernel::MachineBinaryOp::Add,
            [count.clone(), other.element_count().unwrap().clone()],
        );
        let measured = other.with_replaced_element_count(combined.clone());
        let framed = transport_framed_atomic_pointer_value(&measured, &after, None).unwrap();
        assert_eq!(framed.element_count(), Some(&combined));
        assert!(!count.has_cached_machine_leaf());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        // The native-word transport entry point accepts an explicitly written count.
        let count = OldMachineTerm::PureApplicationCount(application);
        assert_eq!(
            transport_framed_atomic_bitvector(&count, &after, None).as_ref(),
            Some(&count)
        );
    }

    #[test]
    fn common_boolean_transport_keeps_composite_and_load_refusals() {
        let memory = crate::kernel::intern_memory(SymbolicMemory::new());
        for source in [
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::variable(Variable(972_002)),
        ] {
            assert!(
                transport_framed_atomic_condition(
                    &source,
                    &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                    None
                )
                .is_none()
            );
            let root = source.kernel_operand();
            assert!(
                transport_framed_common_condition(
                    &root,
                    &crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new()),
                    None
                )
                .is_none()
            );
        }
        let equality = crate::kernel::StoredConditionTerm::boolean_equal_raw(
            crate::kernel::StoredConditionTerm::constant(true),
            crate::kernel::StoredConditionTerm::constant(false),
        );
        let read = crate::kernel::StoredConditionTerm::boolean_cell_read(
            crate::kernel::ProgramPoint::at(&memory),
            Address::symbolic(Variable(972_003)),
        );
        for condition in [read, equality] {
            let after = ProgramPoint::of_memory(&SymbolicMemory::new());
            let fact = Proposition::condition_is(condition.clone(), true);
            assert!(
                prove_program_condition_fact_transport(&fact, &after, &PureFactContext::new())
                    .is_none()
            );
            assert!(
                transport_framed_common_condition(&condition.kernel_operand(), &after, None)
                    .is_none()
            );
        }
    }
}

#[cfg(test)]
mod common_boolean_read_tests {
    use super::*;
    #[test]
    fn boolean_reads_use_the_same_state_candidates_as_byte_reads() {
        let _session = crate::kernel::VerificationSession::enter();
        let before = SymbolicMemory::new()
            .with_block("bool-memory-index", 4)
            .with_block("bool-memory-other", 4);
        let after = before.clone().store(
            SymbolicMemory::global_pointer("bool-memory-other"),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let old = crate::kernel::intern_memory(before);
        let new = crate::kernel::intern_memory(after);
        let source = crate::kernel::StoredConditionTerm::boolean_cell_read(
            crate::kernel::ProgramPoint::at(&new.clone()),
            Address::new(
                AddressBase::Symbolic(Variable(999370)),
                crate::kernel::test_terms::scaled_int32_root(
                    crate::kernel::test_terms::read_word(
                        ProgramPoint::at(&old),
                        SymbolicMemory::global_pointer("bool-memory-index"),
                        LoadKind::Int32,
                    ),
                    4,
                ),
            ),
        );
        let mut actual = Vec::new();
        collect_condition_operand_read_points(source.operand_view(), &mut actual);
        // The machine-read candidate contributes its own state. Its address
        // is checked separately by the load transport rule.
        assert_eq!(
            actual
                .iter()
                .map(|point| point.seen_memory())
                .collect::<Vec<_>>(),
            vec![new]
        );
    }
}

// TODO(M5-delete): the expected read points come from
// `collect_bitvector_read_points` over the written word, the oracle this test
// checks the root walk against; delete with that walk.
#[test]
fn reconstructed_pointer_dependencies_keep_selected_reads_cold_and_ordered() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let first = ProgramPoint::starting_at(&memory).for_exact_read();
    let second = ProgramPoint::starting_at(&memory).for_indexed_cell_read();
    let cell = Address::symbolic(Variable(989_797));
    let word = OldMachineTerm::uint64_add(
        OldMachineTerm::read_named(first.clone(), cell.clone(), LoadKind::Bits64),
        OldMachineTerm::read_named(second.clone(), cell, LoadKind::Bits64),
    );
    let address = Address::from_integer_address(crate::kernel::MachineOperandView::Old(&word))
        .expect("written address");
    let AddressBase::PureFunctionApplication(application) = &address.base else {
        panic!("expected reconstructed address");
    };
    let operand = application
        .integer_address_operand()
        .expect("written address word");
    let null = Address::null();
    let conditions = [
        StoredConditionTerm::written_address_equal(&address, &null),
        StoredConditionTerm::written_pointer_equal(
            &Pointer::new(address.clone(), ProgramType::Int32Pointer),
            &Pointer::new(null, ProgramType::Int32Pointer),
        ),
    ];
    assert!(!operand.has_written_machine_output());
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut expected = Vec::new();
    collect_bitvector_read_points(&word, &mut expected);
    assert_eq!(expected, [first, second]);
    for condition in conditions {
        let mut actual = Vec::new();
        collect_condition_operand_read_points(condition.producer_view(), &mut actual);
        assert_eq!(actual, expected);
    }
    assert!(!operand.has_written_machine_output());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
}

// TODO(M5-delete): the expected order comes from
// `collect_bitvector_read_points` over the written call, the oracle this test
// checks the root walk against; delete with that walk.
#[test]
fn retained_pure_call_read_candidates_keep_the_written_order() {
    use crate::kernel::{
        KernelMatch, KernelTerm, KernelTermExport, MachineOperandView, SharedMachineIntegerTerm,
    };

    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let first = ProgramPoint::starting_at(&memory).for_exact_read();
    let second = ProgramPoint::starting_at(&memory).for_indexed_cell_read();
    let cell = Address::symbolic(Variable(989_795));
    let read = |point| OldMachineTerm::read_named(point, cell.clone(), LoadKind::Int32);
    let written = OldMachineTerm::PureFunctionApplication {
        name: "outer".into(),
        arguments: vec![OldMachineTerm::PureFunctionApplication {
            name: "inner".into(),
            arguments: vec![
                read(first.clone()),
                OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(KernelMatch::test_scrutinee(vec![])),
                    arms: vec![crate::kernel::AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![],
                        binding_names: Default::default(),
                        body: read(second.clone()),
                    }],
                },
            ],
        }],
    };
    let mut expected = Vec::new();
    collect_bitvector_read_points(&written, &mut expected);
    assert_eq!(expected, [first, second]);
    let format = MachineIntegerType::Int32;
    let observation = SharedMachineIntegerTerm::intern(format, written);
    let root = KernelTerm::machine_observation_leaf(format, observation);
    let before = KernelTermExport::machine_export_count();
    let outputs = KernelMatch::scalar_output_count();
    let mut actual = Vec::new();
    collect_operand_read_points(
        MachineOperandView::Shared(&root),
        &mut actual,
        &mut BTreeSet::new(),
    );
    assert_eq!(actual, expected);
    assert!(actual[0].is_exact_read());
    assert!(!actual[1].is_exact_read());
    assert!(!root.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), before);
    assert_eq!(KernelMatch::scalar_output_count(), outputs);
}

#[test]
fn retained_float_match_and_conversion_keep_the_written_read_points() {
    use crate::kernel::{KernelFloatType, KernelMatch, KernelMatchArm, KernelType};

    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let first = ProgramPoint::starting_at(&memory).for_exact_read();
    let second = ProgramPoint::starting_at(&memory).for_indexed_cell_read();
    let third = ProgramPoint::starting_at(&memory).for_exact_read();
    let cell = Address::symbolic(Variable(989_796));
    let mut import = KernelTermImport::default();
    // TODO(M5-delete): the float reads are imported from written words until
    // a float read root builder exists in `test_terms`.
    let first_read = OldMachineTerm::read_named(first.clone(), cell.clone(), LoadKind::Float32);
    let second_read =
        crate::kernel::test_terms::read_word(second.clone(), cell.clone(), LoadKind::Int32);
    let third_read = OldMachineTerm::read_named(third.clone(), cell, LoadKind::Float32);
    let first_body = import.float(KernelFloatType::Float32, &first_read);
    let from_float = KernelTerm::numeric_float_convert(
        ProgramType::Int32,
        ProgramType::Float32,
        import.float(KernelFloatType::Float32, &third_read),
    )
    .unwrap();
    let second_body = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int32,
        crate::kernel::MachineBinaryOp::Add,
        [second_read, from_float],
    );
    let scrutinee = import.algebraic(&KernelMatch::test_scrutinee(vec![]));
    let matched = |body: KernelTerm| {
        KernelMatch::new(
            body.ty().clone(),
            scrutinee.clone(),
            vec![(
                KernelMatchArm {
                    variant: "Arm".into(),
                    bindings: vec![],
                    binding_names: Default::default(),
                },
                body,
            )],
        )
        .unwrap()
        .into_term()
    };
    let left = matched(first_body);
    let machine = matched(second_body);
    assert_eq!(machine.ty(), &KernelType::Program(ProgramType::Int32));
    let right = KernelTerm::numeric_float_convert(
        ProgramType::Float32,
        ProgramType::Int32,
        machine.clone(),
    )
    .unwrap();
    let predicate = FloatCondition::Comparison {
        operator: ComparisonOperator::LessThan,
        left: FloatOperandView::Shared(&left),
        right: FloatOperandView::Shared(&right),
    };
    let before = KernelTermExport::machine_export_count();
    let arm_outputs = KernelMatch::scalar_output_count();
    let mut actual = Vec::new();
    collect_float_read_points(predicate, &mut actual);
    assert_eq!(actual, [first, second, third]);
    assert!(actual[0].is_exact_read());
    assert!(!actual[1].is_exact_read());
    assert!(!left.has_cached_native_argument());
    assert!(!machine.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), before);
    assert_eq!(KernelMatch::scalar_output_count(), arm_outputs);
}

// TODO(M5-delete): pins `term_is_shallow_structural_cache_key`,
// `canonicalize_atomic_loads` and `canonical_term`, which take written words.
#[test]
fn atomic_canonicalization_skips_the_recursive_key_for_a_stored_integer_guard() {
    use crate::kernel::{IntegerComparisonOperator, IntegerTerm};

    let _session = crate::kernel::VerificationSession::enter();
    let condition = IntegerComparisonOperator::LessThan.written(
        IntegerTerm::var(Variable(989_794)).into(),
        IntegerTerm::constant_i64(0).into(),
    );
    let term = OldMachineTerm::If {
        condition,
        then_term: Box::new(OldMachineTerm::constant(1)),
        else_term: Box::new(OldMachineTerm::constant(0)),
    };
    assert!(!term_is_shallow_structural_cache_key(&term));
    assert_eq!(canonicalize_atomic_loads(&term), term);
    assert_eq!(crate::kernel::canonical_term(&term), term);
}

// TODO(M5-delete): pins `canonicalize_atomic_loads` and `canonical_term`,
// which take written words.
#[test]
fn atomic_canonicalization_keeps_two_written_read_points() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let pointer = Address::symbolic(Variable(989_790));
    let first = ProgramPoint::starting_at(&memory).for_exact_read();
    let second = ProgramPoint::starting_at(&memory).for_exact_read();
    let kind = LoadKind::Bits64;
    let first = crate::kernel::OldMachineTerm::read_named(first, pointer.clone(), kind);
    let second = crate::kernel::OldMachineTerm::read_named(second, pointer, kind);
    assert_ne!(first, second);
    assert_eq!(canonicalize_atomic_loads(&first), first);
    assert_eq!(canonicalize_atomic_loads(&second), second);
    assert_eq!(crate::kernel::canonical_term(&first), first);
    assert_eq!(crate::kernel::canonical_term(&second), second);
}

#[test]
fn the_equation_for_an_indexed_store_names_its_written_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let slot = SymbolicMemory::local_pointer("stored_equation_word");
    let before = ExecutionState::new().with_memory(
        SymbolicMemory::new().with_declared_scalar_block(slot.base.clone(), 8, ProgramType::UInt64),
    );
    let value = crate::kernel::test_terms::uint64_variable_value(989_793);
    let after = before
        .clone()
        .with_memory(before.memory().clone().store(slot.clone(), value.clone()));
    let point = after.program_point();
    let fact = ExecutionPureFact::certified_store(
        before.memory().clone(),
        point.clone(),
        slot.clone(),
        value,
        None,
    );
    let equation = fact
        .certified_store_equation()
        .expect("certified store equality");
    let Proposition::ConditionIs(condition, true) = equation.as_ref() else {
        panic!("certified store equality");
    };
    let Some((_, CompareRelation::Equal, [left, _])) = condition.producer_view().comparison()
    else {
        panic!("certified store equality");
    };
    let Some((read, address, LoadKind::Bits64)) = left.written_read_parts() else {
        panic!("store equation's typed read");
    };
    assert_eq!(address, &slot);
    assert_eq!(read.read_version_id(), point.id());
}

#[cfg(test)]
mod resource_field_root_matching_tests {
    use super::*;

    include!("../scaling_tests/kernel/memory_history/resource_field_root_matching_tests.rs");
}
