//! Preserve one selected observation across an explicitly separated footprint.
//! No history, read reconstruction, or premise discovery belongs here.
use super::fact_reasoning::mirrored_equality_leaf;
use crate::kernel::eval::typed_reads::{self, ReadType};
use crate::kernel::prelude::*;
use crate::kernel::{AccessExtent, IntegerComparisonOperator, KernelTerm, StoredConditionTerm};

pub fn observation_resource(
    fp: &Resource,
    result: &Proposition,
    field: Option<typed_reads::FieldSelection>,
) -> Option<Resource> {
    let Resource::Footprint(fp) = fp else {
        return None;
    };
    if let Some(f) = field {
        return Some(Resource::Instance(
            fp.before_resources.owned_instance(f.identity)?.clone(),
        ));
    }
    if let Some(range) = snapshot_observation(fp, result) {
        return Some(Resource::Memory(range));
    }
    let (address, extent) = if let Proposition::MemoryReadDefined {
        pointer,
        value_type,
        ..
    } = result
    {
        (pointer.clone(), AccessExtent::of_type(*value_type))
    } else {
        let comparison = read_type(result)?;
        let kind = observation_type(comparison, u32::MAX, result)?;
        let address = goal_cell(result, kind)?;
        (address, observation_extent(kind, result)?)
    };
    Some(Resource::Memory(MemoryRange::of_access(&address, extent)))
}

/// A rigid T is a whole object, including when its layout is unknown.
/// The address comes from the read, and its type fixes the required extent.
fn observation_extent(kind: ReadType, result: &Proposition) -> Option<AccessExtent> {
    if matches!(kind, ReadType::Abstract(_)) {
        let [left, _] = goal_reads(result, kind)?;
        return Some(AccessExtent::of_algebraic(&left.algebraic?.algebraic_type));
    }
    Some(AccessExtent::Bytes(kind.bytes()))
}

/// Index the actual access and the pointer recovered from its defining
/// store. A wider contiguous span at the same start covers every narrower
/// typed access. The proof rule still checks the original separation.
pub(in crate::kernel) fn access_span(range: &MemoryRange) -> Option<(Address, Address, u32)> {
    if range.has_holes() {
        return None;
    }
    let (address, bytes) = observation_footprint(range)?;
    Some((address.clone(), stored_address(address), bytes))
}

pub fn apply(
    separation: &Proposition,
    field: Option<typed_reads::FieldSelection>,
    result: &Proposition,
    return_state: Option<&ExecutionState>,
    available: impl Fn(&Proposition) -> bool,
) -> Result<(), String> {
    crate::instrumentation::record_deterministic_work(1);
    // Check either orientation of the selected separation.
    let separation_available = available(separation)
        || if let Proposition::ResourceSeparate { left, right } = separation {
            crate::instrumentation::record_deterministic_work(1);
            available(&Proposition::ResourceSeparate {
                left: right.clone(),
                right: left.clone(),
            })
        } else {
            false
        };
    if !separation_available {
        return Err("preserve separation is not exactly available".into());
    }
    let derived = if let Proposition::MemoryLoadable { memory, point, .. } = result {
        let (before, after) = preserve_viewability(separation, memory, point)?;
        if !available(&before) {
            return Err("preserve requires viewability at the footprint entry".into());
        }
        after
    } else if matches!(result, Proposition::MemoryReadDefined { .. }) {
        let (before, after) = preserve_definedness(separation, result, return_state, &available)
            .ok_or(
                "preserve definedness requires a footprint separated from a complete typed cell",
            )?;
        if !available(&before) {
            return Err("preserve requires definedness at the footprint entry".into());
        }
        after
    } else if let Some(field) = field {
        field_equality(separation, field).ok_or(
            "preserve requires the selected field of a resource separated from the footprint",
        )?
    } else if result.literal_condition() == Some((true, true)) {
        result.clone()
    } else {
        preserve_footprint(
            separation,
            read_type(result).ok_or("unsupported footprint observation")?,
            result,
            &available,
        )?
    };
    if &derived != result && mirrored_equality_leaf(&derived).as_ref() != Some(result) {
        return Err("preserve's constructed result does not match the goal".into());
    }
    Ok(())
}

fn preserve_viewability(
    separation: &Proposition,
    goal_memory: &SymbolicMemory,
    goal_point: &crate::kernel::program_point::PathLink,
) -> Result<(Proposition, Proposition), String> {
    let Proposition::ResourceSeparate { left, right } = separation else {
        return Err("preserve viewability requires footprint separation".into());
    };
    let (footprint, range) = match (left.as_ref(), right.as_ref()) {
        (Resource::Footprint(fp), Resource::Memory(range))
        | (Resource::Memory(range), Resource::Footprint(fp)) => (fp, range),
        _ => return Err("preserve viewability requires a separated memory range".into()),
    };
    if !footprint.preserves_separate_viewability {
        return Err(
            "preserve viewability requires a complete automatic-storage-only footprint".into(),
        );
    }
    let (after, after_point) =
        if footprint.viewability_survives_return_cleanup(goal_memory, range.base()) {
            (goal_memory, goal_point.clone())
        } else {
            (&footprint.after, footprint.after_point.path_link().clone())
        };
    Ok((
        range.loadable_fact(
            &footprint.before,
            footprint.before_point.path_link().clone(),
        ),
        range.loadable_fact(after, after_point),
    ))
}

/// Whether the goal is an equality whose kind preservation compares: two
/// integer, pointer, address, abstract or Boolean values. A term query; the
/// goal's sides are not inspected further.
pub fn compares_observations(result: &Proposition) -> bool {
    read_type(result).is_some()
}

/// Compare the same whole cell across one separate transition of a call.
/// A call can also return a resource named by an algebraic read at its
/// effect and release storage before the caller reads it at exit.
pub(super) fn separate_call_read(goal: &Proposition, facts: &PureFactContext) -> bool {
    if let Proposition::ConditionIs(condition, true) = goal {
        // A field access can be narrower than its owner. Use only the
        // actual load on each side, with its full width and signedness.
        let Some((format, CompareRelation::Equal, [left, right])) =
            condition.operand_view().comparison()
        else {
            return false;
        };
        let (Some((a, cell, kind)), Some((b, other, other_kind))) =
            (left.written_read_parts(), right.written_read_parts())
        else {
            return false;
        };
        if cell != other
            || kind != other_kind
            || Some(kind) != LoadKind::of_type(format.program_type())
        {
            return false;
        }
        let object = MemoryRange::access(cell.clone(), format.program_type());
        let preserved = |after: &ProgramPoint, before: &ProgramPoint| {
            after
                .before_separate_call_transition(&object, facts)
                .is_some_and(|input| {
                    names_value_at(before, cell, ReadType::Integer(format), None, &input)
                })
        };
        return preserved(a, b) || preserved(b, a);
    }
    let Proposition::Equal(Term::Algebraic(a), Term::Algebraic(b)) = goal else {
        return false;
    };
    if a.algebraic_type() != b.algebraic_type() {
        return false;
    }
    let preserved = |after: &crate::kernel::StoredAlgebraicTerm,
                     before: &crate::kernel::StoredAlgebraicTerm| {
        if !after.is_memory_read() {
            return false;
        }
        let term = after.old_form();
        let AlgebraicTermNode::MemoryLoad { point, pointer } = &term.node else {
            return false;
        };
        let cell = pointer.as_ref();
        let anchor = if before.is_memory_read()
            && let AlgebraicTermNode::MemoryLoad { point, pointer } = &before.old_form().node
            && pointer.as_ref() == cell
        {
            Some(point)
        } else {
            None
        };
        // Only the input to the call can stand in for an explicit read.
        let ty = crate::kernel::TypeParameterName::of(&term.algebraic_type);
        let retained =
            ty.is_type_parameter() && ty.has_abstract_size() && point.path_link().is_call_effect();
        if anchor.is_none() && !retained {
            return false;
        }
        let object = MemoryRange::access(cell.clone(), ProgramType::Parameter(ty));
        let Some(input) = point.before_separate_call_transition(&object, facts) else {
            return false;
        };
        if anchor.is_some_and(|point| {
            names_value_at(
                point,
                cell,
                ReadType::Abstract(ty.cell_width()),
                Some(term),
                &input,
            )
        }) {
            return true;
        }
        retained
            && input
                .seen_memory()
                .memory()
                .known_retained_value(cell)
                .and_then(|value| value.algebraic())
                .is_some_and(|stored| stored == before.kernel_operand())
    };
    preserved(a, b) || preserved(b, a)
}

// The comparison determines the observation's type. The checked footprint
// supplies its endpoints.
fn read_type(result: &Proposition) -> Option<ReadType> {
    use crate::kernel::{IntegerComparisonOperator, KernelTermNode};
    if let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = result {
        return (left.algebraic_type() == right.algebraic_type()).then(|| {
            ReadType::Abstract(
                crate::kernel::TypeParameterName::of(left.algebraic_type()).cell_width(),
            )
        });
    }
    let Proposition::ConditionIs(condition, true) = result else {
        return None;
    };
    let view = condition.operand_view();
    if view.equality().is_some() {
        return Some(ReadType::Boolean);
    }
    if view.pointer_addresses().is_some() {
        return Some(ReadType::IntegerAddress);
    }
    if let Some([left, right]) = view.pointer_values() {
        let ty = left.node().program_type;
        return (ty == right.node().program_type).then_some(ReadType::Pointer(ty));
    }
    if let Some((format, relation, _)) = view.comparison() {
        return (relation == CompareRelation::Equal
            && !matches!(
                format,
                MachineIntegerType::Int128 | MachineIntegerType::UInt128
            ))
        .then_some(ReadType::Integer(format));
    }
    if let Some((IntegerComparisonOperator::Equal, operands)) =
        crate::kernel::machine_integer::comparison::written_integer_comparison(view)
    {
        let [left, right] = operands
            .each_ref()
            .map(|operand| match operand.root().node() {
                KernelTermNode::MachineObservation { format, .. } => Some(*format),
                _ => None,
            });
        let format = left?;
        return (right == Some(format)
            && matches!(
                format,
                MachineIntegerType::Int128 | MachineIntegerType::UInt128
            ))
        .then_some(ReadType::Integer(format));
    }
    let [left, right] = view.algebraic_equality()?;
    let crate::kernel::KernelType::Algebraic(ty) = left.ty() else {
        return None;
    };
    (left.ty() == right.ty())
        .then(|| ReadType::Abstract(crate::kernel::TypeParameterName::of(ty).cell_width()))
}

/// Interpret an explicitly bounded logical range as a physical observation.
/// A modular byte count is insufficient: reversed or oversized ranges can
/// wrap to the width of a scalar. Use the actual signed endpoint difference
/// and checked scaling instead. Symbolic spans need an explicit reduction
/// to a complete cell before this primitive can use them.
fn observation_footprint(range: &MemoryRange) -> Option<(Address, u32)> {
    if range.has_wide_bounds() {
        return None;
    }
    let start = range.signed_constant_start()?;
    let end = range.signed_constant_end()?;
    let elements = u32::try_from(end.checked_sub(start)?).ok()?;
    let bytes = elements.checked_mul(range.element_width())?;
    (bytes > 0).then(|| (range.start_pointer(), bytes))
}

fn separated_memory(
    separation: &Proposition,
) -> Option<(&crate::kernel::RegionFootprint, &MemoryRange)> {
    let Proposition::ResourceSeparate { left, right } = separation else {
        return None;
    };
    match (left.as_ref(), right.as_ref()) {
        (Resource::Footprint(fp), Resource::Memory(kept))
        | (Resource::Memory(kept), Resource::Footprint(fp)) => Some((fp, kept)),
        _ => None,
    }
}

/// A snapshot observes an interval, not a scalar at its first address.
/// Select the same array versions as ordinary expression lowering and require
/// the entire interval, at both endpoints, to be the separated resource,
/// whatever bounds the pointers that name it record.
fn snapshot_observes(
    footprint: &crate::kernel::RegionFootprint,
    separated: &MemoryRange,
    goal: &Proposition,
) -> bool {
    let bytes = |range: &MemoryRange| {
        let carrier = range.pointer_carrier().with_root_bounds();
        range.clone().with_pointer_carrier(&carrier)
    };
    snapshot_observation(footprint, goal)
        .is_some_and(|observed| bytes(separated) == bytes(&observed))
}

/// `representation(pointer, start, end)` at `point`.
pub(in crate::kernel) struct ByteSnapshot<'a> {
    pub(in crate::kernel) point: &'a ProgramPoint,
    pub(in crate::kernel) pointer: &'a KernelTerm,
    pub(in crate::kernel) start: &'a KernelTerm,
    pub(in crate::kernel) end: &'a KernelTerm,
}

pub(in crate::kernel) fn byte_snapshot(
    term: &crate::kernel::StoredAlgebraicTerm,
) -> Option<ByteSnapshot<'_>> {
    use crate::kernel::KernelTermNode;
    let KernelTermNode::AlgebraicCall(call) = term.root()?.node() else {
        return None;
    };
    let [array, start, end] = call.arguments.as_slice() else {
        return None;
    };
    let KernelTermNode::ArrayReference {
        point: Some(point),
        pointer,
    } = array.node()
    else {
        return None;
    };
    (call.name == crate::kernel::REPRESENTATION_FUNCTION_NAME
        && array.ty() == &crate::kernel::KernelType::ArrayRef(ProgramType::UInt8)
        && term.algebraic_type() == &crate::kernel::AlgebraicType::representation())
        .then_some(ByteSnapshot {
            point,
            pointer,
            start,
            end,
        })
}

/// The range a snapshot equality observes across `footprint`.
fn snapshot_observation(
    footprint: &crate::kernel::RegionFootprint,
    goal: &Proposition,
) -> Option<MemoryRange> {
    use crate::kernel::ExecutionValue;
    let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = goal else {
        return None;
    };
    let ByteSnapshot {
        point: x,
        pointer,
        start,
        end,
    } = byte_snapshot(left)?;
    let ByteSnapshot {
        point: y,
        pointer: other,
        start: lo,
        end: hi,
    } = byte_snapshot(right)?;
    let [value, other] = [pointer, other].map(|pointer| ExecutionValue::Shared(pointer.clone()));
    let base = value.pointer()?;
    // Bounds recorded for a pointer are not part of the array it names, as in
    // the equality graph.
    if (start, end) != (lo, hi)
        || base.clone().with_root_bounds() != other.pointer()?.clone().with_root_bounds()
    {
        return None;
    }
    let version = |point| crate::kernel::spec::array_ref_read_point(point, &base.address().base);
    let before = version(&footprint.before_point);
    let after = version(&footprint.after_point);
    if (x, y) != (&before, &after) && (y, x) != (&before, &after) {
        return None;
    }
    MemoryRange::from_retained_bounds(
        base,
        ExecutionValue::Shared(start.clone()),
        ExecutionValue::Shared(end.clone()),
        1,
    )
}

fn preserve_footprint(
    separation: &Proposition,
    comparison: ReadType,
    result: &Proposition,
    available: &impl Fn(&Proposition) -> bool,
) -> Result<Proposition, String> {
    let (footprint, range) = separated_memory(separation)
        .ok_or("preserve requires a region footprint separated from a memory range")?;
    if snapshot_observes(footprint, range, result) {
        return Ok(result.clone());
    }
    let kind = observation_type(comparison, u32::MAX, result)
        .ok_or("preserve requires the goal to compare one typed read at both endpoints")?;
    if let Some(AccessExtent::Object(parameter)) = observation_extent(kind, result) {
        if range.has_holes() || range.parameter_object() != Some(parameter) {
            return Err(format!(
                "preserve requires the whole object of type `{}`",
                parameter.name()
            ));
        }
        return observation_equality(footprint, range.base().clone(), kind, comparison, result)
            .ok_or_else(|| {
                "preserve requires two reads of the object at the footprint endpoints".into()
            });
    }
    // A cell at the start also covers field slots that include trailing padding
    // and pointers recovered through the index of their defining store.
    if let Some((start, bytes)) = observation_footprint(range)
        && !range.has_holes()
        && kind.bytes() <= bytes
        && let Some(equality) =
            observation_equality(footprint, stored_address(start), kind, comparison, result)
    {
        return Ok(equality);
    }
    let name = kind.describe();
    let address = goal_cell(result, kind).ok_or_else(|| {
        format!("preserve requires the goal to compare two reads of one {name} cell")
    })?;
    if !contains_observation(range, &address, kind.bytes(), available) {
        return Err(format!(
            "preserve requires the {name} cell the goal reads to lie within the separated range"
        ));
    }
    observation_equality(footprint, address, kind, comparison, result).ok_or_else(|| {
        format!(
            "preserve requires the goal to compare the {name} cell's value at the footprint entry with its value at the exit"
        )
    })
}

fn contains_observation(
    range: &MemoryRange,
    address: &Address,
    bytes: u32,
    available: &impl Fn(&Proposition) -> bool,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let cell = MemoryRange::from_bound_operands(
        address.clone(),
        0u32.into(),
        1u32.into(),
        bytes,
        crate::kernel::RangeIndexKind::Int32,
    );
    let containment = Proposition::ResourceContains {
        parent: Box::new(Resource::Memory(range.clone())),
        child: Box::new(Resource::Memory(cell)),
    };
    super::fact_reasoning::computes_leaf(&containment) || available(&containment)
}

/// A separated cell spelled through a pointer read names the pointer that
/// read's defining store wrote; the goal's reads are recorded at that address.
/// One lookup on the read's own version, no history or facts.
fn stored_address(address: Address) -> Address {
    let stored = address.as_loaded_value().and_then(|read| {
        let stored = read.point.indexed_pointer_store(&read.defining_address)?;
        let OffsetView::Constant(bytes) = read.displacement.view() else {
            return None;
        };
        Some(stored.address().offset_by_bytes(u32::try_from(bytes).ok()?))
    });
    stored.unwrap_or(address)
}

/// The footprint and separated cell determine the typed observation. A
/// published return can supply its endpoint when checked cleanup follows.
fn preserve_definedness(
    separation: &Proposition,
    result: &Proposition,
    outcome_state: Option<&ExecutionState>,
    available: &impl Fn(&Proposition) -> bool,
) -> Option<(Proposition, Proposition)> {
    let Proposition::MemoryReadDefined {
        pointer,
        value_type,
        ..
    } = result
    else {
        return None;
    };
    let value_type = *value_type;
    crate::instrumentation::record_deterministic_work(1);
    let (footprint, range) = separated_memory(separation)?;
    match AccessExtent::of_type(value_type) {
        AccessExtent::Object(parameter) => {
            if range.has_holes()
                || range.parameter_object() != Some(parameter)
                || range.base() != pointer
            {
                return None;
            }
        }
        AccessExtent::Bytes(width) => {
            let starts_range = !range.has_holes()
                && observation_footprint(range)
                    .is_some_and(|(start, bytes)| &start == pointer && bytes >= width);
            if !starts_range && !contains_observation(range, pointer, width, available) {
                return None;
            }
        }
    }
    let defined = |point: &ProgramPoint, memory: &SymbolicMemory| Proposition::MemoryReadDefined {
        at: point.id(),
        memory: memory.clone(),
        point: point.path_link().clone(),
        pointer: pointer.clone(),
        value_type,
    };
    let before = defined(&footprint.before_point, &footprint.before);
    let after = defined(&footprint.after_point, &footprint.after);
    if &after != result
        && let Some(outcome) = outcome_state
        && footprint.viewability_survives_return_cleanup(outcome.memory(), pointer)
    {
        // The focused return judgment supplies its observation point. The
        // memory derivation checks that cleanup retired a distinct object.
        return Some((
            before,
            Proposition::MemoryReadDefined {
                point: outcome.memory_point(),
                at: outcome.observation_point_id(),
                memory: outcome.memory().clone(),
                pointer: pointer.clone(),
                value_type,
            },
        ));
    }
    Some((before, after))
}

// Resource field values are retained by the persistent resource contexts.
// Select one identity and one field from each endpoint; never unfold the
// resource, enumerate its other fields, or replay its modifications.
/// Construct the claim about these two projections without assuming the
/// separation or concluding that the selected field was preserved.
pub fn field_equality(
    separation: &Proposition,
    field: typed_reads::FieldSelection,
) -> Option<Proposition> {
    let Proposition::ResourceSeparate { left, right } = separation else {
        return None;
    };
    let (footprint, kept) = match (left.as_ref(), right.as_ref()) {
        (Resource::Footprint(fp), Resource::Instance(kept))
        | (Resource::Instance(kept), Resource::Footprint(fp)) => (fp, kept),
        _ => return None,
    };
    if kept.identity() != field.identity {
        return None;
    }
    field_equality_between(
        field,
        &footprint.after_resources,
        &footprint.before_resources,
    )
}

/// Form the comparison between two projections of one selected instance.
/// This constructs a goal. Its endpoints still need a proof of equality.
pub fn field_equality_between(
    field: typed_reads::FieldSelection,
    after: &ResourceContext,
    before: &ResourceContext,
) -> Option<Proposition> {
    crate::instrumentation::record_deterministic_work(2);
    let before = before.owned_instance(field.identity)?;
    let after = after.owned_instance(field.identity)?;
    if let Some(a) = after.fields().integer_term(field.index) {
        let b = before.fields().integer_term(field.index)?;
        return Some(Proposition::condition_is(
            StoredConditionTerm::integer_comparison(
                IntegerComparisonOperator::Equal,
                a.into_shared(),
                b.into_shared(),
            ),
            true,
        ));
    }
    let a = after.fields().get(field.index)?;
    let b = before.fields().get(field.index)?;
    let condition = match (a, b) {
        (
            crate::kernel::ResourceFieldValue::Algebraic(a),
            crate::kernel::ResourceFieldValue::Algebraic(b),
        ) if a.algebraic_type == b.algebraic_type => {
            return Some(Proposition::Equal(
                Term::Algebraic(a.clone().into()),
                Term::Algebraic(b.clone().into()),
            ));
        }
        (
            crate::kernel::ResourceFieldValue::Program(ProgramValue::Parameter(a)),
            crate::kernel::ResourceFieldValue::Program(ProgramValue::Parameter(b)),
        ) if a.algebraic_type == b.algebraic_type => StoredConditionTerm::algebraic_equal(a, b),
        (
            crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(a)),
            crate::kernel::ResourceFieldValue::Program(ProgramValue::Pointer(b)),
        ) => StoredConditionTerm::logical_pointer_equal(a, b),
        (
            crate::kernel::ResourceFieldValue::Program(a),
            crate::kernel::ResourceFieldValue::Program(b),
        ) => {
            let (format, left) = a.written_integer_root()?;
            let (other, right) = b.written_integer_root()?;
            if format != other
                || !matches!(
                    format,
                    MachineIntegerType::Int32
                        | MachineIntegerType::UInt8
                        | MachineIntegerType::UInt32
                        | MachineIntegerType::Int64
                        | MachineIntegerType::UInt64
                )
            {
                return None;
            }
            integer_equality(format, [left, right])?
        }
        _ => return None,
    };
    Some(Proposition::condition_is(condition, true))
}

// The goal's reads select the observation: a native comparison its own
// format, a promoted byte or halfword comparison its narrow reads, which
// must be two widenings of the same type, since a width alone cannot
// distinguish signed from unsigned reads.
fn observation_type(comparison: ReadType, bytes: u32, result: &Proposition) -> Option<ReadType> {
    let observed = match comparison {
        ReadType::Integer(MachineIntegerType::Int32) => int32_observation(result)?,
        kind => kind,
    };
    (observed.bytes() <= bytes).then_some(observed)
}

fn int32_observation(result: &Proposition) -> Option<ReadType> {
    let native = ReadType::Integer(MachineIntegerType::Int32);
    let Proposition::ConditionIs(condition, true) = result else {
        return None;
    };
    let Some((_, _, [left, right])) = condition.operand_view().comparison() else {
        return Some(native);
    };
    match (
        left.narrow_widening32_operand(),
        right.narrow_widening32_operand(),
    ) {
        (Some((left, _)), Some((right, _))) => (left == right).then_some(ReadType::Integer(left)),
        _ => Some(native),
    }
}

/// One typed observation, independent of which pair of states is being
/// compared. Instantiation constructs a claim. Establishing it still needs
/// the ordinary proof rule and evidence at the selected endpoints.
pub struct CellObservation {
    address: Address,
    kind: ReadType,
    comparison: ReadType,
    parameter: Option<crate::kernel::TypeParameterName>,
}

impl CellObservation {
    /// The selected integer read inside a larger expression. Its carrier
    /// is independent of the operator and type of the enclosing comparison.
    pub fn integer(address: Address, format: MachineIntegerType) -> Self {
        let kind = ReadType::Integer(format);
        Self {
            address,
            kind,
            comparison: kind,
            parameter: None,
        }
    }

    /// A pointer slot, independent of the elements reached through it.
    /// The slot and an indexed element need separate preservation proofs.
    pub fn pointer(address: Address, ty: ProgramType) -> Option<Self> {
        ty.pointee_type()?;
        let kind = ReadType::Pointer(ty);
        Some(Self {
            address,
            kind,
            comparison: kind,
            parameter: None,
        })
    }

    /// Keep the read's type, including the promotion used for comparison.
    /// A returned scalar or a registered load can hide its address. In that
    /// case the selected one-cell range supplies it.
    pub fn from_equality(goal: &Proposition, selected: Option<&Resource>) -> Option<Self> {
        let comparison = read_type(goal)?;
        let kind = observation_type(comparison, u32::MAX, goal)?;
        let address = goal_cell(goal, kind).or_else(|| {
            let Resource::Memory(range) = selected? else {
                return None;
            };
            (range.element_width() == kind.bytes()).then(|| range.start_pointer())
        })?;
        let parameter = if matches!(kind, ReadType::Abstract(_)) {
            let [left, _] = goal_reads(goal, kind)?;
            Some(crate::kernel::TypeParameterName::of(
                &left.algebraic?.algebraic_type,
            ))
        } else {
            None
        };
        Some(Self {
            address,
            kind,
            comparison,
            parameter,
        })
    }

    pub fn equality_at(&self, after: &ProgramPoint, before: &ProgramPoint) -> Option<Proposition> {
        let points = [after, before];
        let cell = &self.address;
        let condition = match self.kind {
            ReadType::Integer(format) => {
                let kind = crate::kernel::LoadKind::of_type(format.program_type())?;
                let words = points
                    .map(|at| crate::kernel::canonical_read_at(at, cell, kind).producer(format));
                observed_integer_equality(self.comparison, format, words.each_ref())?
            }
            ReadType::Pointer(ty) => {
                let [left, right] = points
                    .map(|at| Pointer::from_point_read(at.pointer_read_point(cell), ty, cell));
                StoredConditionTerm::logical_pointer_equal(&left, &right)
            }
            ReadType::IntegerAddress => {
                let [left, right] = points.map(|at| Address::loaded_value_at(at, cell));
                StoredConditionTerm::address_equal(&left, &right)
            }
            ReadType::Boolean => {
                let [left, right] = points.map(|at| {
                    let read =
                        crate::kernel::canonical_read_at(at, cell, crate::kernel::LoadKind::UInt8);
                    StoredConditionTerm::boolean_cell_read(
                        read.written_read_parts().0.clone(),
                        cell.clone(),
                    )
                });
                StoredConditionTerm::from_root(KernelTerm::boolean_equal([
                    left.root()?.clone(),
                    right.root()?.clone(),
                ]))?
            }
            ReadType::Abstract(_) => {
                let parameter = self.parameter.clone()?;
                let [
                    ProgramValue::Parameter(left),
                    ProgramValue::Parameter(right),
                ] = points.map(|at| at.symbolic_algebraic_load(cell, parameter.clone()))
                else {
                    return None;
                };
                return Some(Proposition::Equal(
                    Term::Algebraic((*left).into()),
                    Term::Algebraic((*right).into()),
                ));
            }
        };
        Some(Proposition::condition_is(condition, true))
    }
}

/// One side of the goal: a read of `cell` anchored at `anchor`, the point
/// whose value of the cell it names.
struct GoalRead<'a> {
    /// The read's version and cell; `None` for an integer side that is not a
    /// read, such as a value the memory stores for the cell.
    anchor: Option<ProgramPoint>,
    cell: Option<Address>,
    operand: Option<MachineOperandView<'a>>,
    algebraic: Option<&'a AlgebraicTerm>,
    truth: Option<&'a KernelTerm>,
}

/// The goal's two sides as reads, in written order: integer operands (the
/// narrow reads inside a promoted comparison), loaded pointers, or loaded
/// addresses. Read from the term; nothing is evaluated.
fn goal_reads(result: &Proposition, kind: ReadType) -> Option<[GoalRead<'_>; 2]> {
    fn algebraic(term: &AlgebraicTerm) -> Option<GoalRead<'_>> {
        let AlgebraicTermNode::MemoryLoad { point, pointer } = &term.node else {
            return None;
        };
        Some(GoalRead {
            anchor: Some(point.clone()),
            cell: Some(pointer.as_ref().clone()),
            operand: None,
            algebraic: Some(term),
            truth: None,
        })
    }
    if let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = result {
        return Some([algebraic(left.old_form())?, algebraic(right.old_form())?]);
    }
    let Proposition::ConditionIs(condition, true) = result else {
        return None;
    };
    let view = condition.operand_view();
    let loaded = |address: &Address| {
        let read = address.as_loaded_value()?;
        matches!(read.displacement.view(), OffsetView::Constant(0)).then(|| GoalRead {
            anchor: Some(read.point),
            cell: Some(read.defining_address),
            operand: None,
            algebraic: None,
            truth: None,
        })
    };
    match kind {
        ReadType::Integer(format) => {
            let operands = match view.comparison() {
                Some((_, CompareRelation::Equal, operands)) => operands,
                Some(_) => return None,
                // A 128-bit equality compares the Integer observations of
                // its two machine reads.
                None => {
                    let (IntegerComparisonOperator::Equal, roots) =
                        crate::kernel::machine_integer::comparison::written_integer_comparison_roots(
                            view,
                        )?
                    else {
                        return None;
                    };
                    roots.map(|root| match root.node() {
                        crate::kernel::KernelTermNode::MachineObservation { operand, .. } => {
                            MachineOperandView::Shared(operand)
                        }
                        _ => MachineOperandView::Shared(root),
                    })
                }
            };
            fn read(
                operand: MachineOperandView<'_>,
                format: MachineIntegerType,
            ) -> Option<GoalRead<'_>> {
                let operand = match operand.narrow_widening32_operand() {
                    Some((source, inner)) if source == format => inner,
                    _ => operand,
                };
                let read = operand.written_read_point();
                Some(GoalRead {
                    anchor: read.as_ref().map(|(anchor, _, _)| (*anchor).clone()),
                    cell: read.map(|(_, cell, _)| cell),
                    operand: Some(operand),
                    algebraic: None,
                    truth: None,
                })
            }
            let [left, right] = operands;
            Some([read(left, format)?, read(right, format)?])
        }
        ReadType::Pointer(_) => {
            let [left, right] = view.written_pointer_values()?;
            Some([loaded(left.address())?, loaded(right.address())?])
        }
        ReadType::IntegerAddress => {
            let [left, right] = view.written_address_operands()?;
            Some([loaded(left)?, loaded(right)?])
        }
        ReadType::Abstract(_) => {
            let [left, right] = view.written_algebraic_equality()?;
            Some([algebraic(left)?, algebraic(right)?])
        }
        ReadType::Boolean => {
            // A Boolean cell read is the truth of its byte: exactly the term
            // `boolean_cell_read` builds for the byte's anchor and cell.
            fn read(side: crate::kernel::BooleanOperandView<'_>) -> Option<GoalRead<'_>> {
                let [guard, _, _] = side.conditional()?;
                let (MachineIntegerType::UInt8, CompareRelation::Equal, [word, _]) =
                    guard.comparison()?
                else {
                    return None;
                };
                let (anchor, cell, _) = word.written_read_point()?;
                let built = StoredConditionTerm::boolean_cell_read(anchor.clone(), cell.clone());
                (built.root() == Some(side.root())).then(|| GoalRead {
                    anchor: Some(anchor.clone()),
                    cell: Some(cell),
                    operand: None,
                    algebraic: None,
                    truth: Some(side.root()),
                })
            }
            let [left, right] = view.equality()?;
            Some([read(left)?, read(right)?])
        }
    }
}

/// The one cell both sides of the goal read.
fn goal_cell(result: &Proposition, kind: ReadType) -> Option<Address> {
    let [left, right] = goal_reads(result, kind)?;
    match (left.cell, right.cell) {
        (Some(left), Some(right)) => {
            (stored_address(left.clone()) == stored_address(right)).then_some(left)
        }
        (Some(cell), None) | (None, Some(cell)) => Some(cell),
        (None, None) => None,
    }
}

/// Whether a read anchored at `anchor` names the cell's value at `point`:
/// it is anchored there, at a point holding the same memory, or at a version
/// the point's indexes select for the cell: its last change, or the version
/// an ordinary or pointer read takes there. Each is a key comparison after
/// one indexed lookup; no history is walked.
fn names_value_at(
    anchor: &ProgramPoint,
    cell: &Address,
    kind: ReadType,
    algebraic: Option<&AlgebraicTerm>,
    point: &ProgramPoint,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    let Some(key) = anchor.selected_read_key() else {
        return false;
    };
    let names = |version: Option<ProgramPoint>| {
        version.is_some_and(|version| version.selected_read_key() == Some(key))
    };
    if point.clone().for_exact_read().selected_read_key() == Some(key)
        || anchor.sees_the_memory_of(point)
        || names(point.unchanged_since_extent(
            cell,
            algebraic.map_or_else(
                || AccessExtent::Bytes(kind.bytes()),
                |term| AccessExtent::of_algebraic(&term.algebraic_type),
            ),
        ))
        || names(held_read_point(point, cell))
    {
        return true;
    }
    let value_type = match (kind, algebraic) {
        (ReadType::Integer(format), _) => format.program_type(),
        (ReadType::Pointer(ty), _) => ty,
        (ReadType::IntegerAddress, _) => return names(Some(point.pointer_read_point(cell))),
        (ReadType::Abstract(_), Some(term)) => {
            ProgramType::Parameter(crate::kernel::TypeParameterName::of(&term.algebraic_type))
        }
        (ReadType::Boolean, _) => ProgramType::Bool,
        (ReadType::Abstract(_), None) => return false,
    };
    names(point.ordinary_typed_version(cell, value_type))
        || names(point.place_read_version(cell, value_type))
        || LoadKind::of_type(value_type).is_some_and(|load| names(point.point_for_read(cell, load)))
}

/// The point of the pointer read that `point`'s memory states `cell` holds:
/// that read's value is the cell's value at `point`.
fn held_read_point(point: &ProgramPoint, cell: &Address) -> Option<ProgramPoint> {
    ProgramPoint::materialized_self_read(point, cell)
}

/// Whether `point`'s memory states that `cell` holds exactly the integer
/// term `operand`, as when the program stored it there or a loop view kept
/// the value it read on entry. One cell lookup.
fn holds_operand(
    point: &ProgramPoint,
    cell: &Address,
    operand: Option<MachineOperandView<'_>>,
) -> bool {
    let Some(operand) = operand else {
        return false;
    };
    let Some(held) = point.seen_memory().memory().known_value(cell) else {
        return false;
    };
    held.numeric_value()
        .written_integer_root()
        .is_some_and(|(_, root)| root == operand.root())
}

/// The equality of the cell's values at the footprint's two endpoints, built
/// from the goal's reads when one names the value at the exit and the other
/// the value at the entry.
fn observation_equality(
    footprint: &crate::kernel::RegionFootprint,
    address: Address,
    kind: ReadType,
    comparison: ReadType,
    result: &Proposition,
) -> Option<Proposition> {
    let [left, right] = goal_reads(result, kind)?;
    let cell = stored_address(address.clone());
    if [&left, &right].iter().any(|read| {
        read.cell
            .as_ref()
            .is_some_and(|read| stored_address(read.clone()) != cell)
    }) {
        return None;
    }
    let at = |read: &GoalRead<'_>, point: &ProgramPoint| {
        let cell = read.cell.as_ref().unwrap_or(&address);
        holds_operand(point, cell, read.operand)
            || read
                .anchor
                .as_ref()
                .is_some_and(|anchor| names_value_at(anchor, cell, kind, read.algebraic, point))
    };
    let (after, before) =
        if at(&left, &footprint.after_point) && at(&right, &footprint.before_point) {
            (left, right)
        } else if at(&left, &footprint.before_point) && at(&right, &footprint.after_point) {
            (right, left)
        } else {
            return None;
        };
    let condition = match kind {
        ReadType::Integer(format) => {
            let operands = [after.operand?.root(), before.operand?.root()];
            observed_integer_equality(comparison, format, operands)?
        }
        ReadType::Pointer(ty) => {
            let [a, b] = [after, before]
                .map(|read| Some(Pointer::from_point_read(read.anchor?, ty, &read.cell?)));
            StoredConditionTerm::logical_pointer_equal(&a?, &b?)
        }
        ReadType::IntegerAddress => {
            let [a, b] = [after, before]
                .map(|read| Some(crate::kernel::Load::at(read.anchor?, &read.cell?).address()));
            StoredConditionTerm::address_equal(&a?, &b?)
        }
        ReadType::Abstract(_) => {
            if let Proposition::Equal(..) = result {
                return Some(Proposition::Equal(
                    Term::Algebraic(after.algebraic?.clone().into()),
                    Term::Algebraic(before.algebraic?.clone().into()),
                ));
            }
            StoredConditionTerm::algebraic_equal(after.algebraic?, before.algebraic?)
        }
        ReadType::Boolean => StoredConditionTerm::from_root(KernelTerm::boolean_equal([
            after.truth?.clone(),
            before.truth?.clone(),
        ]))?,
    };
    Some(Proposition::condition_is(condition, true))
}

fn observed_integer_equality(
    comparison: ReadType,
    format: MachineIntegerType,
    operands: [&KernelTerm; 2],
) -> Option<StoredConditionTerm> {
    if comparison == ReadType::Integer(MachineIntegerType::Int32)
        && format != MachineIntegerType::Int32
    {
        Some(stored_word_equality(
            MachineIntegerType::Int32,
            operands.map(|word| {
                word.with_machine_observation_type(format)
                    .promote_narrow_to_int32(format)
            }),
        ))
    } else {
        integer_equality(format, operands)
    }
}

fn stored_word_equality(
    format: MachineIntegerType,
    operands: [KernelTerm; 2],
) -> StoredConditionTerm {
    let root = KernelTerm::boolean_comparison(format, CompareRelation::Equal, operands);
    StoredConditionTerm::from_root(root).expect("machine word equality")
}

fn integer_equality(
    format: MachineIntegerType,
    operands: [&KernelTerm; 2],
) -> Option<StoredConditionTerm> {
    Some(match format {
        MachineIntegerType::Int8
        | MachineIntegerType::UInt8
        | MachineIntegerType::Int16
        | MachineIntegerType::UInt16
        | MachineIntegerType::Int32
        | MachineIntegerType::UInt32 => stored_word_equality(
            format,
            operands.map(|word| word.with_machine_observation_type(format)),
        ),
        MachineIntegerType::Int64 | MachineIntegerType::UInt64 => {
            crate::kernel::machine_integer::comparison::stored_logical_comparison(
                format,
                crate::kernel::CompareRelation::Equal,
                operands.map(MachineOperandView::Shared),
                false,
            )
        }
        MachineIntegerType::Int128 | MachineIntegerType::UInt128 => {
            let [left, right] = operands.map(MachineOperandView::Shared);
            StoredConditionTerm::integer_comparison(
                IntegerComparisonOperator::Equal,
                IntegerTerm::from_machine(format, left)?.into(),
                IntegerTerm::from_machine(format, right)?.into(),
            )
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserved_wide_integer_equalities_keep_the_observation_format() {
        use crate::kernel::{IntegerComparisonOperator, KernelTermNode};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
            let word = crate::kernel::test_terms::machine_variable(format, Variable(983424));
            let symbolic = integer_equality(format, [&word, &word]).unwrap();
            let root = symbolic.root().unwrap();
            assert!(!root.has_cached_native_argument());
            let KernelTermNode::IntegerCompare {
                operator: IntegerComparisonOperator::Equal,
                arguments,
            } = root.node()
            else {
                panic!("expected structural Integer equality");
            };
            assert_eq!(arguments[0], arguments[1]);
            assert!(
                matches!(arguments[0].node(), KernelTermNode::MachineObservation { format: ty, .. } if *ty == format)
            );
            let literal = |bits| crate::kernel::test_terms::machine_literal(format, bits);
            for (right, expected) in [(1u128 << 127, true), (0, false)] {
                let folded =
                    integer_equality(format, [&literal(1u128 << 127), &literal(right)]).unwrap();
                assert_eq!(folded.operand_view().constant(), Some(expected));
            }
            assert!(
                integer_equality(
                    format,
                    [&word, &crate::kernel::test_terms::int32_literal(0)]
                )
                .is_none()
            );
        }
    }

    #[test]
    fn promoted_preservation_reads_exact_widenings_without_exporting_the_goal() {
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let widen = |source, variable| {
            crate::kernel::test_terms::machine_cast(
                source,
                T::Int32,
                crate::kernel::test_terms::machine_variable(source, variable),
            )
        };
        for (right_type, expected) in [
            (T::UInt8, Some(ReadType::Integer(T::UInt8))),
            (T::Int8, None),
        ] {
            let written = StoredConditionTerm::machine_compare(
                T::Int32,
                crate::kernel::CompareRelation::Equal,
                [
                    &widen(T::UInt8, Variable(983411)),
                    &widen(right_type, Variable(983412)),
                ]
                .map(MachineOperandView::Shared),
            );
            let root = written.kernel_operand();
            let stored = StoredConditionTerm::from_root(root.clone()).unwrap();
            let check = |condition: StoredConditionTerm| {
                let goal = Proposition::condition_is(condition.clone(), true);
                let comparison = read_type(&goal).unwrap();
                assert_eq!(comparison, ReadType::Integer(T::Int32));
                assert_eq!(observation_type(comparison, 1, &goal), expected);
                // A byte field's slot can end in padding; the range
                // still starts at the byte the goal reads.
                assert_eq!(observation_type(comparison, 2, &goal), expected);
                assert_eq!(observation_type(comparison, 4, &goal), expected);
                assert_eq!(
                    read_type(&Proposition::condition_is(condition, false)),
                    None
                );
            };
            check(stored);
            assert!(!root.has_cached_native_argument());
            check(written);
        }
    }

    #[test]
    fn return_preservation_refuses_a_view_of_the_retired_local() {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new()
            .with_local("selected", int32(5))
            .with_memory(SymbolicMemory::new().with_block("local:selected", 4));
        let local = state.locals().slot("selected").unwrap().clone();
        let range = crate::kernel::test_terms::int32_literal_range(local.clone(), 0, 4);
        let footprint = crate::kernel::RegionFootprint::statement_transition(
            "return".into(),
            &crate::kernel::program_return(ProgramExpression::value(int32(0))),
            &state,
            &state,
        );
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: Box::new(Resource::Memory(range.clone())),
        };
        let entry_view = range.loadable_fact(state.memory(), state.memory_point());
        let goal = range.loadable_fact(
            &state.memory().without_local_block(&local.base),
            Default::default(),
        );
        assert_eq!(
            apply(&separation, None, &goal, None, |fact| {
                fact == &separation || fact == &entry_view
            }),
            Err("preserve's constructed result does not match the goal".into())
        );
    }

    #[derive(Clone)]
    pub(super) struct Preservation {
        pub separation: Proposition,
        pub field: Option<typed_reads::FieldSelection>,
        pub result: Proposition,
    }
    impl Preservation {
        pub fn apply(
            &self,
            available: impl Fn(&Proposition) -> bool,
        ) -> Result<Proposition, String> {
            super::apply(&self.separation, self.field, &self.result, None, available)?;
            Ok(self.result.clone())
        }
        pub fn points(&self) -> (&ProgramPoint, &ProgramPoint) {
            let Proposition::ResourceSeparate { left, .. } = &self.separation else {
                unreachable!()
            };
            let Resource::Footprint(fp) = left.as_ref() else {
                unreachable!()
            };
            (&fp.before_point, &fp.after_point)
        }
    }

    pub(super) fn definedness_fixture(
        history: u64,
        ty: ProgramType,
    ) -> (Preservation, Proposition, Proposition, Proposition) {
        let pointer = Address::symbolic(Variable(8_410_000));
        let mut memory = SymbolicMemory::new();
        for i in 0..history {
            // Grow both related history and unrelated memory.
            memory = memory.store(
                pointer.clone(),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
            memory = memory.store(
                Address::symbolic(Variable(8_420_000 + i)),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
        }
        let before = ExecutionState::new().with_memory(memory.clone());
        let after = ExecutionState::new().with_memory(memory.store(
            Address::symbolic(Variable(8_430_000)),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        let footprint =
            crate::kernel::RegionFootprint::transition("selected".into(), &before, &after);
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: Box::new(Resource::Memory(
                crate::kernel::test_terms::int32_width_range(
                    pointer.clone(),
                    0,
                    1,
                    ty.byte_width(),
                ),
            )),
        };
        let old = Proposition::MemoryReadDefined {
            point: Default::default(),
            at: before.program_point().id(),
            memory: before.memory().clone(),
            pointer: pointer.clone(),
            value_type: ty,
        };
        let goal = Proposition::MemoryReadDefined {
            point: Default::default(),
            at: after.program_point().id(),
            memory: after.memory().clone(),
            pointer,
            value_type: ty,
        };
        (
            Preservation {
                separation: separation.clone(),
                field: None,
                result: goal.clone(),
            },
            separation,
            old,
            goal,
        )
    }

    #[test]
    fn observation_footprint_uses_nonwrapping_signed_span() {
        let _session = crate::kernel::VerificationSession::enter();
        for (start, end, width, expected) in [
            (0i32, 1i32, 4, Some(4)),
            (-1, 0, 4, Some(4)),
            (0, 0, 4, None),
            (0, -1073741823, 4, None),
            (0, 1073741825, 4, None),
            (i32::MAX, i32::MIN, 4, None),
            (i32::MIN, i32::MAX, 4, None),
        ] {
            let range = crate::kernel::test_terms::int32_width_range(
                Address::symbolic(Variable(8_499_100)),
                start as u32,
                end as u32,
                width,
            );
            assert_eq!(
                observation_footprint(&range).map(|(_, bytes)| bytes),
                expected
            );
        }
    }

    #[test]
    fn preserve_definedness_requires_exact_entry_evidence_and_complete_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [
            ProgramType::UInt8,
            ProgramType::Int32,
            ProgramType::UInt64,
            ProgramType::Int32.ptr(),
        ] {
            let (mut preservation, separation, old, goal) = definedness_fixture(4, ty);
            let available = |p: &Proposition| p == &separation || p == &old;
            assert_eq!(preservation.apply(available).unwrap(), goal);
            assert!(
                preservation
                    .apply(|p| p == &separation)
                    .unwrap_err()
                    .contains("footprint entry")
            );
            assert!(preservation.apply(|p| p == &old).is_err());
            for corruption in 0..4 {
                let mut bad = goal.clone();
                let Proposition::MemoryReadDefined {
                    at,
                    memory,
                    pointer,
                    value_type,
                    ..
                } = &mut bad
                else {
                    unreachable!()
                };
                match corruption {
                    0 => *memory = SymbolicMemory::new(),
                    1 => *pointer = Address::symbolic(Variable(8_499_000)),
                    2 => {
                        *at = ExecutionState::new()
                            .with_memory(memory.clone())
                            .program_point()
                            .id()
                    }
                    _ => {
                        *value_type = if ty == ProgramType::UInt8 {
                            ProgramType::Int32
                        } else {
                            ProgramType::UInt8
                        }
                    }
                }
                let result = &mut preservation.result;
                *result = bad;
                assert!(
                    preservation.apply(available).is_err(),
                    "corruption {corruption}"
                );
            }
            let mut swapped = separation.clone();
            let Proposition::ResourceSeparate { left, right } = &mut swapped else {
                unreachable!()
            };
            std::mem::swap(left, right);
            assert_eq!(
                preserve_definedness(&swapped, &goal, None, &available),
                Some((old, goal))
            );
        }
    }

    pub(super) fn resource_fixture(size: u64) -> (Preservation, Proposition) {
        let format = MachineIntegerType::Int32;
        resource_fixture_with_values(
            size,
            format,
            format.symbolic_value(Variable(8_390_901)),
            format.symbolic_value(Variable(8_390_902)),
        )
    }

    pub(super) fn resource_fixture_with_values(
        size: u64,
        format: MachineIntegerType,
        before_value: ProgramValue,
        after_value: ProgramValue,
    ) -> (Preservation, Proposition) {
        let schema = ResourceFieldSchema::new(vec![(
            "value".into(),
            ResourceFieldType::Program(format.program_type()),
        )])
        .unwrap();
        let instance = |identity, value| {
            ResourceInstance::new(
                InstanceId::from_variable(Variable(identity)),
                "model".into(),
                vec![].into(),
                schema.clone(),
                vec![AlgebraicValue::Program(value)].into(),
            )
            .unwrap()
        };
        let kept = instance(8_390_900, before_value.clone());
        let mut resources = ResourceContext::new();
        for i in 0..size {
            resources =
                resources.unchecked_with_fact(ResourceFact::own(Resource::Instance(instance(
                    9_000_000 + i,
                    format.symbolic_value(Variable(10_000_000 + i)),
                ))));
        }
        let before = ExecutionState::new().with_resource_context(
            resources
                .clone()
                .unchecked_with_fact(ResourceFact::own(Resource::Instance(kept.clone()))),
        );
        let after = ExecutionState::new().with_resource_context(resources.unchecked_with_fact(
            ResourceFact::own(Resource::Instance(instance(8_390_900, after_value.clone()))),
        ));
        // A supplied frame premise relates these symbolic endpoint values.
        // As with the memory fixture, establishing the premise is a separate
        // obligation, never performed by preservation application.
        let footprint =
            crate::kernel::RegionFootprint::transition("selected".into(), &before, &after);
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: Box::new(Resource::Instance(kept)),
        };
        let endpoints = [&after_value, &before_value].map(|value| {
            let (ty, operand) = value.written_integer_operand().expect("integer field");
            assert_eq!(ty, format);
            operand
        });
        let equality = match format {
            MachineIntegerType::Int64 | MachineIntegerType::UInt64 => {
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int64,
                    CompareRelation::Equal,
                    endpoints,
                )
            }
            _ => StoredConditionTerm::word32_compare_views(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                endpoints,
            ),
        };
        let goal = Proposition::condition_is(equality, true);
        (
            Preservation {
                separation,
                field: Some(typed_reads::FieldSelection {
                    identity: InstanceId::from_variable(Variable(8_390_900)),
                    index: 0,
                }),
                result: goal.clone(),
            },
            goal,
        )
    }

    #[test]
    fn wide_resource_field_equalities_retain_their_selected_endpoints() {
        for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
            let _session = crate::kernel::VerificationSession::enter();
            let variable = format.symbolic_value(Variable(8_390_901));
            let literal = crate::kernel::test_terms::machine_value(
                format,
                crate::kernel::test_terms::machine_literal(format, 7),
            );
            for (before, after) in [
                (variable.clone(), variable.clone()),
                (literal.clone(), literal.clone()),
                (variable.clone(), format.symbolic_value(Variable(8_390_902))),
                (literal, variable),
            ] {
                let (mut preservation, goal) =
                    resource_fixture_with_values(4, format, before, after);
                let separation = preservation.separation.clone();
                assert_eq!(preservation.apply(|p| p == &separation).unwrap(), goal);
                assert!(preservation.apply(|_| false).is_err());
                let (written_format, relation, [_, right], truth) = preservation
                    .result
                    .machine_comparison_operands()
                    .expect("wide equality");
                let replacement = crate::kernel::test_terms::machine_variable(
                    written_format,
                    Variable(8_390_999),
                );
                let changed = StoredConditionTerm::written_machine_comparison(
                    written_format,
                    relation,
                    [
                        crate::kernel::MachineOperandView::Shared(&replacement),
                        right,
                    ],
                );
                preservation.result = Proposition::condition_is(changed, truth);
                assert!(preservation.apply(|p| p == &separation).is_err());
            }
        }
    }

    pub(super) fn resource_history_fixture(history: u64) -> (Preservation, Proposition) {
        let (mut preservation, goal) = resource_fixture(1);
        let proposition = &mut preservation.separation;
        let Proposition::ResourceSeparate { left, right } = proposition else {
            unreachable!()
        };
        let Resource::Footprint(fp) = left.as_ref() else {
            unreachable!()
        };
        let Resource::Instance(kept) = right.as_ref() else {
            unreachable!()
        };
        let mut resources = fp.before_resources.clone();
        for _ in 0..history {
            let fact = ResourceFact::own(Resource::Instance(kept.clone()));
            resources = resources
                .without_exact_representation(&fact)
                .unwrap()
                .unchecked_with_fact(fact);
        }
        let before = ExecutionState::new().with_resource_context(resources);
        let after = ExecutionState::new().with_resource_context(fp.after_resources.clone());
        **left = Resource::Footprint(crate::kernel::RegionFootprint::transition(
            "selected".into(),
            &before,
            &after,
        ));
        (preservation, goal)
    }

    #[test]
    fn resource_preservation_selects_exact_identity_field_and_values() {
        let (preservation, goal) = resource_fixture(8);
        assert_eq!(preservation.apply(|_| true).unwrap(), goal);
        assert!(
            preservation.apply(|_| false).is_err(),
            "separation must be available"
        );
        for field in [
            typed_reads::FieldSelection {
                identity: InstanceId::from_variable(Variable(8_390_999)),
                index: 0,
            },
            typed_reads::FieldSelection {
                identity: InstanceId::from_variable(Variable(8_390_900)),
                index: 1,
            },
        ] {
            let (mut preservation, _) = resource_fixture(8);
            let selected = &mut preservation.field;
            *selected = Some(field);
            assert!(preservation.apply(|_| true).is_err());
        }
        let (mut preservation, _) = resource_fixture(8);
        let result = &mut preservation.result;
        *result = Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(
                crate::kernel::test_terms::int32_var(Variable(8_390_902)),
                crate::kernel::test_terms::int32_literal(99),
            ),
            true,
        );
        assert!(
            preservation.apply(|_| true).is_err(),
            "the annotation cannot invent a value"
        );
    }

    pub(super) fn observe(
        memory: &SymbolicMemory,
        address: &Address,
        ty: ProgramType,
    ) -> ProgramValue {
        let paths = crate::kernel::eval::evaluate_logical_memory_load_paths(
            memory,
            address.clone(),
            ty,
            Default::default(),
            Vec::new(),
            &PureFactContext::new(),
        );
        let [path] = paths.as_slice() else {
            panic!("one logical read");
        };
        let ExpressionOutcome::Value(value) = &path.outcome else {
            panic!("logical value");
        };
        value.clone()
    }

    pub(super) fn observe_point(
        point: &ProgramPoint,
        address: &Address,
        ty: ProgramType,
    ) -> ProgramValue {
        observe(point.seen_memory().memory(), address, ty)
    }

    pub(super) fn fixture(history: u64, cached: bool) -> (Preservation, Proposition) {
        let address = Address::symbolic(Variable(8_310_000));
        let changed = Address::symbolic(Variable(8_310_001));
        let mut before = SymbolicMemory::new();
        for i in 0..history {
            before = before.store(
                Address::symbolic(Variable(8_320_000 + i)),
                crate::kernel::test_terms::int32_literal_value(i as u32),
            );
        }
        if cached {
            before = before.store(
                address.clone(),
                ProgramValue::typed_pointer(
                    Address::symbolic(Variable(8_310_002)),
                    ProgramType::Int32.ptr(),
                ),
            );
        }
        let after = before
            .clone()
            .without_possible_aliasing_cells(&changed, 4, &PureFactContext::new())
            .store(
                changed.clone(),
                crate::kernel::test_terms::int32_literal_value(1),
            );
        let resource = |p, bytes| {
            Box::new(Resource::Memory(
                crate::kernel::test_terms::int32_width_range(p, 0, 1, bytes),
            ))
        };
        let entry = ExecutionState::new().with_memory(before.clone());
        let exit = entry.clone().with_memory(after.clone());
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(
                crate::kernel::RegionFootprint::transition("selected".into(), &entry, &exit),
            )),
            right: resource(address.clone(), C_POINTER_BYTE_WIDTH),
        };
        let ProgramValue::Pointer(before_value) =
            observe_point(&entry.program_point(), &address, ProgramType::Int32.ptr())
        else {
            unreachable!()
        };
        let ProgramValue::Pointer(after_value) =
            observe_point(&exit.program_point(), &address, ProgramType::Int32.ptr())
        else {
            unreachable!()
        };
        let result = Proposition::condition_is(
            StoredConditionTerm::reduced_pointer_equal(&after_value, &before_value),
            true,
        );
        (
            Preservation {
                separation,
                field: None,
                result: result.clone(),
            },
            result,
        )
    }

    pub(super) fn abstract_fixture(history: u64) -> (Preservation, Proposition) {
        let (mut preservation, _) = fixture(history, false);
        let (before, after) = preservation.points();
        let address = Address::symbolic(Variable(8_310_000));
        let ty = ProgramType::Parameter(TypeParameterName::intern("TransportValue"));
        let ProgramValue::Parameter(a) = observe_point(after, &address, ty) else {
            unreachable!()
        };
        let ProgramValue::Parameter(b) = observe_point(before, &address, ty) else {
            unreachable!()
        };
        let goal = Proposition::condition_is(
            crate::kernel::StoredConditionTerm::algebraic_equal(&a, &b),
            true,
        );
        let Proposition::ResourceSeparate { right, .. } = &mut preservation.separation else {
            unreachable!()
        };
        **right = Resource::Memory(MemoryRange::access(address, ty));
        let result = &mut preservation.result;
        *result = goal.clone();
        (preservation, goal)
    }

    #[test]
    fn boolean_preservation_compares_the_truth_of_each_endpoint_read() {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, _) = fixture(0, false);
        let Proposition::ResourceSeparate { left, .. } = &preservation.separation else {
            unreachable!()
        };
        let Resource::Footprint(footprint) = left.as_ref() else {
            unreachable!()
        };
        let address = Address::symbolic(Variable(983421));
        let other = Address::symbolic(Variable(983422));
        let read = |point: &ProgramPoint, cell: &Address| {
            StoredConditionTerm::boolean_cell_read(point.clone().for_exact_read(), cell.clone())
                .root()
                .unwrap()
                .clone()
        };
        let goal = |after: &Address, before: &Address| {
            Proposition::condition_is(
                StoredConditionTerm::from_root(KernelTerm::boolean_equal([
                    read(&footprint.after_point, after),
                    read(&footprint.before_point, before),
                ]))
                .unwrap(),
                true,
            )
        };
        let kind = ReadType::Boolean;
        let expected = goal(&address, &address);
        assert_eq!(
            observation_equality(footprint, address.clone(), kind, kind, &expected),
            Some(expected)
        );
        let mismatched = goal(&address, &other);
        assert!(observation_equality(footprint, address, kind, kind, &mismatched).is_none());
    }

    #[test]
    fn abstract_preservation_requires_the_right_whole_object() {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut preservation, goal) = abstract_fixture(0);
        let Proposition::ResourceSeparate { left, right } = &preservation.separation else {
            unreachable!()
        };
        assert_eq!(
            &observation_resource(left, &goal, None).unwrap(),
            right.as_ref()
        );
        let address = Address::symbolic(Variable(8_310_000));
        for ty in [
            ProgramType::UInt64,
            ProgramType::Parameter(TypeParameterName::intern("Other")),
        ] {
            let Proposition::ResourceSeparate { right, .. } = &mut preservation.separation else {
                unreachable!()
            };
            **right = Resource::Memory(MemoryRange::access(address.clone(), ty));
            assert!(preservation.apply(|_| true).is_err());
        }
    }

    #[test]
    fn abstract_memory_preservation_compares_the_goal_reads() {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut preservation, goal) = abstract_fixture(8);
        assert_eq!(preservation.apply(|_| true).unwrap(), goal);
        let result = &mut preservation.result;
        let Proposition::Equal(Term::Algebraic(new), Term::Algebraic(old)) = result else {
            unreachable!()
        };
        // Corrupt the recorded annotation directly. Ordinary equality
        // formation refuses the mixed domains before preservation runs.
        let mut wrong = old.old_form().clone();
        wrong.algebraic_type = TypeParameterName::intern("WrongTransportValue").algebraic_type();
        *old = wrong.into();
        assert!(
            KernelTerm::try_algebraic_equal([new.kernel_operand(), old.kernel_operand()]).is_err()
        );
        assert!(
            preservation.apply(|_| true).is_err(),
            "abstract types must agree"
        );
    }

    #[test]
    fn preserve_constructs_its_result_independently_of_the_annotation() {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut preservation, goal) = fixture(8, false);
        assert_eq!(
            preserve_footprint(
                &preservation.separation,
                read_type(&goal).unwrap(),
                &goal,
                &|_| false
            ),
            Ok(goal)
        );
        let mut wrong_domain = preservation.clone();
        let Some(([left, right], true)) = wrong_domain.result.written_pointer_equality() else {
            panic!("distinct complete read domains");
        };
        let left = left.with_provenance(Address::symbolic(Variable(8_399_099)));
        wrong_domain.result = Proposition::condition_is(
            StoredConditionTerm::written_pointer_equal(&left, &right),
            true,
        );
        assert!(
            wrong_domain
                .apply(|_| true)
                .unwrap_err()
                .contains("constructed result")
        );
        let result = &mut preservation.result;
        *result = Proposition::condition_is(
            StoredConditionTerm::written_address_equal(
                &Address::symbolic(Variable(8_399_000)),
                &Address::symbolic(Variable(8_399_001)),
            ),
            true,
        );
        let error = preservation.apply(|_| true).unwrap_err();
        assert!(error.contains("compare two reads of one"), "{error}");
    }

    #[test]
    fn preserve_uses_the_indexed_integer_version_of_each_selected_endpoint() {
        for (kind, format) in [
            (LoadKind::Int128, MachineIntegerType::Int128),
            (LoadKind::UInt128, MachineIntegerType::UInt128),
        ] {
            let value = format
                .constant_value(
                    crate::kernel::MachineIntegerConstant::from_bits(format, 1u128 << 127).unwrap(),
                )
                .unwrap();
            check_indexed_preservation(kind, format, 16, value);
        }
        check_indexed_preservation(
            LoadKind::Bits64,
            MachineIntegerType::Int64,
            8,
            ProgramValue::int64_literal(i64::MIN),
        );
        check_indexed_preservation(
            LoadKind::Bits64,
            MachineIntegerType::UInt64,
            8,
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::literal(1u64 << 63)),
        );
        check_indexed_preservation(
            LoadKind::UInt32,
            MachineIntegerType::UInt32,
            4,
            ProgramValue::UInt32(crate::kernel::RetainedUInt32::literal(0x8000_0000)),
        );
        check_indexed_preservation(
            LoadKind::Int16,
            MachineIntegerType::Int16,
            2,
            ProgramValue::Int16(crate::kernel::RetainedInt16::literal(0x8000)),
        );
        check_indexed_preservation(
            LoadKind::UInt16,
            MachineIntegerType::UInt16,
            2,
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::literal(0x8000)),
        );
        check_indexed_preservation(
            LoadKind::Int8,
            MachineIntegerType::Int8,
            1,
            ProgramValue::Int8(crate::kernel::RetainedInt8::literal(0x80)),
        );
        check_indexed_preservation(
            LoadKind::UInt8,
            MachineIntegerType::UInt8,
            1,
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::literal(0x80)),
        );
    }

    fn check_indexed_preservation(
        load_kind: LoadKind,
        format: MachineIntegerType,
        bytes: u32,
        stored: ProgramValue,
    ) {
        let _session = crate::kernel::VerificationSession::enter();
        let address = |name: &str| {
            Address::new(
                AddressBase::Concrete(name.into()),
                AddressOffset::constant(0),
            )
        };
        let slot = address("local:unsigned");
        let other = address("local:signed");
        let start = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block("local:unsigned", bytes)
                .with_block("local:signed", 4),
        );
        let before = start
            .clone()
            .with_memory(start.memory().clone().store(slot.clone(), stored));
        let after = before.clone().with_memory(
            before
                .memory()
                .clone()
                .store(other, crate::kernel::test_terms::int32_literal_value(1)),
        );
        let read = |state: &ExecutionState| {
            let version = state
                .program_point()
                .indexed_integer_version(&slot, load_kind)
                .unwrap();
            let path = crate::kernel::eval::evaluate_indexed_read(
                version,
                &state.program_point(),
                slot.clone(),
                format.program_type(),
                Default::default(),
                Vec::new(),
            );
            let ExpressionOutcome::Value(value) = path.outcome else {
                panic!("expected a typed integer read");
            };
            let (actual, root) = value.written_integer_root().unwrap();
            if load_kind == LoadKind::Bits64 {
                assert_eq!(actual.bits(), 64);
            } else {
                assert_eq!(actual, format);
            }
            root.clone()
        };
        let before_read = read(&before);
        let after_read = read(&after);
        assert_eq!(before_read, after_read);
        let footprint =
            crate::kernel::RegionFootprint::transition("signed store".into(), &before, &after);
        let comparison = match bytes {
            1 | 2 => MachineIntegerType::Int32,
            8 => MachineIntegerType::Int64,
            _ => format,
        };
        let comparison_type = ReadType::Integer(comparison);
        let inputs = [&after_read, &before_read];
        let condition = match bytes {
            16 => crate::kernel::IntegerComparisonOperator::Equal.condition(
                IntegerTerm::from_machine(format, MachineOperandView::Shared(&after_read)).unwrap(),
                IntegerTerm::from_machine(format, MachineOperandView::Shared(&before_read))
                    .unwrap(),
            ),
            8 => {
                let observed = inputs.map(|root| root.with_machine_observation_type(comparison));
                StoredConditionTerm::written_machine_comparison(
                    comparison,
                    CompareRelation::Equal,
                    observed.each_ref().map(MachineOperandView::Shared),
                )
            }
            _ => {
                let observed = inputs.map(|root| {
                    if format == comparison {
                        root.clone()
                    } else {
                        crate::kernel::test_terms::machine_cast(format, comparison, root.clone())
                    }
                });
                StoredConditionTerm::machine_compare(
                    comparison,
                    CompareRelation::Equal,
                    observed.each_ref().map(MachineOperandView::Shared),
                )
            }
        };
        let expected = Proposition::condition_is(condition, true);
        let observed = observation_type(comparison_type, bytes, &expected).unwrap();
        let observed_format = if bytes == 8 { comparison } else { format };
        assert_eq!(observed, ReadType::Integer(observed_format));
        let observation = CellObservation::from_equality(&expected, None).unwrap();
        assert_eq!(observation.address, slot);
        assert_eq!(observation.kind, observed);
        assert_eq!(
            observation.equality_at(&after.program_point(), &before.program_point()),
            Some(expected.clone()),
            "recorded endpoints for {format:?}",
        );
        if bytes <= 8 {
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let derived = observation_equality(
                &footprint,
                slot.clone(),
                observed,
                comparison_type,
                &expected,
            )
            .unwrap();
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports,
                "{format:?}"
            );
            let Proposition::ConditionIs(stored, true) = &derived else {
                panic!("expected stored word equality");
            };
            assert!(!stored.root().unwrap().has_cached_native_argument());
            assert_eq!(derived, expected);
        }
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: Box::new(Resource::Memory(
                crate::kernel::test_terms::int32_width_range(slot, 0, 1, bytes),
            )),
        };
        assert_eq!(
            apply(&separation, None, &expected, None, |fact| fact
                == &separation),
            Ok(())
        );
        if bytes < 4 {
            let other_format = match format {
                MachineIntegerType::Int8 => MachineIntegerType::UInt8,
                MachineIntegerType::UInt8 => MachineIntegerType::Int8,
                MachineIntegerType::Int16 => MachineIntegerType::UInt16,
                MachineIntegerType::UInt16 => MachineIntegerType::Int16,
                _ => unreachable!("narrow test format"),
            };
            let mixed = Proposition::condition_is(
                StoredConditionTerm::machine_compare(
                    comparison,
                    CompareRelation::Equal,
                    [
                        &crate::kernel::test_terms::machine_cast(format, comparison, after_read),
                        &crate::kernel::test_terms::machine_cast(
                            other_format,
                            comparison,
                            before_read.with_machine_observation_type(other_format),
                        ),
                    ]
                    .map(MachineOperandView::Shared),
                ),
                true,
            );
            assert_eq!(observation_type(comparison_type, bytes, &mixed), None);
            assert!(apply(&separation, None, &mixed, None, |fact| fact == &separation).is_err());
        }
    }

    #[test]
    fn preserve_checks_exact_footprint_endpoints_and_available_evidence() {
        let _session = crate::kernel::VerificationSession::enter();
        for cached in [false, true] {
            let (preservation, goal) = fixture(8, cached);
            assert_eq!(preservation.apply(|_| true).unwrap(), goal);
            assert!(preservation.apply(|_| false).is_err());
            let mut partial = preservation.clone();
            let Proposition::ResourceSeparate { right, .. } = &mut partial.separation else {
                unreachable!()
            };
            let Resource::Memory(range) = right.as_ref() else {
                unreachable!()
            };
            let address = range.start_pointer();
            **right = Resource::Memory(crate::kernel::test_terms::int32_width_range(
                address, 0, 1, 1,
            ));
            assert!(partial.apply(|fact| fact == &partial.separation).is_err());
            for corruption in 0..3 {
                let mut broken = preservation.clone();
                let Proposition::ResourceSeparate { left, right } = &mut broken.separation else {
                    unreachable!()
                };
                if corruption == 0 {
                    **right = Resource::Memory(crate::kernel::test_terms::int32_width_range(
                        Address::symbolic(Variable(8_310_099)),
                        0,
                        1,
                        C_POINTER_BYTE_WIDTH,
                    ));
                } else {
                    let Resource::Footprint(fp) = left.as_ref() else {
                        unreachable!()
                    };
                    let mut before = fp.before.clone();
                    let mut after = fp.after.clone();
                    if corruption == 1 {
                        before = SymbolicMemory::new();
                    } else {
                        after = SymbolicMemory::new();
                    }
                    let entry = ExecutionState::new().with_memory(before);
                    let exit = entry.clone().with_memory(after);
                    **left = Resource::Footprint(crate::kernel::RegionFootprint::transition(
                        "wrong endpoint".into(),
                        &entry,
                        &exit,
                    ));
                }
                assert!(
                    broken.apply(|fact| fact == &broken.separation).is_err(),
                    "corruption {corruption}, cached={cached}"
                );
            }
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/proof/preservation.rs");
}
