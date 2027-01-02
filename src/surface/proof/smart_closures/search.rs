//! Select proofs from kernel propositions. Raise the terms a certificate needs.
use super::*;
use crate::kernel::IntegerComparisonOperator as Op;
use crate::kernel::search::copied_values::GoalRead;
use crate::kernel::{LoadKind, ProgramPoint, StoredConditionTerm};
use crate::kernel::{OffsetTree, OffsetView};
use crate::surface::proof::smart_execution::{FootprintProof, TransportSource};

// A loadable fact describes a byte span. A containment claim additionally
// records the element type, the pointer and both index operands. Project
// those once and keep the whole claim, including its formation conditions.
fn containment_ranges(mut goal: &Proposition) -> Option<(&Resource, &Resource)> {
    while let Proposition::And(stated, _) = goal {
        goal = stated;
    }
    let Proposition::ResourceContains { parent, child } = goal else {
        return None;
    };
    Some((parent, child))
}

fn range_observations(
    resource: &Resource,
    lo: &SyntaxTerm,
    hi: &SyntaxTerm,
) -> Option<[Operand; 2]> {
    let Resource::Memory(range) = resource else {
        return None;
    };
    let [a, b] = range.stored_bounds();
    let format = range.kind().machine_format();
    Some([
        Operand::observe(a.operand_view(), format, lo)?,
        Operand::observe(b.operand_view(), format, hi)?,
    ])
}

fn restrict_view(parent: ResourceSubject, child: ResourceSubject) -> TheoremApplication {
    TheoremApplication {
        name: "click::separation::viewable_restrict".into(),
        arguments: [parent, child]
            .into_iter()
            .map(|resource| SyntaxTerm::Resource(Box::new(resource)))
            .collect::<Vec<_>>()
            .into(),
    }
}

/// An explicit deduction uses its listed facts. During ordinary solve,
/// the context may also close an endpoint before arithmetic search.
#[derive(Clone, Copy)]
enum ViewPremises<'p> {
    Selected(&'p [CitedPremise]),
    Recorded(&'p [CitedPremise]),
}

/// Look only at the relation and its two operand roots. In particular, a
/// failed probe before CloseByFact must not raise or lower the whole goal.
fn conditional_disequality(goal: &Proposition) -> Option<(Proposition, [Proposition; 2])> {
    use crate::kernel::KernelTermNode as Node;
    let Proposition::ConditionIs(condition, truth) = goal else {
        return None;
    };
    let comparison = condition.producer_view().root().node();
    let arguments = match (comparison, *truth) {
        (
            Node::BoolCompare {
                relation: CompareRelation::Equal,
                arguments,
                ..
            }
            | Node::IntegerCompare {
                operator: Op::Equal,
                arguments,
            }
            | Node::BoolEqual { arguments },
            false,
        )
        | (
            Node::IntegerCompare {
                operator: Op::NotEqual,
                arguments,
            },
            true,
        ) => arguments,
        _ => return None,
    };
    let choice = match (arguments[0].node(), arguments[1].node()) {
        (Node::If { .. }, Node::If { .. }) => return None,
        (Node::If { .. }, _) => &arguments[0],
        (_, Node::If { .. }) => &arguments[1],
        _ => return None,
    };
    machine_bridges::conditional_equations(choice)
}

/// A load may have more than one integer interpretation. Preserve
/// the comparison's format only when it reads this exact kind of cell.
fn read_format(kind: LoadKind, goal: &Proposition) -> Option<MachineIntegerType> {
    if let Some((format, _, _)) = goal.machine_comparison_kind()
        && LoadKind::of_type(format.program_type()) == Some(kind)
    {
        return Some(format);
    }
    MachineIntegerType::from_program_type(kind.scalar_read_type()?)
}

// An implication's premise can simplify to literal true. The kernel
// permits an explicit equality which lowers to true to be vacuous, but
// the literal itself gives the planner no endpoints for `rewrite(x, y)».
// Follow only the wrappers that preserve equality evidence in Surface.
fn has_rewrite_operands(mut proposition: &SyntaxProposition) -> bool {
    let mut positive = true;
    loop {
        match proposition {
            SyntaxProposition::At {
                proposition: inner, ..
            } => proposition = inner,
            SyntaxProposition::Not(inner) => {
                positive = !positive;
                proposition = inner;
            }
            SyntaxProposition::Comparison { operator, .. } => {
                return matches!(
                    (operator, positive),
                    (ComparisonOperator::Equal, true) | (ComparisonOperator::NotEqual, false)
                );
            }
            _ => return false,
        }
    }
}

// A retained load has a domain at its own observation point. Keep
// those bounds in the structural proof instead of asking the signed
// theorem to read the operands again at the current point.
fn scalar_arithmetic_guard(goal: &Proposition) -> bool {
    crate::kernel::machine_integer::definedness::ordinary_arithmetic_guard_view(goal).is_some_and(
        |guard| {
            // Unary negation is encoded as zero minus the operand. Its
            // strict lower bound proves the two Integer comparisons directly.
            if guard.operation_kind() == crate::kernel::OverflowOperation::Subtract
                && matches!(
                    guard.operands[0].operand_view().written_literal_bits(),
                    Some((_, 0))
                )
            {
                return false;
            }
            guard.operands.iter().all(|operand| {
                let MachineOperandView::Shared(root) = operand.operand_view();
                crate::surface::proof::surface_synthesis::bitvector_term_is_load_free(root)
            })
        },
    )
}

thread_local! {
    static PREDICATE_SEARCH_PATH: std::cell::RefCell<BTreeSet<String>> = const { std::cell::RefCell::new(BTreeSet::new()) };
}
// Search cycle prevention belongs to the active search, never proof state.
struct PredicateSearchGuard(String);
impl PredicateSearchGuard {
    fn enter(name: &str) -> Option<Self> {
        PREDICATE_SEARCH_PATH
            .with(|path| path.borrow_mut().insert(name.to_string()))
            .then(|| Self(name.to_string()))
    }
}
impl Drop for PredicateSearchGuard {
    fn drop(&mut self) {
        PREDICATE_SEARCH_PATH.with(|path| path.borrow_mut().remove(&self.0));
    }
}

/// The goal determines both the exact member and the sole population
/// premise. Leave historical counts, wildcards and other equalities alone.
fn exact_zero_count_member(goal: &SyntaxProposition) -> Option<&ResourceClause> {
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = goal
    else {
        return None;
    };
    // The comparison elaborator observes a native count with to_integer.
    // The kernel theorem takes the count itself as its argument.
    fn operand(term: &SyntaxTerm) -> &SyntaxTerm {
        match term {
            SyntaxTerm::Call { name, arguments }
                if name == "to_integer" && arguments.len() == 1 =>
            {
                &arguments[0]
            }
            SyntaxTerm::IntegerContext(inner) => operand(inner),
            // A count raised at a state whose population is the entry's is
            // spelled `old(count(..))`; the theorem's conclusion lowers to
            // the same kernel count when nothing changed it since entry.
            SyntaxTerm::Old(inner) => operand(inner),
            _ => term,
        }
    }
    let (member, zero) = match (operand(left), operand(right)) {
        (SyntaxTerm::ResourceCount(member), zero) | (zero, SyntaxTerm::ResourceCount(member)) => {
            (member, zero)
        }
        _ => return None,
    };
    let is_zero = match zero {
        SyntaxTerm::IntegerLiteral(value) => value == "0",
        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => value == &int32(0),
        _ => false,
    };
    if is_zero
        && let ResourceClause::Declared { arguments, .. } = member.as_ref()
        && arguments.len() >= 2
        && !arguments
            .iter()
            .any(|arg| matches!(arg, SyntaxTerm::ResourceWildcard))
    {
        return Some(member);
    }
    None
}

fn population_zero_application(member: &ResourceClause) -> TheoremApplication {
    TheoremApplication {
        name: "population_member_count_zero".into(),
        arguments: vec![SyntaxTerm::ResourceCount(Box::new(member.clone()))].into(),
    }
}

/// The region that last wrote the memory the goal comparison's one memory
/// read is named in. The read's own point selects the newest recorded point
/// with that memory by one index lookup (`RecordedStates::point_naming_read`);
/// no memory history is walked, since the kernel's naming already shows the
/// read unchanged from there to the current state. Only a bounded run of
/// write-free regions before that point is stepped over.
fn region_naming_goal_read<'a>(
    search_input: &Proof<'a>,
    records: &RecordedStates,
) -> Option<CodeRegionRef> {
    let [left, right] = goal_comparison_reads(search_input)?;
    let read = match (left, right) {
        (Some(read), None) | (None, Some(read)) => read,
        _ => return None,
    };
    region_writing_read(
        records,
        recorded_region_naming_read(records, &read.point)?,
        false,
    )
}

/// [`region_naming_goal_read`] for a goal that compares a read the function
/// returns with one at function entry, `result == old(a[i])`. Both sides
/// are reads; the entry read is named at function entry rather than at a
/// region, so the one side named at a region selects it.
pub(in crate::surface::proof) fn region_naming_returned_read<'a>(
    search_input: &Proof<'a>,
    records: &RecordedStates,
) -> Option<CodeRegionRef> {
    let [left, right] = goal_comparison_reads(search_input)?;
    let named = |read: Option<ComparisonRead>| {
        read.and_then(|read| recorded_region_naming_read(records, &read.point))
    };
    let index = match (named(left), named(right)) {
        (Some(index), None) | (None, Some(index)) => index,
        _ => return None,
    };
    region_writing_read(records, index, true)
}

/// The regions the goal's observations are anchored at: for each read of a
/// goal comparison, the region its recorded point belongs to, as
/// `at(point, ..)` spells it, and the region that wrote the memory it reads;
/// for a goal stated over one memory state, the region that wrote it. One
/// index lookup each.
pub(in crate::surface::proof) fn regions_naming_goal_reads(
    search_input: &Proof<'_>,
    records: &RecordedStates,
) -> Vec<CodeRegionRef> {
    let mut regions = Vec::new();
    let writing = |memory: &crate::kernel::SymbolicMemory| {
        records
            .region_writing_memory(&crate::kernel::intern_memory_ref(memory))
            .cloned()
    };
    let mut record = |anchor: &ProgramPoint| {
        if let Some((ProgramPointSelector::ProgramPoint(point), state)) =
            records.point_naming_read(anchor)
        {
            regions.push(point.region.clone());
            if let Some(writer) = writing(state.memory()) {
                regions.push(writer);
            } else if let ProgramPointRef {
                region: CodeRegionRef::Region(index),
                kind: ProgramPointKind::Entry,
            } = point
                && let Some(previous) = index.checked_sub(1)
            {
                // Rebinding a resource can change the entry snapshot without
                // writing program bytes. Try the preceding write, still subject
                // to the kernel's footprint and endpoint checks.
                regions.extend(region_writing_read(records, previous, false));
            }
        }
    };
    if let Some(reads) = goal_comparison_reads(search_input) {
        for read in reads.into_iter().flatten() {
            record(&read.point);
        }
    } else if let Some(Proposition::ConditionIs(condition, true)) = search_input.goal() {
        // A pointer equality retains each read on its loaded address,
        // outside the integer operand pair.
        let view = condition.operand_view();
        if let Some(pointers) = view.written_pointer_values() {
            for pointer in pointers {
                if let Some(read) = pointer.address().as_loaded_value() {
                    record(&read.point);
                }
            }
        }
    }
    if let Some(
        Proposition::ResourceViewable { memory, .. }
        | Proposition::MemoryLoadable { memory, .. }
        | Proposition::MemoryReadDefined { memory, .. },
    ) = search_input.goal()
    {
        regions.extend(writing(memory));
    }
    regions
}

/// The location, selected state and kind of a comparison operand's read.
struct ComparisonRead {
    point: ProgramPoint,
    address: Address,
    kind: LoadKind,
}

/// A comparison operand's selected read, including a registered load name.
fn comparison_read(operand: MachineOperandView<'_>) -> Option<ComparisonRead> {
    let registered;
    let (point, address, kind) = if let Some(variable) = operand.variable() {
        registered = crate::kernel::registered_load_read_for_variable(variable)?;
        registered.written_read_parts()
    } else {
        operand.written_read_parts()?
    };
    Some(ComparisonRead {
        point: point.clone(),
        address: address.clone(),
        kind,
    })
}

/// The goal's equality spelled at both ends of one region, selected from the
/// reads' retained points. One side reads a field at `region(N).entry` or
/// `region(N).exit`. The recorded state at that point must select that side's
/// read, and the recorded state at the region's other end must select the
/// other side's read version, so spelling the other side there lowers back to
/// the same read. The pair then names the region whose footprint can preserve
/// the cell. `None` when the sides are not such a pair.
fn region_anchored_transport_goal(
    search_input: &Proof<'_>,
    goal: &SyntaxProposition,
    reads: [&ComparisonRead; 2],
) -> Option<SyntaxProposition> {
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = goal
    else {
        return None;
    };
    let sides = [left, right];
    let (anchored, (point, field)) = sides.iter().enumerate().find_map(|(index, side)| {
        let SyntaxTerm::At {
            selector: ProgramPointSelector::ProgramPoint(point),
            expression,
        } = side
        else {
            return None;
        };
        (matches!(point.kind, ProgramPointKind::Entry | ProgramPointKind::Exit)
            && matches!(expression.as_ref(), SyntaxTerm::Field { .. }))
        .then_some((index, (point, expression)))
    })?;
    let free = 1 - anchored;
    let other = ProgramPointRef {
        region: point.region.clone(),
        kind: match point.kind {
            ProgramPointKind::Entry => ProgramPointKind::Exit,
            _ => ProgramPointKind::Entry,
        },
    };
    let view = search_input.premise_fixed_state_view()?;
    // A read's key is its version point; the view a recorded state selects
    // it in is not part of which read it is.
    let selects = |at: &ProgramPointRef, read: &ComparisonRead| {
        view.fixed_state
            .recorded_states
            .get(at)
            .and_then(|state| {
                state
                    .program_point()
                    .point_for_read(&read.address, read.kind)
            })
            .is_some_and(|selected| {
                selected.read_version_id().is_some()
                    && selected.read_version_id() == read.point.read_version_id()
            })
    };
    if !selects(point, reads[anchored]) || !selects(&other, reads[free]) {
        return None;
    }
    let respelled = SyntaxTerm::At {
        selector: ProgramPointSelector::ProgramPoint(other),
        expression: field.clone(),
    };
    let (left, right) = if free == 0 {
        (respelled, sides[1].clone())
    } else {
        (sides[0].clone(), respelled)
    };
    Some(SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    })
}

#[test]
fn proof_search_inspects_selected_reads_without_exporting_the_word() {
    use crate::kernel::{KernelTerm, KernelTermExport, Variable, VerificationSession};

    let _session = VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let address = Address::symbolic(Variable(1_098_923));
    let before = KernelTermExport::machine_export_count();
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let kind = LoadKind::of_type(format.program_type()).expect("integer read");
        let root = KernelTerm::scalar_read_descriptor(format, &point, &address, kind)
            .expect("selected scalar read");
        assert!(!root.has_cached_machine_leaf());
        let read = comparison_read(MachineOperandView::Shared(&root)).expect("proof search read");
        assert_eq!(
            (read.point, read.address, read.kind),
            (point.clone(), address.clone(), kind)
        );
        assert!(!root.has_cached_machine_leaf());
    }
    assert_eq!(KernelTermExport::machine_export_count(), before);
}

#[test]
fn unsigned_order_search_keeps_operand_order_and_requires_a_positive_comparison() {
    use crate::kernel::{KernelTermExport, Variable, VerificationSession, test_terms as t};
    use CompareRelation as R;
    use UnsignedOrder as O;
    let _session = VerificationSession::enter();
    let ty = MachineIntegerType::UInt32;
    let left = t::machine_variable(ty, Variable(1_098_924));
    let right = t::binary(
        ty,
        MachineBinaryOp::Subtract,
        t::machine_variable(ty, Variable(1_098_925)),
        t::machine_literal(ty, 1),
    );
    let exports = KernelTermExport::machine_export_count();
    for (relation, expected) in [
        (R::LessThan, Some(O::Less)),
        (R::LessEqual, Some(O::LessEqual)),
        (R::GreaterThan, Some(O::Greater)),
        (R::GreaterEqual, Some(O::GreaterEqual)),
        (R::Equal, None),
    ] {
        let field = t::conditions::written_comparison(ty, relation, [&left, &right]);
        for truth in [true, false] {
            let goal = Proposition::condition_is(field.clone(), truth);
            let parts = unsigned_order_parts(&goal);
            assert_eq!(parts.map(|(order, _)| order), expected.filter(|_| truth));
            if let Some((_, operands)) = parts {
                assert!(operands[0].same_predicate_operand(MachineOperandView::Shared(&left)));
                assert!(operands[1].same_predicate_operand(MachineOperandView::Shared(&right)));
            }
            assert!(!field.root().unwrap().has_cached_machine_leaf());
        }
    }
    assert_eq!(exports, KernelTermExport::machine_export_count());
}

fn goal_comparison_reads(search_input: &Proof<'_>) -> Option<[Option<ComparisonRead>; 2]> {
    let (_, _, operands, true) = search_input.goal()?.machine_comparison_operands()? else {
        return None;
    };
    Some(operands.map(comparison_read))
}

/// The region whose exit or effect names the read's exact recorded point.
fn recorded_region_naming_read(records: &RecordedStates, point: &ProgramPoint) -> Option<usize> {
    let (selector, _) = records.point_naming_read(point)?;
    let ProgramPointSelector::ProgramPoint(ProgramPointRef {
        region: CodeRegionRef::Region(index),
        kind: ProgramPointKind::Exit | ProgramPointKind::Effect,
    }) = *selector
    else {
        return None;
    };
    Some(index)
}

/// The region at or before `index` that wrote: the index names the newest
/// point with a read's memory. Regions that wrote nothing and left memory
/// as it was, such as the storage markers a Rust call's operands leave
/// behind it, keep that memory; step back over at most a bounded run of
/// them to the region that wrote. `past_unrun` also steps over a region with
/// no record: this path took another arm, or the region is still open.
fn region_writing_read(
    records: &RecordedStates,
    mut index: usize,
    past_unrun: bool,
) -> Option<CodeRegionRef> {
    for _ in 0..MAX_WRITE_FREE_TRANSPORT_REGIONS {
        crate::instrumentation::record_deterministic_work(1);
        let region = CodeRegionRef::Region(index);
        let Ok(Resource::Footprint(footprint)) = records.footprint(&region) else {
            if !past_unrun {
                return None;
            }
            index = index.checked_sub(1)?;
            continue;
        };
        if !footprint.complete
            || !footprint.members.is_empty()
            || crate::kernel::intern_memory_ref(&footprint.after)
                != crate::kernel::intern_memory_ref(&footprint.before)
        {
            return Some(region);
        }
        index = index.checked_sub(1)?;
    }
    None
}

/// The region whose write a read at `memory` follows back to: the region
/// recorded to end at that memory, or, when steps that recorded no region
/// changed it since (the lifetime ends of a function's locals at its
/// exit), the newest statement's region, stepping back over write-free ones
/// and, with `past_unrun`, over those this path never ran.
pub(in crate::surface::proof) fn region_writing_memory_or_latest(
    records: &RecordedStates,
    memory: &crate::kernel::SharedMemory,
    past_unrun: bool,
) -> Option<CodeRegionRef> {
    records
        .region_writing_memory(memory)
        .cloned()
        .or_else(|| region_writing_read(records, records.latest_statement()?, past_unrun))
}

/// The region whose write a read at the start of `region` follows back to,
/// stepping back over regions that wrote no memory. Those may still have
/// started or ended the storage of a local.
pub(in crate::surface::proof) fn region_writing_before(
    records: &RecordedStates,
    region: &std::sync::Arc<crate::kernel::RegionFootprint>,
) -> Option<CodeRegionRef> {
    let mut footprint = region.clone();
    for _ in 0..MAX_WRITE_FREE_TRANSPORT_REGIONS {
        crate::instrumentation::record_deterministic_work(1);
        let before = crate::kernel::intern_memory_ref(&footprint.before);
        let writer = records.region_writing_memory(&before)?.clone();
        let Ok(Resource::Footprint(earlier)) = records.footprint(&writer) else {
            return None;
        };
        if !earlier.complete || !earlier.members.is_empty() || earlier == footprint {
            return Some(writer);
        }
        footprint = earlier;
    }
    None
}

/// The write-free regions [`region_naming_goal_read`] steps back over.
const MAX_WRITE_FREE_TRANSPORT_REGIONS: usize = 32;

/// After stored reads resolve, the same indicators can occur in a different
/// order. At most three 0-or-1 terms fit in int32 regardless of their guards.
/// Observe the uncast sums with `to_integer` so the checked arithmetic leaf
/// can compute the equality without treating the outer native casts as atoms.
fn observed_reordered_indicator_sum(surface: &SyntaxProposition) -> Option<SyntaxProposition> {
    fn indicator_count(mut value: &SyntaxTerm) -> Option<usize> {
        fn literal(expression: &SyntaxTerm, value: u32) -> bool {
            match expression {
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(actual)) => {
                    actual == &int32(value)
                }
                SyntaxTerm::IntegerLiteral(actual) => *actual == value.to_string(),
                _ => false,
            }
        }

        let mut count = 0;
        while let SyntaxTerm::Add(prefix, term) = value {
            let SyntaxTerm::If {
                then_branch,
                else_branch,
                ..
            } = term.as_ref()
            else {
                return None;
            };
            if count == 3 || !literal(then_branch, 1) || !literal(else_branch, 0) {
                return None;
            }
            count += 1;
            value = prefix;
        }
        (count >= 2 && literal(value, 0)).then_some(count)
    }

    let uncast = |expression: &SyntaxTerm| match expression {
        SyntaxTerm::CUnary {
            operand,
            op:
                CUnaryOp::Cast(CastShape {
                    target_type: crate::kernel::ProgramType::Int32,
                    ..
                }),
        } => Some(operand.clone()),
        _ => None,
    };
    let SyntaxProposition::Comparison {
        left,
        operator: ComparisonOperator::Equal,
        right,
    } = surface
    else {
        return None;
    };
    let left = uncast(left)?;
    let right = uncast(right)?;
    if indicator_count(&left)? != indicator_count(&right)? {
        return None;
    }

    let observe = |expression: Box<SyntaxTerm>| SyntaxTerm::Call {
        name: "to_integer".into(),
        arguments: vec![*expression].into(),
    };
    Some(SyntaxProposition::Comparison {
        left: observe(left),
        operator: ComparisonOperator::Equal,
        right: observe(right),
    })
}

/// The base of a written element address. Raising can spell one as either
/// `&p[i]` or `p + i`; the kernel checks the actual displacements.
fn element_address_base(expression: &SyntaxTerm) -> Option<&ProgramExpression> {
    match expression {
        SyntaxTerm::ProgramExpression(ProgramExpression::AddressOf(target))
            if let ProgramExpression::Index(base, _) = target.as_ref() =>
        {
            Some(base)
        }
        SyntaxTerm::ProgramExpression(ProgramExpression::Add(base, _)) => Some(base),
        SyntaxTerm::Add(base, _) if let SyntaxTerm::ProgramExpression(base) = base.as_ref() => {
            Some(base)
        }
        // The address of element zero raises as the base itself.
        SyntaxTerm::ProgramExpression(base @ ProgramExpression::Variable(_)) => Some(base),
        _ => None,
    }
}

/// The base of the array one element of which a written descriptor names:
/// `p` for `memory(p[i])` and for `memory((p + i)[0..1])`. The caller has
/// read from the kernel goal that the range is one element.
fn element_resource_base(resource: &ResourceSubject) -> Option<SyntaxTerm> {
    match resource {
        ResourceSubject::SavedMemory {
            base, end: None, ..
        } => Some(base.clone()),
        ResourceSubject::SavedMemory { base, .. } => range_base(base),
        ResourceSubject::Memory(segment) => match &segment.surface {
            ContractSegmentSurface::Range { base, .. } => range_base(base),
            _ => None,
        },
        _ => None,
    }
}

fn range_base(mut base: &SyntaxTerm) -> Option<SyntaxTerm> {
    // A generated range casts its address to the pointer type of its elements.
    while let SyntaxTerm::CUnary {
        operand,
        op: CUnaryOp::Cast(_),
    } = base
    {
        base = operand;
    }
    element_address_base(base).map(|base| SyntaxTerm::ProgramExpression(base.clone()))
}

/// The current goal supplies each scalar decoding. The selected premise
/// supplies the held cell. Only the endpoints vary along the proof.
fn preservation_bridge(
    input: &Proof<'_>,
    read: &PreservedRead<'_>,
    cells: &std::collections::HashMap<crate::kernel::Address, LoadKind>,
) -> Option<CitedPremise> {
    use crate::kernel::proof::preservation::{CellObservation, field_equality_between};
    let SyntaxTerm::At { selector, .. } = &read.historical else {
        return None;
    };
    let view = input.premise_fixed_state_view()?;
    let before = view.fixed_state.recorded_states.get(selector)?;
    let after = view.fixed_state.state;
    let spelling = SyntaxProposition::Comparison {
        left: read.current.clone(),
        operator: ComparisonOperator::Equal,
        right: read.historical.clone(),
    };
    let kernel = if let Some(field) = observation_field(&spelling) {
        field_equality_between(field, after.resources(), before.resources())?
    } else {
        let Proposition::ResourceSeparate { right, .. } = &read.separations.first()?.kernel else {
            return None;
        };
        let Resource::Memory(range) = right.as_ref() else {
            return None;
        };
        let address = range.start_pointer();
        let kind = cells.get(&address)?;
        let format = read_format(*kind, input.goal()?)?;
        CellObservation::integer(address, format)
            .equality_at(&after.program_point(), &before.program_point())?
    };
    Some(CitedPremise { kernel, spelling })
}

/// A raised model field carries the instance that supplied it, even when
/// the same name now denotes another instance. Select only a single such
/// projection. The kernel verifies both endpoints against the separation.
fn observation_field(target: &SyntaxProposition) -> Option<crate::kernel::TransportFieldSelection> {
    let mut selection = Ok(None);
    crate::surface::proof::fixed_state_proofs::conversion_conditions::walk_written_expressions_in_proposition(target, &mut |term| {
        let SyntaxTerm::ResourceField(access) = term else { return };
        crate::instrumentation::record_deterministic_work(1);
        let Some(identity) = access.identity.instance().filter(|_| {
            access.children.is_empty()
                && access.field_index != crate::kernel::ResourceFieldProjection::WITNESS
                && !matches!(access.point_scope, crate::surface::PointScope::PointOnly)
        }) else {
            selection = Err(());
            return;
        };
        let field = crate::kernel::TransportFieldSelection::new(identity, access.field_index);
        match selection {
            Ok(None) => selection = Ok(Some(field)),
            Ok(Some(previous)) if previous == field => {}
            _ => selection = Err(()),
        }
    });
    selection.ok().flatten()
}

#[test]
fn a_preserved_field_has_one_resolved_identity_and_index() {
    use crate::kernel::{InstanceId, TransportFieldSelection, Variable};
    let field = |id, index| {
        SyntaxTerm::ResourceField(crate::surface::ResourceFieldAccess {
            owner: "holder".into(),
            identity: InstanceId::from_variable(Variable(id)).into(),
            resource_name: "model".into(),
            children: Vec::new(),
            field: "value".into(),
            field_index: index,
            point_scope: crate::surface::PointScope::Lexical,
            click_type: None,
        })
    };
    let selected = |right| {
        observation_field(&SyntaxProposition::Comparison {
            left: SyntaxTerm::Old(Box::new(field(7, 3))),
            operator: ComparisonOperator::Equal,
            right,
        })
    };
    assert_eq!(
        selected(field(7, 3)),
        Some(TransportFieldSelection::new(
            InstanceId::from_variable(Variable(7)),
            3
        ))
    );
    assert_eq!(selected(field(8, 3)), None);
    assert_eq!(selected(field(7, 4)), None);
}

fn is_field_observation(term: &SyntaxTerm) -> bool {
    match term {
        SyntaxTerm::Field { .. } => true,
        SyntaxTerm::At { expression, .. } => {
            matches!(expression.as_ref(), SyntaxTerm::Field { .. })
        }
        _ => false,
    }
}

/// The field side of a comparison, in the order of the written operands.
fn field_at_two_points(left: &SyntaxTerm, right: &SyntaxTerm) -> Option<usize> {
    fn anchor(term: &SyntaxTerm) -> (Option<&ProgramPointSelector>, &SyntaxTerm) {
        match term {
            SyntaxTerm::At {
                selector:
                    selector @ ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Region(_) | CodeRegionRef::Path(_),
                        kind: ProgramPointKind::Entry | ProgramPointKind::Exit,
                    }),
                expression,
            } => (Some(selector), expression),
            _ => (None, term),
        }
    }
    for (index, earlier, current) in [(1, left, right), (0, right, left)] {
        let (earlier_point, earlier_read) = anchor(earlier);
        let (current_point, current_read) = anchor(current);
        let across_entry = earlier_point.is_some()
            && earlier_point == current_point
            && matches!(earlier_read, SyntaxTerm::Old(read) if read.as_ref() == current_read);
        let across_named_points = earlier_point.is_some()
            && current_point.is_some()
            && earlier_point != current_point
            && earlier_read == current_read;
        if matches!(current_read, SyntaxTerm::Field { .. }) && (across_entry || across_named_points)
        {
            return Some(index);
        }
    }
    None
}

/// Retain the array base and index when a read is spelled as *(p + i).
/// Only the planner uses this spelling. Replay checks the original goal.
fn offset_read_as_index(read: &SyntaxTerm) -> Option<SyntaxTerm> {
    if !matches!(
        read,
        SyntaxTerm::CUnary {
            op: CUnaryOp::Load,
            ..
        } | SyntaxTerm::ProgramExpression(ProgramExpression::Load(_))
    ) {
        return None;
    }
    let ProgramExpression::Load(pointer) = contract_expression_as_program_expression(read)? else {
        return None;
    };
    let ProgramExpression::Add(base, index) = *pointer else {
        return None;
    };
    Some(SyntaxTerm::Index(
        Box::new(SyntaxTerm::ProgramExpression(*base)),
        Box::new(SyntaxTerm::ProgramExpression(*index)),
    ))
}

impl<'a> crate::surface::proof::ProofSearch<'a> {
    /// A broad separation is a search hint. Record its restriction to the
    /// actual cell so checked replay never walks the footprint's ranges.
    fn close_from_separated_range(
        input: &Proof<'a>,
        target: &SyntaxProposition,
        source: &SyntaxProposition,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("close_from_separated_range");
        let close = || input.driver().apply_step(ProofStep::CloseByFact);
        let SyntaxProposition::Separate { left, right } = source else {
            return close();
        };
        let (fp, parent, reverse) = match (left, right) {
            (fp @ ResourceSubject::Footprint(_), parent) => (fp, parent, false),
            (parent, fp @ ResourceSubject::Footprint(_)) => (fp, parent, true),
            _ => return close(),
        };
        let indexed_cell = |read: &SyntaxTerm| {
            let indexed = offset_read_as_index(read);
            let SyntaxTerm::Index(base, index) = indexed.as_ref().unwrap_or(read) else {
                return None;
            };
            Some(ResourceSubject::SavedMemory {
                base: *base.clone(),
                start: *index.clone(),
                end: None,
            })
        };
        let cell = match target {
            SyntaxProposition::Defined { expression } => indexed_cell(expression),
            SyntaxProposition::Comparison { left, right, .. } => {
                // Prefer the current read, in either orientation. An equality
                // between two explicit endpoints has only saved reads.
                indexed_cell(left)
                    .or_else(|| indexed_cell(right))
                    .or_else(|| {
                        [right, left].into_iter().find_map(|term| match term {
                            SyntaxTerm::At { expression, .. } => indexed_cell(expression),
                            _ => None,
                        })
                    })
            }
            _ => None,
        };
        let Some(cell) = cell else { return close() };
        let (a, b) = if reverse { (&cell, fp) } else { (fp, &cell) };
        let exact = SyntaxProposition::Separate {
            left: a.clone(),
            right: b.clone(),
        };
        let contains = SyntaxProposition::Contains {
            parent: parent.clone(),
            child: cell.clone(),
        };
        let Some(element) = Self::indexed_containment_step(&contains) else {
            return close();
        };
        let mut proof = input.clone();
        let mut premises = vec![source.clone()];
        for (parent, child) in [(left, a), (right, b)] {
            let premise = SyntaxProposition::Contains {
                parent: parent.clone(),
                child: child.clone(),
            };
            let scope = proof.driver().open_have(premise.clone())?;
            let closed = if let Some(closed) = scope.driver().try_direct_logical_closure()? {
                closed
            } else {
                let step = if parent == fp {
                    Self::indexed_containment_step(&premise).expect("reflexive containment")
                } else {
                    element.clone()
                };
                scope.driver().apply_step_then_close(step)?
            };
            proof = closed.join()?;
            premises.push(premise);
        }
        let application = TheoremApplication {
            name: "click::separation::separate_restrict".into(),
            arguments: [left, right, a, b]
                .into_iter()
                .map(|r| SyntaxTerm::Resource(Box::new(r.clone())))
                .collect::<Vec<_>>()
                .into(),
        };
        let separated = proof
            .driver()
            .open_have(exact)?
            .driver()
            .apply_step_then_close(ProofStep::ApplyPlannedTheorem {
                application,
                premises,
            })?;
        separated
            .join()?
            .driver()
            .apply_step(ProofStep::CloseByFact)
    }

    /// Reuse the footprint index rather than guessing the protected range
    /// from the spelling of a read. Each candidate still has to prove the
    /// focused observation using ordinary checked steps.
    fn try_footprint_observation(
        input: &Proof<'a>,
        listed: Option<&[CitedPremise]>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_footprint_observation");
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        if !matches!(
            goal,
            Proposition::MemoryReadDefined { .. }
                | Proposition::MemoryLoadable { .. }
                | Proposition::Equal(..)
        ) && !crate::kernel::proof::preservation::compares_observations(goal)
            && !matches!(
                goal.written_integer_comparison(),
                Some((Op::Equal, _, true))
            )
        {
            return Ok(None);
        }
        let facts = input.facts().implicit_transport_assumptions();
        if listed.is_none() && !facts.has_nonmemory_separations() {
            return Ok(None);
        }
        let Some(view) = input.premise_fixed_state_view() else {
            return Ok(None);
        };
        // Select the footprint from the kernel's read points. Only a selected
        // separation needs syntax to state the cell restriction in a certificate.
        let spelling = std::cell::OnceCell::new();
        let target = || {
            spelling
                .get_or_init(|| input.structural_proposition_candidate(goal))
                .as_ref()
        };
        let attempt = |surface: &SyntaxProposition| {
            let Some(target) = target() else {
                return Ok(None);
            };
            attempt::candidate_outcome(Self::close_from_separated_range(input, target, surface))
        };
        if let Some(cited) = listed {
            for premise in cited {
                let Proposition::ResourceSeparate { left, right } = &premise.kernel else {
                    continue;
                };
                if !matches!(left.as_ref(), Resource::Footprint(_))
                    && !matches!(right.as_ref(), Resource::Footprint(_))
                {
                    continue;
                }
                // The frame rule can also consult entry definedness,
                // viewability or containment. Require every such lookup
                // to succeed using only the listed premises.
                // A resource field is the one observation whose value does
                // not identify its owner. A memory separation needs no field.
                let field = if matches!(left.as_ref(), Resource::Instance(_))
                    || matches!(right.as_ref(), Resource::Instance(_))
                {
                    let Some(target) = target() else {
                        return Ok(None);
                    };
                    let Some(field) = observation_field(target) else {
                        continue;
                    };
                    Some(field)
                } else {
                    None
                };
                if crate::kernel::proof::preservation::apply(
                    &premise.kernel,
                    field,
                    goal,
                    Some(view.fixed_state.state),
                    |fact| {
                        cited
                            .iter()
                            .any(|p| p.kernel == *fact && input.facts().contains(fact))
                    },
                )
                .is_ok()
                    && let Some(closed) = attempt(&premise.spelling)?
                {
                    return Ok(Some(closed));
                }
            }
            return Ok(None);
        }
        // Unrestricted search already tried close() on this exact goal
        // before selecting a footprint. Only a new separation can help.
        let Some(context) = input.context_surface_propositions() else {
            return Ok(None);
        };
        let records = view.fixed_state.recorded_states;
        let mut seen = BTreeSet::new();
        for region in input.observation_regions(view.fixed_state) {
            let Ok(footprint) = records.footprint(&region) else {
                continue;
            };
            if !seen.insert(footprint.clone()) {
                continue;
            }
            for fact in facts.footprint_separations(&footprint) {
                crate::instrumentation::record_deterministic_work(1);
                for surface in input
                    .local_surface_facts()
                    .surfaces(fact)
                    .chain(context.surfaces(fact))
                {
                    if matches!(
                        surface,
                        SyntaxProposition::Separate {
                            left: ResourceSubject::Footprint(_),
                            ..
                        } | SyntaxProposition::Separate {
                            right: ResourceSubject::Footprint(_),
                            ..
                        }
                    ) && let Some(closed) = attempt(surface)?
                    {
                        return Ok(Some(closed));
                    }
                }
            }
        }
        Ok(None)
    }

    /// Try a goal-local computation or a checked derivation over selected
    /// premises. A missing list permits only goal-local computation.
    /// A read through one pointer of a cited pointer equality, where memory
    /// records a store through the other. The checked `rewrite` names the
    /// pointer the store used, so the read lowers to the stored value. The
    /// rewritten goal must hold without facts or from the listed premises
    /// alone before `CloseByFact` closes it. Each cited pointer equality is tried
    /// in both orientations; no other premise or state is read. Expansion
    /// writes `{ rewrite(p, q); close(); }`.
    fn try_pointer_equality_rewrite_using(
        input: &Proof<'a>,
        cited: Option<&[CitedPremise]>,
        listed: &[Proposition],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_pointer_equality_rewrite_using");
        // `deduce` closes from its listed premises only: after the rewrite,
        // the goal must hold without facts or from those premises alone.
        let listed = crate::kernel::proof::PureFactStore::from_ordered(listed);
        let Some(cited) = cited else {
            return Ok(None);
        };
        for premise in cited {
            let Proposition::ConditionIs(condition, true) = &premise.kernel else {
                continue;
            };
            if condition.pointer_equality().is_none() {
                continue;
            }
            let reverse = premise.reversed_equality();
            for equality in std::iter::once(premise).chain(reverse.as_ref()) {
                crate::instrumentation::record_deterministic_work(1);
                let Some(rewritten) =
                    attempt::candidate_outcome(input.driver().apply_cited_rewrite(equality))?
                else {
                    continue;
                };
                if !rewritten.goal().is_some_and(|goal| {
                    crate::kernel::proposition_holds_without_facts(goal) || listed.available(goal)
                }) {
                    continue;
                }
                if let Some(closed) = attempt::candidate_outcome(
                    rewritten.driver().apply_step(ProofStep::CloseByFact),
                )? && closed.is_complete()
                {
                    return Ok(Some(closed));
                }
            }
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn try_local_checked_closure(
        search_input: &Proof<'a>,
        premises: Option<Vec<CitedPremise>>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_local_checked_closure");
        if search_input
            .goal()
            .is_some_and(crate::surface::planning::solve::computes_with_known)
            || Self::known_bridge_using(search_input, premises.as_deref().unwrap_or(&[]))?
        {
            return search_input
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .map(Some);
        }
        if let Some(closed) =
            attempt::candidate_outcome(Self::try_intrinsic_sum_bound(search_input))?.flatten()
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = attempt::candidate_outcome(
                Self::try_bounded_observation_identity_using(search_input, premises),
            )?
            .flatten()
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_pointer_translation_using(
            search_input,
            premises.as_deref().unwrap_or_default(),
        )? {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            Self::try_widened_unsigned_sum_using(search_input, premises.as_deref().unwrap_or(&[]))?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_address_words_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_quotient_shift_using(search_input, Some(premises))?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_integer_algebra(search_input)? {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_conditional_bridge_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_machine_bridge_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_division_bound_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_multiply_order_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(premises) = &premises
            && let Some(closed) = Self::try_product_bound_using(search_input, premises)?
        {
            return Ok(Some(closed));
        }
        if let Some(guard) = search_input
            .goal()
            .and_then(uint64_increment_upper_bound_guard)
            && let Some(sources) = &premises
            && let Some(step) = sources.iter().find_map(|source| {
                (source.kernel == guard)
                    .then(|| uint64_increment_upper_bound_application(&source.spelling))
                    .flatten()
            })
            && let Some(applied) =
                attempt::candidate_outcome(search_input.driver().apply_step(step))?
        {
            if applied.focused_discharged() {
                return Ok(Some(applied));
            }
            if let Some(closed) =
                attempt::candidate_outcome(applied.driver().apply_step(ProofStep::CloseByFact))?
            {
                return Ok(Some(closed));
            }
        }
        // A cited literal result of a completed call can replace the wide
        // operand of a returning conversion before direct computation.
        if let Some([cited]) = premises.as_deref()
            && let SyntaxProposition::Comparison {
                left: SyntaxTerm::RegionResult(_),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::Value(_)),
            } = &cited.spelling
            && let Some(rewritten) =
                attempt::candidate_outcome(search_input.driver().apply_cited_rewrite(cited))?
        {
            if rewritten.focused_discharged() {
                return Ok(Some(rewritten));
            }
            if rewritten
                .goal()
                .is_some_and(crate::surface::planning::solve::computes_with_known)
                && let Some(closed) = attempt::candidate_outcome(
                    rewritten.driver().apply_step(ProofStep::CloseByFact),
                )?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    /// Construct an interval-product proof over the explicitly selected facts.
    /// Selection is slow work; replay names the four bounds and four corners.
    pub(in crate::surface::proof) fn try_product_bound_using(
        search_input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_product_bound_using");
        use crate::kernel::{IntegerTerm, SharedIntegerTerm};
        let Some((a, b)) = search_input
            .goal()
            .and_then(integer_composition::integer_less_equal_parts)
        else {
            return Ok(None);
        };
        let (a, b) = (&a, &b);
        let (product, target, lower) = if let Some(target) = a.as_constant() {
            (b, target, true)
        } else if let Some(target) = b.as_constant() {
            (a, target, false)
        } else {
            return Ok(None);
        };
        let crate::kernel::IntegerNode::Binary(
            crate::kernel::KernelIntegerOperator::Multiply,
            x,
            y,
        ) = product.node()
        else {
            return Ok(None);
        };
        // The cited bound supplies its operand's exact spelling, even when
        // the goal names the complete product through an Integer let binding.
        let mut selected: [Option<(BigInt, CitedPremise, SyntaxTerm)>; 4] =
            std::array::from_fn(|_| None);
        for (i, operand) in [&x, &y].into_iter().enumerate() {
            if let Some(value) = operand.as_constant() {
                let written = super::super::surface_synthesis::integer_typed_expression(
                    surface_signed_integer_literal(value),
                );
                let bound = SyntaxProposition::Comparison {
                    left: written.clone(),
                    operator: ComparisonOperator::LessEqual,
                    right: written.clone(),
                };
                let bound = CitedPremise {
                    kernel: CitedPremise::integer_relation(
                        Op::LessEqual,
                        operand.clone(),
                        operand.clone(),
                    ),
                    spelling: bound,
                };
                selected[2 * i] = Some((value.clone(), bound.clone(), written.clone()));
                selected[2 * i + 1] = Some((value.clone(), bound, written));
            }
        }
        for cited in premises {
            let surface = &cited.spelling;
            let written = super::integer_composition::canonical_surface(surface)
                .unwrap_or_else(|| surface.clone());
            let Some((written_left, _, written_right)) = integer_surface_ordered_parts(&written)
            else {
                continue;
            };
            for (a, b) in integer_composition::less_equal_readings(&cited.kernel) {
                for (i, operand) in [&x, &y].into_iter().enumerate() {
                    for (upper, bounded, endpoint) in [(false, &b, &a), (true, &a, &b)] {
                        if !bounded
                            .value_reading_or_self()
                            .same_node(&operand.value_reading_or_self())
                        {
                            continue;
                        }
                        let Some(value) = endpoint.as_constant() else {
                            continue;
                        };
                        let index = i * 2 + usize::from(upper);
                        if selected[index]
                            .as_ref()
                            .is_none_or(|(old, _, _)| if upper { value < old } else { value > old })
                        {
                            selected[index] = Some((value.clone(), cited.clone(), {
                                let written = if upper {
                                    written_left.clone()
                                } else {
                                    written_right.clone()
                                };
                                // Native bounds supply a machine spelling; theorem
                                // arguments denote its mathematical observation.
                                if operand.value_reading_or_self().machine().is_some()
                                    && super::integer_composition::observed_argument(&written)
                                        .is_none()
                                {
                                    SyntaxTerm::Call {
                                        name: "to_integer".into(),
                                        arguments: vec![written].into(),
                                    }
                                } else {
                                    written
                                }
                            }));
                        }
                    }
                }
            }
        }
        let [
            Some((lo_x, p0, written_x)),
            Some((hi_x, p1, _)),
            Some((lo_y, p2, written_y)),
            Some((hi_y, p3, _)),
        ] = selected
        else {
            return Ok(None);
        };
        if lo_x > hi_x || lo_y > hi_y {
            return Ok(None);
        }
        let mut corners = Vec::with_capacity(4);
        for x in [&lo_x, &hi_x] {
            for y in [&lo_y, &hi_y] {
                let work = (x.bits() as usize + 1)
                    .saturating_mul(y.bits() as usize + 1)
                    .saturating_add(target.bits() as usize + 1);
                if crate::instrumentation::deadline_exceeded_with_work(work) {
                    return Ok(None);
                }
                let value = x * y;
                if if lower {
                    target > &value
                } else {
                    &value > target
                } {
                    return Ok(None);
                }
                let product = SyntaxTerm::Multiply(
                    Box::new(surface_signed_integer_literal(x)),
                    Box::new(surface_signed_integer_literal(y)),
                );
                let (left, right) = if lower {
                    (surface_signed_integer_literal(target), product)
                } else {
                    (product, surface_signed_integer_literal(target))
                };
                let constant =
                    |n: &BigInt| SharedIntegerTerm::from(IntegerTerm::constant(n.clone()));
                let product = SharedIntegerTerm::multiply(&constant(x), &constant(y));
                let target = constant(target);
                let (a, b) = if lower {
                    (target, product)
                } else {
                    (product, target)
                };
                corners.push(CitedPremise {
                    kernel: CitedPremise::integer_relation(Op::LessEqual, a, b),
                    spelling: SyntaxProposition::Comparison {
                        left: super::super::surface_synthesis::integer_typed_expression(left),
                        operator: ComparisonOperator::LessEqual,
                        right,
                    },
                });
            }
        }
        let mut proof = search_input.clone();
        for corner in &corners {
            let scope = proof
                .driver()
                .open_have_kernel(corner.kernel.clone(), corner.spelling.clone())?;
            let closed = scope.driver().apply_step(ProofStep::CloseByFact)?;
            proof = closed.join()?;
        }
        let mut cited = vec![p0, p1, p2, p3];
        cited.extend(corners);
        let arguments = vec![
            written_x,
            written_y,
            surface_signed_integer_literal(&lo_x),
            surface_signed_integer_literal(&hi_x),
            surface_signed_integer_literal(&lo_y),
            surface_signed_integer_literal(&hi_y),
            surface_signed_integer_literal(target),
        ];
        let proof = proof.driver().apply_cited_planned_theorem(
            TheoremApplication {
                name: format!(
                    "click::integer::product_{}_bound",
                    if lower { "lower" } else { "upper" }
                ),
                arguments: arguments.into(),
            },
            &cited,
        )?;
        Ok(Some(proof.driver().apply_step(ProofStep::CloseByFact)?))
    }

    /// Strategy dispatch for the smart arithmetic step. Keep the same selected
    /// premise order, explicit certificates, and refusal precedence as solve.
    pub(in crate::surface::proof) fn apply_cited_arithmetic(
        search_input: &Proof<'a>,
        premises: &[CitedPremise],
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_cited_arithmetic");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return Err(search_input.step_error("checked-only verification forbids arithmetic search; write its proof steps explicitly"));
        }
        let premises = &search_input.spelled_citations(premises);
        if let Some(closed) = Self::try_quotient_shift_using(search_input, Some(premises))? {
            return Ok(closed);
        }
        if let Some(closed) = Self::try_conditional_bridge_using(search_input, premises)? {
            return Ok(closed);
        }
        if let Some(closed) = Self::try_machine_bridge_using(search_input, premises)? {
            return Ok(closed);
        }
        if let Some(proof) = Self::try_integer_composition_using(search_input, premises)? {
            return Ok(proof);
        }
        if let Some(closed) = Self::try_signed_interval_using(search_input, premises)? {
            return Ok(closed);
        }
        if search_input.goal().is_some_and(|goal| {
            crate::kernel::proof::arithmetic_special::signed_definedness_query(goal).is_some()
        }) {
            let pairs = premises
                .iter()
                .map(|p| (p.kernel.clone(), p.spelling.clone()))
                .collect::<Vec<_>>();
            if pairs.iter().all(|(kernel, _)| {
                search_input
                    .facts()
                    .listed_premise_available(kernel, &[], false)
            }) && let Some(closed) =
                Self::try_restricted_signed_definedness_closure(search_input, &pairs)?
            {
                return Ok(closed);
            }
        }
        if let Some(proof) = Self::try_unsigned_order_step_using(search_input, premises) {
            return Ok(proof);
        }
        let ordinary = search_input.arithmetic_refusal(premises);
        if let Some(refuted) = Self::disequality_by_refutation(search_input, premises) {
            return refuted;
        }
        match Self::try_wide_arithmetic_using(search_input, premises) {
            Ok(proof) => Ok(proof),
            Err(Some(reason)) => Err(search_input.step_error(format!(
                "arithmetic read the current goal as a 64-bit comparison: {reason}"
            ))),
            Err(None) => ordinary,
        }
    }

    pub(in crate::surface::proof) fn try_signed_interval_using(
        search_input: &Proof<'a>,
        premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_interval_using");
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(surface_goal)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let pairs = premises
            .iter()
            .map(|p| (p.kernel.clone(), p.spelling.clone()))
            .collect::<Vec<_>>();
        if pairs
            .iter()
            .any(|(k, _)| !search_input.facts().listed_premise_available(k, &[], false))
        {
            return Ok(None);
        }
        let kernels = pairs.iter().map(|(k, _)| k.clone()).collect::<Vec<_>>();
        let retained = signed_intervals::has_retained_read_source(surface_goal);
        let add_sub = retained && signed_intervals::is_int32_add_sub_obligation(goal);
        if add_sub
            && let Some(closed) =
                attempt::candidate_outcome(Self::try_int32_add_sub_using(search_input, premises))?
                    .flatten()
        {
            return Ok(Some(closed));
        }
        if retained {
            for source in &kernels {
                if let Some(closed) = Self::try_native_integer_bound(search_input, source)?
                    && closed.is_complete()
                {
                    return Ok(Some(closed));
                }
            }
            if kernels.contains(goal) || crate::surface::planning::solve::computes_with_known(goal)
            {
                return search_input
                    .driver()
                    .apply_step(ProofStep::CloseByFact)
                    .map(Some);
            }
        }
        if let Some(closed) = Self::try_interval_fact_using(search_input, premises)? {
            return Ok(Some(closed));
        }
        let Some(plan) =
            plan_arithmetic(ArithmeticEngine::SignedInt32WithWeakening, goal, &kernels)
                .and_then(ArithmeticPlan::signed_int32)
        else {
            return Ok(None);
        };
        Self::apply_signed_interval_composition(search_input, &plan, &pairs, surface_goal)
    }

    /// Construct ordinary proofs of the selected Integer composition plan.
    /// Unsupported rule families retain their existing arithmetic routes.
    pub(in crate::surface::proof) fn try_integer_composition_using(
        search_input: &Proof<'a>,
        premises: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_integer_composition_using");
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(surface_goal)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        if integer_affine_claim(goal).is_none() {
            return Ok(None);
        }
        let mut pairs = Vec::with_capacity(premises.len());
        for CitedPremise {
            kernel,
            spelling: surface,
        } in premises
        {
            let kernel = kernel.clone();
            // A declined route leaves the original tactic's diagnostic and
            // native definedness/observation handling authoritative.
            if !search_input
                .facts()
                .listed_premise_available(&kernel, &[], false)
            {
                #[cfg(test)]
                integer_composition::note_refusal(format!(
                    "unavailable Integer source: {surface:?} => {kernel:?}"
                ));
                return Ok(None);
            }
            if integer_affine_claim(&kernel).is_none()
                && crate::kernel::proof::integer_arithmetic::integer_disequality_claims(&kernel)
                    .is_empty()
            {
                // All written citations were checked for availability above.
                // Other selected fragments can accompany the scalar bounds;
                // they do not prevent an Integer plan from using those bounds.
                continue;
            }
            pairs.push((kernel, surface.clone()));
        }
        let kernels = pairs
            .iter()
            .map(|(kernel, _)| kernel.clone())
            .collect::<Vec<_>>();
        for engine in [
            ArithmeticEngine::IntegerAffine,
            ArithmeticEngine::IntegerRefutation,
        ] {
            let Some(plan) =
                plan_arithmetic(engine, goal, &kernels).and_then(ArithmeticPlan::integer_affine)
            else {
                continue;
            };
            let candidate =
                Self::apply_integer_composition(search_input, &plan, &pairs, surface_goal, &[]);
            #[cfg(test)]
            if let Err(error) = &candidate {
                integer_composition::note_refusal(format!(
                    "construction error: {}",
                    error.raw_summary()
                ));
            }
            if let Some(closed) = attempt::candidate_outcome(candidate)?.flatten() {
                return Ok(Some(closed));
            }
        }
        let observed = observed_native_surface_comparison(goal, surface_goal);
        if matches!(
            goal.written_integer_comparison().as_ref(),
            Some((crate::kernel::IntegerComparisonOperator::Equal, _, true))
        ) && specialized::needs_distribution(&observed)
        {
            let plan = SpecializedCompositionPlan {
                premises: Vec::new(),
                nodes: vec![SpecialArithmeticNode::IntegerPolynomialIdentity {
                    bounds: Vec::new(),
                    result: observed,
                }],
                conclusion: 0,
            };
            return Ok(
                attempt::candidate_outcome(Self::apply_specialized_composition(
                    search_input,
                    &plan,
                ))?
                .flatten(),
            );
        }
        Ok(None)
    }

    /// The fact `lower <u upper` as a proof that has it in that spelling,
    /// with the fact's surface and its two operands. The fact may be held
    /// as `upper >u lower`; it is then first restated the other way round by
    /// Integer arithmetic. Both lookups are exact: no fact is scanned.
    fn try_unsigned_strict_fact(
        search_input: &Proof<'a>,
        lower: MachineOperandView<'_>,
        upper: MachineOperandView<'_>,
        surface_fact: &dyn Fn(&Proposition) -> Option<SyntaxProposition>,
    ) -> Option<(Proof<'a>, CitedPremise, SyntaxTerm, SyntaxTerm)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_unsigned_strict_fact");
        let less = Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt32,
                CompareRelation::LessThan,
                [lower, upper],
            ),
            true,
        );
        if let Some(surface) = surface_fact(&less) {
            let (lower, upper) = surface_strict_parts(&surface)?;
            return Some((
                search_input.clone(),
                CitedPremise {
                    kernel: less,
                    spelling: surface,
                },
                lower,
                upper,
            ));
        }
        let greater = Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt32,
                CompareRelation::GreaterThan,
                [upper, lower],
            ),
            true,
        );
        let surface = surface_fact(&greater)?;
        let (lower, upper) = surface_strict_parts(&surface)?;
        let reversed = SyntaxProposition::Comparison {
            left: lower.clone(),
            operator: ComparisonOperator::LessThan,
            right: upper.clone(),
        };
        let (proof, fact) = search_input
            .driver()
            .have_by_integer_arithmetic(
                CitedPremise {
                    kernel: less,
                    spelling: reversed,
                },
                &[CitedPremise {
                    kernel: greater,
                    spelling: surface,
                }],
            )
            .ok()?;
        Some((proof, fact, lower, upper))
    }

    fn try_direct_logical_leaf(
        input: &Proof<'a>,
        budget: &mut attempt::AttemptBudget,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_logical_leaf");
        let mut candidates = direct_logical_candidates(input.goal()).into_iter();
        if let Some(closed) = attempt::try_steps(input, budget, candidates.by_ref().take(1))? {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            attempt::candidate_outcome(Self::try_intrinsic_sum_bound(input))?.flatten()
        {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            attempt::candidate_outcome(Self::try_conditional_bound_using(input, &[]))?.flatten()
        {
            return Ok(Some(closed));
        }
        if let Some(proof) = Self::try_linked_pointer_viewability(input)? {
            return Ok(Some(proof));
        }
        // A preservation certificate needs the syntax of the indexed cell.
        // Decide whether the goal even compares reads before asking for it.
        if let Some(goal) = input.goal()
            && crate::kernel::proof::preservation::compares_observations(goal)
            && input.premise_fixed_state_view().is_some()
            && goal_comparison_reads(input).is_none_or(|reads| reads.iter().any(Option::is_some))
            && let Some(target) = input.structural_proposition_candidate(goal)
            && let Some(proof) = Self::try_indexed_read_preservation(
                input,
                &target,
                MAX_TRANSPORT_SOURCE_POINTS,
                false,
            )?
        {
            return Ok(Some(proof));
        }
        // Delay even reading the bounds until the cheap closers declined.
        attempt::try_steps(
            input,
            budget,
            candidates.filter(|step| {
                !matches!(step, ProofStep::Enumerate)
                    || input
                        .goal()
                        .is_none_or(crate::kernel::automatic_enumeration_fits)
            }),
        )
    }

    /// A small shared search combinator for structural proposition closure.
    /// Every candidate is accepted only through `apply_step`; `intro` is the
    /// binder move; disjunctions open a `have` for a smaller disjunct.
    ///
    /// A miss is `Ok(None)` and leaves `self` the unchanged authority. An
    /// error is a tooling failure such as an exceeded deadline; it must abort
    /// the enclosing search rather than read as one more rejection.
    pub(in crate::surface::proof) fn try_direct_logical_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_logical_closure");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return attempt::candidate_outcome(
                search_input.driver().apply_step(ProofStep::CloseByFact),
            );
        }
        let mut scope = attempt::search_scope("direct logical closure");
        let mut budget = attempt::AttemptBudget::unbounded();
        let mut proof = search_input.clone();
        let mut openings = Vec::new();
        let mut closed = 'close: loop {
            if let Some(closed) = Self::try_direct_logical_leaf(&proof, &mut budget)? {
                break 'close closed;
            }
            // A disjunct that closes directly needs no search through the
            // other side's connected facts. Retain its ordinary `have` proof
            // and inject it with `close()`, just as the general structural
            // search does. Recursion only visits smaller goal disjuncts; a
            // miss never invokes general solve.
            if let Some(Proposition::Or(left, right)) = proof.goal() {
                for disjunct in [left, right] {
                    let Some(spelling) = proof.structural_proposition_candidate(disjunct) else {
                        continue;
                    };
                    let Some(disjunct_scope) = attempt::candidate_outcome(
                        proof
                            .driver()
                            .open_have_kernel(disjunct.as_ref().clone(), spelling),
                    )?
                    else {
                        continue;
                    };
                    let Some(closed) = disjunct_scope.driver().try_direct_logical_closure()? else {
                        continue;
                    };
                    let Some(joined) = attempt::candidate_outcome(closed.join())? else {
                        continue;
                    };
                    if let Some(closed) = attempt::candidate_outcome(
                        joined.driver().apply_step(ProofStep::CloseByFact),
                    )? {
                        break 'close closed;
                    }
                }
            }
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_discharged_consequent_closure(&(proof))?
            {
                break 'close closed;
            }
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_quantified_conjunct_projection_closure(
                    &(proof),
                )?
            {
                break 'close closed;
            }
            // The kernel introduces only these outer connectives. An
            // atomic goal cannot take this step; constructing its rejection
            // would also capture an unused memory-history diagnostic.
            if !matches!(
                proof.goal(),
                Some(Proposition::Implies(..) | Proposition::ForAll { .. })
            ) {
                return Ok(None);
            }
            // An antecedent that context-free normalization refutes, such as
            // `to_integer(i) == to_integer(i) + 1`, closes the implication
            // once introduced and its negation has been proved.
            let refuted = match proof.goal() {
                Some(Proposition::Implies(antecedent, _)) if normalization_refutes(antecedent) => {
                    proof
                        .structural_proposition_candidate(antecedent)
                        .map(|spelling| CitedPremise {
                            kernel: antecedent.as_ref().clone(),
                            spelling,
                        })
                }
                _ => None,
            };
            match attempt::candidate_outcome(proof.driver().apply_step(ProofStep::Intro))? {
                Some(introduced) => {
                    openings.push((proof, introduced.clone()));
                    proof = introduced;
                }
                None => return Ok(None),
            }
            if let Some(antecedent) = refuted
                && let Some(closed) =
                    attempt::candidate_outcome(Self::close_refuted_fact(&proof, &antecedent))?
            {
                break 'close closed;
            }
        };
        for (parent, introduced) in openings.into_iter().rev() {
            closed = parent.finish_generated_intro(&introduced, closed)?;
        }
        scope.succeed();
        Ok(Some(closed))
    }

    /// Modus ponens as a direct logical step: the goal is the consequent of
    /// an available implication (or chain) whose antecedents are exactly
    /// available, such as a call guarantee `left_result == 0 implies X`
    /// inside the branch whose path condition is `left_result == 0`. The
    /// consequent index selects the source implication. For an order
    /// comparison, search also tries its mirrored spelling with one additional
    /// probe. Expansion prints a `have` with explicit fact application and
    /// closes the goal with `close()`.
    pub(in crate::surface::proof) fn try_discharged_consequent_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_discharged_consequent_closure");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        // Select the consequent by its checked identity. Only a successful
        // lookup needs a spelling for the explicit extraction.
        if search_input
            .facts()
            .contains_discharged_implication_consequent(goal)
        {
            let Some(surface) = search_input.goal_spelling() else {
                return Ok(None);
            };
            return Ok(attempt::candidate_outcome(Self::publish_selected_fact(
                search_input,
                &CitedPremise {
                    kernel: goal.clone(),
                    spelling: surface,
                },
            ))?
            .filter(Proof::focused_discharged));
        }
        if let Some(mirrored) = mirrored_order_goal(goal)
            && search_input
                .facts()
                .contains_discharged_implication_consequent(&mirrored)
            && let Some(surface) = search_input.structural_proposition_candidate(&mirrored)
            && let Some(extracted) = attempt::candidate_outcome(Self::publish_selected_fact(
                search_input,
                &CitedPremise {
                    kernel: mirrored,
                    spelling: surface,
                },
            ))?
        {
            if extracted.focused_discharged() {
                return Ok(Some(extracted));
            }
            return Ok(attempt::candidate_outcome(
                extracted.driver().apply_step(ProofStep::CloseByFact),
            )?
            .filter(Proof::focused_discharged));
        }
        Self::try_discharged_consequent_conjunct_closure(search_input, goal)
    }

    /// A goal that is one conjunct of a discharged implication's
    /// consequent, `c` from `a` and `a implies (b and c)`: apply the
    /// implication to publish the whole consequent, spelled as the implication fact is written, and
    /// then the goal, now a proper conjunct of an available fact. The
    /// implication is selected by one probe of the conjunct index
    /// (`PureFactStore::discharged_implication_containing`); both steps are
    /// checked as written, and expansion prints them.
    pub(in crate::surface::proof) fn try_discharged_consequent_conjunct_closure(
        search_input: &Proof<'a>,
        goal: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_discharged_consequent_conjunct_closure");
        let Some((fact, whole)) = search_input.facts().discharged_implication_containing(goal)
        else {
            return Ok(None);
        };
        let Some(mut spelled) = search_input.spelled_goal_for_search(&fact) else {
            return Ok(None);
        };
        // A fact recorded at a state is spelled `at(selector, ...)`; its
        // consequent is read at the same state.
        let selector = match spelled {
            SyntaxProposition::At {
                selector,
                proposition,
            } => {
                spelled = *proposition;
                Some(selector)
            }
            _ => None,
        };
        let mut kernel = &fact;
        while let Proposition::Implies(_, consequent) = kernel {
            let SyntaxProposition::Implies(_, rest) = spelled else {
                return Ok(None);
            };
            spelled = *rest;
            kernel = consequent;
            if kernel == &whole {
                break;
            }
        }
        let spelled = match selector {
            Some(selector) => SyntaxProposition::At {
                selector,
                proposition: Box::new(spelled),
            },
            None => spelled,
        };
        let Some(extracted) = attempt::candidate_outcome(Self::publish_selected_fact(
            search_input,
            &CitedPremise {
                kernel: whole,
                spelling: spelled,
            },
        ))?
        else {
            return Ok(None);
        };
        if extracted.is_complete() || extracted.focused_discharged() {
            return Ok(Some(extracted));
        }
        let Some(surface) = search_input.goal_spelling() else {
            return Ok(None);
        };
        Ok(attempt::candidate_outcome(Self::publish_selected_fact(
            &extracted,
            &CitedPremise {
                kernel: goal.clone(),
                spelling: surface,
            },
        ))?
        .filter(Proof::focused_discharged))
    }

    /// Weakening a guarded universal by dropping conjuncts of its conclusion:
    /// the goal `forall k { G implies A }` follows from an available
    /// `forall k { G implies A and B }` with the same binder and guards.
    /// The source is selected by one probe of the indexed conjunct
    /// projections (`PureFactStore::quantified_conjunct_projection_source`), so
    /// a universal goal no such fact concludes costs one lookup and no
    /// unrelated fact is visited. The proof is the explicit sequence
    /// `intro()` for the binder and each guard, `instantiate(F, k)` at the
    /// introduced binder, and `close()`; each step is checked as written
    /// and expansion prints it.
    pub(in crate::surface::proof) fn try_quantified_conjunct_projection_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_quantified_conjunct_projection_closure");
        let Some(goal @ Proposition::ForAll { body, .. }) = search_input.goal() else {
            return Ok(None);
        };
        let Some(source) = search_input
            .facts()
            .quantified_conjunct_projection_source(goal)
        else {
            return Ok(None);
        };
        let goal_spelling = search_input.goal_spelling();
        let binder = match goal_spelling.as_ref() {
            Some(SyntaxProposition::ForAll { name, .. }) => name.clone(),
            Some(SyntaxProposition::RangeAll { item, .. }) => item.clone(),
            _ => return Ok(None),
        };
        let source = source.clone();
        let mut guards = 0usize;
        let mut conclusion = body.as_ref();
        while let Proposition::Implies(_, consequent) = conclusion {
            guards += 1;
            conclusion = consequent;
        }
        let Some(quantified) = crate::surface::proof::ProofSearch::resolve_solve_premises(
            search_input,
            std::slice::from_ref(&source),
            &[],
        )
        .and_then(|pairs| pairs.into_iter().next())
        .map(|(_, surface)| surface) else {
            return Ok(None);
        };
        let mut scope = attempt::search_scope("quantified conjunct projection");
        let Some(introduced) =
            attempt::candidate_outcome(search_input.driver().apply_step(ProofStep::Intro))?
        else {
            return Ok(None);
        };
        let steps = std::iter::repeat_n(ProofStep::Intro, guards).chain([ProofStep::Instantiate {
            quantified,
            arguments: vec![SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                binder.into(),
            ))],
        }]);
        let mut proof = introduced.clone();
        let mut openings = Vec::new();
        for (index, step) in steps.enumerate() {
            let Some(next) = attempt::candidate_outcome(proof.driver().apply_step(step))? else {
                return Ok(None);
            };
            if index < guards {
                openings.push((proof, next.clone()));
            }
            proof = next;
        }
        if !proof.focused_discharged() {
            let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
            else {
                return Ok(None);
            };
            proof = closed;
        }
        if !proof.focused_discharged() {
            return Ok(None);
        }
        for (parent, opening) in openings.into_iter().rev() {
            proof = parent.finish_generated_intro(&opening, proof)?;
        }
        let proof = search_input.finish_generated_intro(&introduced, proof)?;
        scope.succeed();
        Ok(Some(proof))
    }

    /// Extends [`Self::try_direct_logical_closure`] through the goal's
    /// logical structure: a conjunction the direct candidates miss is split
    /// with the checked `both` operation and each conjunct is closed by this
    /// same closer, and `intro` may expose a conjunction to split. Only
    /// direct logical candidates close a leaf, so the search never selects
    /// premises, rewrites the goal, or instantiates ambient facts.
    ///
    /// Every move strictly removes one outer connective of the focused goal
    /// (`both` splits one conjunction, `intro` removes one binder), so the
    /// number of attempted candidates is linear in the goal's size. A miss
    /// anywhere declines the whole candidate and leaves `self` unchanged; a
    /// success is the explicit `both`/`intro`/direct-step sequence that
    /// expansion prints.
    pub(in crate::surface::proof) fn try_direct_structural_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_structural_closure");
        let mut scope = attempt::search_scope("direct structural closure");
        let result = crate::surface::proof::ProofSearch::try_direct_structural_closure_inner(
            search_input,
            &mut |_| Ok(None),
        )?;
        if result.is_some() {
            scope.succeed();
        }
        Ok(result)
    }

    /// A conjunction under implications or universals, every leaf of which
    /// the direct candidates close, is closed before any premise-selecting,
    /// rewriting, or instantiating strategy runs over the whole goal. Those
    /// strategies scale with the ambient facts rather than with the goal,
    /// and the implication closure that would eventually introduce the
    /// binders first searches for a refutation of each antecedent. A bare
    /// conjunction needs no such pass: it is split before those strategies
    /// run, and each conjunct is offered to the direct candidates first.
    pub(in crate::surface::proof) fn try_direct_structural_closure_under_binders(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_structural_closure_under_binders");
        if !conjunction_under_binders(search_input.goal()) {
            return Ok(None);
        }
        crate::instrumentation::measure_operation(
            "surface",
            "solve closure",
            "solve closure: direct structural",
            || crate::surface::proof::ProofSearch::try_direct_structural_closure(search_input),
        )
    }

    /// [`Self::try_direct_structural_closure`] with one more closer at a
    /// universal node the direct candidates miss: `quantified` is offered
    /// the universal whole before `intro` descends into it. The walk is
    /// otherwise the same goal-sized descent, so the extra work is one
    /// `quantified` attempt per universal node of the goal.
    pub(in crate::surface::proof) fn try_direct_structural_closure_with_quantified(
        search_input: &Proof<'a>,
        quantified: &mut dyn FnMut(&Proof<'a>) -> Result<Option<Proof<'a>>, ClickError>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_structural_closure_with_quantified");
        let mut scope = attempt::search_scope("direct structural closure");
        let result = crate::surface::proof::ProofSearch::try_direct_structural_closure_inner(
            search_input,
            quantified,
        )?;
        if result.is_some() {
            scope.succeed();
        }
        Ok(result)
    }

    pub(in crate::surface::proof) fn try_direct_structural_closure_inner(
        search_input: &Proof<'a>,
        quantified: &mut dyn FnMut(&Proof<'a>) -> Result<Option<Proof<'a>>, ClickError>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_structural_closure_inner");
        crate::surface::proof::ProofSearch::try_direct_structural_closure_inner_impl(
            search_input,
            quantified,
        )
        .map_err(|error| search_input.attach_step_diagnostic(error))
    }

    pub(in crate::surface::proof) fn try_direct_structural_closure_inner_impl(
        search_input: &Proof<'a>,
        quantified: &mut dyn FnMut(&Proof<'a>) -> Result<Option<Proof<'a>>, ClickError>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_structural_closure_inner_impl");
        check_verification_deadline()?;
        let mut budget = attempt::AttemptBudget::unbounded();
        if let Some(closed) = Self::try_direct_logical_leaf(search_input, &mut budget)? {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_discharged_consequent_closure(search_input)?
        {
            return Ok(Some(closed));
        }
        if let Some(leaves) = search_input.wide_conjunction_leaves() {
            let mut proof = search_input.clone();
            for (leaf, surface) in leaves {
                let scope = proof.driver().open_have_kernel(leaf.clone(), surface)?;
                let Some(closed) = (scope)
                    .driver()
                    .try_direct_structural_closure_with_quantified(quantified)?
                else {
                    return Ok(None);
                };
                proof = closed.join()?;
            }
            return attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact));
        }
        if search_input.has_conjunctive_goal() {
            let Some((split_proof, split, ids)) =
                attempt::candidate_outcome(search_input.split_focused_both())?
            else {
                return Ok(None);
            };
            let marker = split_proof.conjunction_checkpoint(ids)?;
            let Some(left) =
                crate::surface::proof::ProofSearch::try_direct_structural_closure_inner(
                    &(split_proof.focus_branch(ids[0])?),
                    quantified,
                )?
            else {
                return Ok(None);
            };
            let Some(right) =
                crate::surface::proof::ProofSearch::try_direct_structural_closure_inner(
                    &(left.focus_branch(ids[1])?),
                    quantified,
                )?
            else {
                return Ok(None);
            };
            return attempt::candidate_outcome(right.join_focused_both(&marker, split, ids));
        }
        if matches!(search_input.goal(), Some(Proposition::ForAll { .. }))
            && let Some(closed) = quantified(search_input)?
        {
            return Ok(Some(closed));
        }
        if matches!(search_input.goal(), Some(Proposition::Implies(_, _))) {
            let mut frontier = search_input.clone();
            let mut openings = Vec::new();
            while matches!(frontier.goal(), Some(Proposition::Implies(_, _))) {
                let Some(introduced) =
                    attempt::candidate_outcome(frontier.driver().apply_step(ProofStep::Intro))?
                else {
                    return Ok(None);
                };
                openings.push((frontier, introduced.clone()));
                frontier = introduced;
            }
            let Some(mut closed) =
                Self::try_direct_structural_closure_inner(&frontier, quantified)?
            else {
                return Ok(None);
            };
            for (parent, introduced) in openings.into_iter().rev() {
                closed = parent.finish_generated_intro(&introduced, closed)?;
            }
            return Ok(Some(closed));
        }
        match attempt::candidate_outcome(search_input.driver().apply_step(ProofStep::Intro))? {
            Some(introduced) => {
                let closed =
                    crate::surface::proof::ProofSearch::try_direct_structural_closure_inner(
                        &introduced,
                        quantified,
                    )?;
                closed
                    .map(|closed| search_input.finish_generated_intro(&introduced, closed))
                    .transpose()
            }
            None => Ok(None),
        }
    }

    /// Searches the currently migrated `close()` vocabulary against this proof.
    ///
    /// Direct logical closers remain the cheap first choice. For a pure or
    /// fixed-state signed-order/equality derivation, the kernel-selected edge path
    /// is translated into a candidate made only of checked theorem
    /// applications, rewrites, and nested `have` scopes. The candidate
    /// advances this same `Proof`; no semantic result is produced before
    /// those proof steps have been accepted.
    pub(in crate::surface::proof) fn try_solve_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure");
        Self::try_solve_closure_from(search_input, false)
    }

    pub(in crate::surface::proof) fn try_solve_closure_after_logical_miss(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_after_logical_miss");
        Self::try_solve_closure_from(search_input, true)
    }

    fn try_solve_closure_from(
        search_input: &Proof<'a>,
        direct_logical_missed: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_from");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return Err(search_input.step_error(
                "checked-only verification forbids close(); write its proof steps explicitly",
            ));
        }
        // solve reaches the same failing frame question through several of
        // its strategies and candidates; one closure attempt answers each
        // exact failed question once (`with_closure_failure_memo`).
        crate::surface::proof::planned_steps::within_search(|| {
            crate::kernel::search::proposition_search::with_solve_atomic_reduction_cache(|| {
                crate::kernel::with_closure_failure_memo(|| {
                    Self::try_solve_closure_strategies(search_input, direct_logical_missed)
                })
            })
        })
        .map_err(|error| {
            crate::surface::proof::planned_steps::classify_escaped(
                search_input.attach_search_stop_diagnostic(error),
            )
        })
    }

    /// Close a mathematical `Integer` bound goal with selected-premise arithmetic behind
    /// `close()`: refute the goal's negation from the facts connected to it and
    /// apply the resulting certificate as one ordinary checked step. Any
    /// miss leaves the proof unchanged.
    /// `close()` on an arithmetic goal: `arithmetic` from premises it selects
    /// itself, the facts connected to the goal and the type ranges of the
    /// machine values they observe, then the same with a machine order or
    /// equality carried to `Integer`, an equality proved from its two
    /// bounds, and `defined(a + b)` proved from the bounds of the exact
    /// result. Each returns at once on a goal it does not apply to.
    /// A subgoal of the arithmetic below, such as one bound of an equality
    /// or the definedness of an operand: a direct logical closure, else
    /// the same arithmetic, else the rest of `close()` with no arithmetic of
    /// its own, so a subgoal does not open subgoals again.
    pub(in crate::surface::proof) fn try_arithmetic_fact_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_arithmetic_fact_closure");
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_direct_logical_closure(search_input)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_arithmetic_with_selected_premises(search_input)?
        {
            return Ok(Some(closed));
        }
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ArithmeticSubgoal) else {
            return Ok(None);
        };
        crate::surface::proof::ProofSearch::try_solve_closure(search_input)
    }

    /// Arithmetic subgoals do not recursively select the same premises.
    /// Connected rewrites only retry arithmetic when the original comparison
    /// has a scalar match operand: selecting its arm exposes new arithmetic.
    pub(in crate::surface::proof) fn try_arithmetic_with_selected_premises(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_arithmetic_with_selected_premises");
        if (SolveFallbackScope::active(SolveFallback::ConnectedFacts)
            && !SolveFallbackScope::active(SolveFallback::MatchArithmetic))
            || SolveFallbackScope::active(SolveFallback::ArithmeticSubgoal)
        {
            return Ok(None);
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_selected_arithmetic(search_input)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_machine_goal_through_integer(search_input)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_equality_by_bounds_early(search_input)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_disequality_by_selected_refutation(
                search_input,
            )?
        {
            return Ok(Some(closed));
        }
        crate::surface::proof::ProofSearch::try_definedness_by_bounds(search_input)
    }

    /// The arithmetic `close()` tries last, once every other strategy has
    /// missed: a 64-bit equality through its `Integer` reading, whose type
    /// is known only after the reading is proved, and a native comparison
    /// through its `Integer` reading.
    pub(in crate::surface::proof) fn try_late_arithmetic_with_selected_premises(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_late_arithmetic_with_selected_premises");
        if (SolveFallbackScope::active(SolveFallback::ConnectedFacts)
            && !SolveFallbackScope::active(SolveFallback::MatchArithmetic))
            || SolveFallbackScope::active(SolveFallback::ArithmeticSubgoal)
        {
            return Ok(None);
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_wide_equality_through_integer(search_input)?
        {
            return Ok(Some(closed));
        }
        crate::surface::proof::ProofSearch::try_native_goal_by_integer_reading(search_input)
    }

    /// A known different scalar value or a nonzero mathematical offset
    /// cannot satisfy this equality. Avoid spelling historical equalities
    /// and unfolding functions for that miss. An inconsistent context stays
    /// eligible for ordinary contradiction closure; this is not proof evidence.
    pub(in crate::surface::proof) fn scalar_offset_goal_is_refuted(
        search_input: &Proof<'a>,
    ) -> bool {
        #[cfg(test)]
        crate::kernel::search::record_discovery("scalar_offset_goal_is_refuted");
        let Some(goal @ Proposition::ConditionIs(_, wanted)) = search_input.goal() else {
            return false;
        };
        let assumptions = search_input.facts().assumptions();
        if let Some((Op::Equal, [left, right], _)) = &goal.written_integer_comparison() {
            if !*wanted {
                return false;
            }
            fn offset_base(
                term: &crate::kernel::SharedIntegerTerm,
            ) -> Option<crate::kernel::SharedIntegerTerm> {
                use crate::kernel::{IntegerNode, KernelIntegerOperator as Op};
                let nonzero = |delta: &crate::kernel::SharedIntegerTerm| {
                    delta.as_constant().is_some_and(|value| !value.is_zero())
                };
                match term.node() {
                    IntegerNode::Binary(Op::Add | Op::Subtract, base, delta) if nonzero(&delta) => {
                        Some(base)
                    }
                    IntegerNode::Binary(Op::Add, delta, base) if nonzero(&delta) => Some(base),
                    _ => None,
                }
            }
            let same_value =
                |left: &crate::kernel::SharedIntegerTerm,
                 right: &crate::kernel::SharedIntegerTerm| {
                    left == right
                        || search_input.facts().contains(&Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::Equal
                                .written(left.clone(), right.clone()),
                            true,
                        ))
                        || search_input.facts().contains(&Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::Equal
                                .written(right.clone(), left.clone()),
                            true,
                        ))
                };
            // Cancel ordinary Integer terms before asking about a single
            // remaining machine observation. A contract parameter pinned to
            // two cannot satisfy `to_integer(x) + 3 == to_integer(x) + to_integer(parameter)`.
            let affine_refuted = integer_affine_claim(goal).is_some_and(|claim| {
                if claim.terms.is_empty() {
                    return !claim.constant.is_zero();
                }
                let mut terms = claim.terms.iter();
                let Some((
                    crate::kernel::proof::integer_arithmetic::IntegerAffineAtom::Machine(machine),
                    coefficient,
                )) = terms.next()
                else {
                    return false;
                };
                if terms.next().is_some() || coefficient.abs() != BigInt::one() {
                    return false;
                }
                let required = -claim.constant / coefficient;
                let Some(constant) =
                    crate::kernel::MachineIntegerConstant::from_integer(machine.ty(), &required)
                else {
                    return true;
                };
                let literal = crate::kernel::KernelTerm::written_machine_literal(
                    machine.ty(),
                    constant.bits(),
                );
                assumptions.decide_boolean_operand(
                    StoredConditionTerm::machine_compare(
                        machine.ty(),
                        CompareRelation::Equal,
                        [
                            machine.operand_view(),
                            crate::kernel::MachineOperandView::Shared(&literal),
                        ],
                    )
                    .producer_view(),
                ) == Some(false)
            });
            let refuted = affine_refuted
                || incompatible_machine_offsets(left, right)
                || offset_base(right).is_some_and(|base| same_value(left, &base))
                || offset_base(left).is_some_and(|base| same_value(right, &base));
            if !refuted {
                return false;
            }
            let _scope = crate::kernel::assumptions::PureFactContextIdScope::enter(assumptions);
            return !assumptions.is_inconsistent();
        }
        let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [left, right],
            true,
        )) = goal.machine_comparison_operands()
        else {
            return false;
        };

        // Adding or subtracting a nonzero word has no fixed point,
        // including at unsigned wraparound. A retained equality names
        // the same base without spelling unrelated historical premises.
        fn offset_base(term: MachineOperandView<'_>) -> Option<MachineOperandView<'_>> {
            let (
                MachineIntegerType::Int32,
                MachineBinaryOp::Add | MachineBinaryOp::Subtract,
                [base, delta],
            ) = term.binary()?
            else {
                return None;
            };
            (delta.written_word32()? != 0).then_some(base)
        }
        let held_equality = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            search_input.facts().contains(&Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [left, right],
                ),
                true,
            ))
        };
        let same_value = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
            left.same_predicate_operand(right)
                || held_equality(left, right)
                || held_equality(right, left)
        };
        if offset_base(right).is_some_and(|base| same_value(left, base))
            || offset_base(left).is_some_and(|base| same_value(right, base))
        {
            return !assumptions.is_inconsistent();
        }
        false
    }

    pub(in crate::surface::proof) fn scalar_equality_goal_is_refuted(
        search_input: &Proof<'a>,
    ) -> bool {
        #[cfg(test)]
        crate::kernel::search::record_discovery("scalar_equality_goal_is_refuted");
        if crate::surface::proof::ProofSearch::scalar_offset_goal_is_refuted(search_input) {
            return true;
        }
        let Some(Proposition::ConditionIs(condition, wanted)) = search_input.goal() else {
            return false;
        };
        let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 | MachineIntegerType::Int64,
            CompareRelation::Equal,
            [left, right],
        )) = condition.producer_view().comparison()
        else {
            return false;
        };
        let assumptions = search_input.facts().assumptions();
        let literal = |term: MachineOperandView<'_>| {
            matches!(
                term.written_literal_bits(),
                Some((
                    crate::kernel::MachineIntegerType::Int32
                        | crate::kernel::MachineIntegerType::UInt32,
                    _
                )) | Some((crate::kernel::MachineIntegerType::Int64, _))
            )
        };
        // A closed comparison, which lowering retains, is false whatever the
        // facts: like the goal `false`, only a refutation of the context
        // proves it, which the strategies after this one search for.
        if !literal(left) && !literal(right)
            || crate::kernel::machine_integer::comparison::closed_condition_value(
                condition.operand_view(),
            )
            .is_some()
        {
            return false;
        }
        !assumptions.is_inconsistent()
            && assumptions
                .decide_boolean_operand(condition.producer_view())
                .is_some_and(|known| known != *wanted)
    }

    pub(in crate::surface::proof) fn try_selected_arithmetic(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_arithmetic");
        // Generated loop and execution obligations may have no written goal.
        // Prove their Integer spelling in an ordinary have, then use that
        // established fact to close the original obligation. Native carrier
        // representations need not be alpha-identical to their source reading.
        let goal_spelling = search_input.goal_spelling();
        if goal_spelling.as_ref().is_none()
            && let Some(goal) = search_input.goal()
            && integer_affine_claim(goal).is_some()
        {
            let reading = crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(goal)
                .into_iter()
                .next();
            let Some(surface) =
                ArithmeticOperands::new(search_input).comparison(reading.as_ref().unwrap_or(goal))
            else {
                return Ok(None);
            };
            let Some(scope) = attempt::candidate_outcome(
                search_input
                    .driver()
                    .open_have_kernel(reading.unwrap_or_else(|| goal.clone()), surface),
            )?
            else {
                return Ok(None);
            };
            if let Some(closed) =
                attempt::candidate_outcome(scope.driver().try_selected_arithmetic())?.flatten()
            {
                return attempt::candidate_outcome(
                    closed.join()?.driver().apply_step(ProofStep::CloseByFact),
                );
            }
            return Ok(None);
        }
        crate::surface::proof::ProofSearch::selected_arithmetic(search_input, true, &[])
    }

    /// Close a native comparison of exact observations, such as `a < 100`
    /// for an `int`, by proving its Integer reading `to_integer(a) < 100`
    /// with selected-premise arithmetic. The Integer fact files its native comparison, so
    /// the goal is then an available fact.
    pub(in crate::surface::proof) fn try_native_goal_by_integer_reading(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_native_goal_by_integer_reading");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        // A plain 32-bit equality reads as an Integer equality, which
        // simplex proves only from its two bounds; its Integer spelling would
        // be filed as the same native goal.
        if matches!(
            goal.machine_comparison_kind(),
            Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                CompareRelation::Equal,
                true,
            ))
        ) {
            return crate::surface::proof::ProofSearch::equality_by_bounds(search_input, true);
        }
        let readings =
            crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
                goal,
            );
        if readings.is_empty() {
            return Ok(None);
        }
        let mut operands = ArithmeticOperands::new(search_input);
        for reading in readings {
            let Some(spelled) = operands.comparison(&reading) else {
                continue;
            };
            let Ok(scope) = search_input.driver().open_have_kernel(reading, spelled) else {
                continue;
            };
            let Some(closed) = (scope).driver().try_selected_arithmetic()? else {
                continue;
            };
            let Ok(proof) = closed.join() else {
                continue;
            };
            if let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    /// An operation identity has a direct certificate from its ordinary
    /// domain. Try it in the written read names before exploring a stored-
    /// value comparison form, whose inner operations may have older names.
    pub(in crate::surface::proof) fn try_direct_operation_identity(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_operation_identity");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        fn integer_equation(
            proposition: &Proposition,
        ) -> Option<[crate::kernel::SharedIntegerTerm; 2]> {
            let (crate::kernel::IntegerComparisonOperator::Equal, operands, true) =
                proposition.written_integer_comparison()?
            else {
                return None;
            };
            Some(operands)
        }
        let Some([c, d]) = integer_equation(goal) else {
            return Ok(None);
        };
        let direct = operation_identities(machine_observations(goal, &[]));
        let equivalent = |identity: &Proposition| {
            let Some([a, b]) = integer_equation(identity) else {
                return false;
            };
            let same = |left: &crate::kernel::SharedIntegerTerm,
                        right: &crate::kernel::SharedIntegerTerm| {
                left == right
                    || search_input.facts().assumptions().decide_boolean_operand(
                        crate::kernel::IntegerComparisonOperator::Equal
                            .written(left.clone(), right.clone())
                            .operand_view(),
                    ) == Some(true)
            };
            (same(&a, &c) && same(&b, &d)) || (same(&a, &d) && same(&b, &c))
        };
        if !direct.iter().any(|(_, _, identity)| equivalent(identity)) {
            return Ok(None);
        }
        let identities = direct.iter().collect::<Vec<_>>();
        if let Ok(ProvedIdentities { proof, .. }) =
            crate::surface::proof::ProofSearch::prove_operation_identities(
                search_input,
                &identities,
                None,
            )?
        {
            return attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact));
        }
        Ok(None)
    }

    /// Refute the goal's negation from the connected facts, then from them
    /// and the type ranges of their machine observations, then, when
    /// `identities`, also from in-range machine `+` and `-` identities.
    ///
    /// `spelled` gives the source spelling of facts the caller just
    /// established, which a cited premise uses before its resolved one.
    pub(in crate::surface::proof) fn selected_arithmetic(
        search_input: &Proof<'a>,
        identities: bool,
        spelled: &[(Proposition, SyntaxProposition)],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("selected_arithmetic");
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(surface_goal)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        // A native goal is refuted as its Integer reading, so the certificate
        // spells it observed: `r <= 5` as `to_integer(r) <= 5`.
        let observed_goal = observed_native_surface_comparison(goal, surface_goal);
        let surface_goal = &observed_goal;
        if identities
            && let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_operation_identity(search_input)?
        {
            return Ok(Some(closed));
        }
        if crate::kernel::proof::integer_arithmetic::integer_affine_claim(goal).is_none() {
            return Ok(None);
        }
        let Some(candidates) =
            crate::kernel::search::proposition_search::arithmetic_connected_premises(
                search_input.facts().assumptions(),
                goal,
            )
        else {
            return Ok(None);
        };
        check_verification_deadline()?;
        let plan = |premises: &[Proposition],
                    ranges: &[crate::kernel::SharedMachineIntegerTerm]| {
            crate::instrumentation::measure_operation(
                "surface",
                "solve arithmetic",
                "solve arithmetic: integer refutation",
                || refute_integer_goal(goal, premises, ranges),
            )
        };
        // Native comparisons read as Integer comparisons, and machine type
        // ranges, are added only when the Integer facts alone leave a
        // counterexample, so a proof that needs neither keeps its
        // certificate.
        // A native candidate reads as an Integer fact, so the first plan may
        // cite one with no source spelling (a derived low-word bound); the
        // extended search below then drops it and plans again.
        // The planner reads a native comparison as an Integer one, but it
        // cites native facts only through their Integer readings,
        // which it spells by the native fact's own written operands; the
        // native candidates themselves stay out.
        let native = |premise: &Proposition| {
            !crate::kernel::machine_integer::comparison::integer_observations_of_native_comparison(
                premise,
            )
            .is_empty()
        };
        // The first plan reads only the native facts that observe a value
        // the goal does; the extended search below reads the rest.
        let generated_scalar_goal = !matches!(
            surface_comparison_with_anchored_operands(surface_goal),
            SyntaxProposition::Comparison { .. }
        );
        let goal_values =
            crate::kernel::proof::integer_arithmetic::integer_affine_machine_values(goal)
                .into_iter()
                .map(|value| value.id())
                .collect::<std::collections::HashSet<_>>();
        let observes_goal = |premise: &Proposition| {
            crate::kernel::proof::integer_arithmetic::integer_affine_machine_values(premise)
                .iter()
                .any(|value| goal_values.contains(&value.id()))
        };
        let near = candidates
            .iter()
            .filter(|premise| generated_scalar_goal || !native(premise) || observes_goal(premise))
            .cloned()
            .collect::<Vec<_>>();
        let (mut integer_candidates, near_sources) = with_native_comparisons_as_integer(&near);
        integer_candidates.retain(|premise| !native(premise));

        let spellings = SpellingCache::default();
        // Prefer a direct composition before introducing a negated goal.
        // Refutation remains the fallback for strictness, ranges, and the
        // other rules outside the ordinary composition fragment.
        // Refutation proves only `<=` goals, so an Integer equality, such as
        // a 128-bit `a == b` from `a <= b` and `b <= a`, is composed directly
        // from its two bounds or not at all.
        let equality_goal = crate::kernel::proof::integer_arithmetic::integer_affine_claim(goal)
            .is_some_and(|claim| {
                claim.relation
                    == crate::kernel::proof::integer_arithmetic::IntegerAffineRelation::Equal
            });
        if (generated_scalar_goal
            || equality_goal
            || (goal_values.is_empty()
                && integer_composition::is_non_strict_integer_comparison(goal)
                && candidates
                    .iter()
                    .all(integer_composition::is_non_strict_integer_comparison)))
            && let Some(direct) =
                plan_arithmetic(ArithmeticEngine::IntegerAffine, goal, &integer_candidates)
                    .and_then(ArithmeticPlan::integer_affine)
            && let Spelling::Spelled(pairs, _) = search_input.spell_refutation(
                &direct,
                &integer_candidates,
                &candidates,
                &near_sources,
                spelled,
                &spellings,
            )
            && let Some(proof) = attempt::candidate_outcome(Self::apply_integer_composition(
                search_input,
                &direct,
                &pairs,
                surface_goal,
                &[],
            ))?
            .flatten()
        {
            return Ok(Some(proof));
        }
        let first = match plan(&integer_candidates, &[]) {
            IntegerRefutation::Proved {
                certificate,
                premises,
            } => match search_input.spell_refutation(
                &certificate,
                &premises,
                &candidates,
                &near_sources,
                spelled,
                &spellings,
            ) {
                Spelling::Spelled(pairs, ranges) => Some((certificate, pairs, ranges)),
                Spelling::UnspelledReading(_) => None,
                _ => return Ok(None),
            },
            IntegerRefutation::Counterexample(_) => None,
            _ => return Ok(None),
        };
        let (certificate, pairs, ranges) = match first {
            Some(spelled) => spelled,
            None => {
                let (mut extended, extended_sources) =
                    with_native_comparisons_as_integer(&candidates);
                extended.retain(|premise| !native(premise));
                let mut ranges = machine_observations(goal, &extended);
                // A reading or a range with no source spelling cannot be
                // cited; drop it and plan again, a bounded number of times.
                let mut attempts = 0;
                loop {
                    match plan(&extended, &ranges) {
                        IntegerRefutation::Proved {
                            certificate,
                            premises,
                        } if !ranges.is_empty() || extended.len() > integer_candidates.len() => {
                            let outcome = search_input.spell_refutation(
                                &certificate,
                                &premises,
                                &candidates,
                                &extended_sources,
                                spelled,
                                &spellings,
                            );
                            match outcome {
                                Spelling::Spelled(pairs, spelled_ranges) => {
                                    break (certificate, pairs, spelled_ranges);
                                }
                                Spelling::UnspelledReading(reading) if attempts < 8 => {
                                    extended.retain(|premise| premise != &reading);
                                }
                                Spelling::UnspelledRange(value) if attempts < 8 => {
                                    let value = value.machine();
                                    ranges.retain(|range| value.as_ref() != Some(range));
                                }
                                Spelling::UnspelledBound => return Ok(None),
                                _ => return Ok(None),
                            }
                            attempts += 1;
                        }
                        IntegerRefutation::Counterexample(_) if identities => {
                            return crate::surface::proof::ProofSearch::try_operation_identity_closure(search_input,
                                goal,
                                &extended,
                            );
                        }
                        _ => return Ok(None),
                    }
                }
            }
        };
        if let Some(closed) = attempt::candidate_outcome(Self::apply_integer_composition(
            search_input,
            &certificate,
            &pairs,
            surface_goal,
            &ranges,
        ))?
        .flatten()
        {
            return Ok(Some(closed));
        }
        Ok(None)
    }

    /// Close the goal with in-range machine `+` and `-` identities. A
    /// refutation that may assume `to_integer(a op b) == to_integer(a) op
    /// to_integer(b)` for the operations among the facts' and goal's
    /// machine observations selects the identities it needs. Each is then
    /// proved: its two type-range bounds by selected-premise arithmetic, the identity by
    /// `integer_operation_identity`, and the goal by selected-premise arithmetic from the
    /// facts and identities. An operand's identity is proved before its
    /// operation's, so the bounds of `a + b + c` read the established
    /// `to_integer(a + b) == to_integer(a) + to_integer(b)`.
    pub(in crate::surface::proof) fn try_operation_identity_closure(
        search_input: &Proof<'a>,
        goal: &Proposition,
        candidates: &[Proposition],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_operation_identity_closure");
        let mut identities = operation_identities(machine_observations(goal, candidates));
        // Each miss removes an identity. The proof attempt itself spells
        // the selected operands and reports the identity it could not use.
        loop {
            if identities.is_empty() {
                return Ok(None);
            }
            check_verification_deadline()?;
            let mut assumed = candidates.to_vec();
            assumed.extend(identities.iter().map(|(_, _, identity)| identity.clone()));
            let ranges = machine_observations(goal, &assumed);
            let IntegerRefutation::Proved { premises, .. } =
                crate::instrumentation::measure_operation(
                    "surface",
                    "solve arithmetic",
                    "solve arithmetic: integer refutation with operation identities",
                    || refute_integer_goal(goal, &assumed, &ranges),
                )
            else {
                return Ok(None);
            };
            let used: Vec<_> = identities
                .iter()
                .filter(|(_, _, identity)| premises.contains(identity))
                .collect();
            if used.is_empty() {
                return Ok(None);
            }
            match crate::surface::proof::ProofSearch::prove_operation_identities(
                search_input,
                &used,
                None,
            )? {
                Ok(ProvedIdentities {
                    proof,
                    established,
                    left_out,
                }) => {
                    // Plan again without a cited product whose bounds missed,
                    // as for any identity that missed.
                    if !left_out.is_empty() {
                        identities.retain(|(_, _, identity)| !left_out.contains(identity));
                        continue;
                    }
                    return crate::surface::proof::ProofSearch::selected_arithmetic(
                        &(proof),
                        false,
                        &established,
                    );
                }
                Err(failed) => identities.retain(|(_, _, identity)| identity != &failed),
            }
        }
    }

    /// Prove each of `identities`, `to_integer(a op b) == to_integer(a) op
    /// to_integer(b)` or `to_integer((T)x) == to_integer(x)`. Spell only
    /// the selected operands. Prove the two bounds by arithmetic, then the identity
    /// by `close()` for written operators, retaining selected normalization for
    /// identities that require the read-over-write adapter. Each
    /// operand was found after its operation, so the reverse order proves
    /// the innermost identity first. Returns the identities proved, or the one
    /// that missed.
    pub(in crate::surface::proof) fn prove_operation_identities(
        search_input: &Proof<'a>,
        identities: &[&OperationIdentity],
        listed: Option<&[CitedPremise]>,
    ) -> Result<Result<ProvedIdentities<'a>, Proposition>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prove_operation_identities");
        use crate::kernel::{IntegerNode, IntegerTerm, KernelIntegerOperator};
        let mut proof = search_input.clone();
        let mut operands = ArithmeticOperands::new(search_input);
        let mut established: Vec<(Proposition, SyntaxProposition)> = Vec::new();
        let mut left_out = Vec::new();
        'identities: for (observed, value, failed) in identities.iter().rev().copied() {
            let Some(machine) = observed.machine() else {
                return Ok(Err(failed.clone()));
            };
            let node = value.node();
            let operation = match &node {
                IntegerNode::Binary(
                    operation @ (KernelIntegerOperator::Add
                    | KernelIntegerOperator::Subtract
                    | KernelIntegerOperator::Multiply),
                    left,
                    right,
                ) => Some((*operation, left, right)),
                _ => None,
            };
            // A product whose bounds miss is left out rather than failing the
            // others: before products were planned its identity was never
            // proved, and an identity over it still needs its own bounds.
            let product = matches!(operation, Some((KernelIntegerOperator::Multiply, left, right))
                if left.as_constant().is_none() && right.as_constant().is_none());
            let before_product = proof.clone();
            let conversion = crate::kernel::machine_integer::conversion::integer_conversion(
                &IntegerTerm::Machine(machine.clone()),
            )
            .is_some();
            let mut unsigned_sum = None;
            let (spelled_observed, spelled_value, signed_operation) = match (&node, operation) {
                _ if conversion => {
                    let (Some(observed), Some(value)) =
                        (operands.spelling(observed), operands.spelling(value))
                    else {
                        return Ok(Err(failed.clone()));
                    };
                    (observed, value, None)
                }
                (_, Some((operation, left, right))) => {
                    let (Some(spelled_left), Some(spelled_right)) =
                        (operands.spelling(left), operands.spelling(right))
                    else {
                        return Ok(Err(failed.clone()));
                    };
                    // Introduce each intermediate operation with a source expression
                    // built from its operands. A returned value may name only the
                    // outer operation; its inner operations still need explicit names.
                    let native = |source: &SyntaxTerm| SyntaxTerm::CUnary {
                        operand: Box::new(
                            integer_composition::observed_argument(source)
                                .unwrap_or_else(|| source.clone()),
                        ),
                        op: CUnaryOp::Cast(CastShape::new(
                            machine.ty().program_type(),
                            crate::kernel::IntegerCastMode::CConversion,
                        )),
                    };
                    if machine.ty() == MachineIntegerType::UInt64
                        && operation == KernelIntegerOperator::Add
                    {
                        unsigned_sum = Some(vec![native(&spelled_left), native(&spelled_right)]);
                    }
                    let written_operation = match operation {
                        KernelIntegerOperator::Subtract => SyntaxTerm::Subtract(
                            Box::new(native(&spelled_left)),
                            Box::new(native(&spelled_right)),
                        ),
                        KernelIntegerOperator::Multiply => SyntaxTerm::Multiply(
                            Box::new(native(&spelled_left)),
                            Box::new(native(&spelled_right)),
                        ),
                        _ => SyntaxTerm::Add(
                            Box::new(native(&spelled_left)),
                            Box::new(native(&spelled_right)),
                        ),
                    };
                    let written_operation = SyntaxTerm::Call {
                        name: "to_integer".into(),
                        arguments: vec![native(&written_operation)].into(),
                    };
                    // A stored result may have its own name. An intermediate
                    // operation without one is written from its typed operands.
                    let observed = operands.spelling(observed).unwrap_or_else(|| {
                        operands.raised.insert(
                            observed.id(),
                            Operand {
                                term: observed.clone(),
                                surface: written_operation.clone(),
                            },
                        );
                        written_operation.clone()
                    });
                    let signed_operation = (machine.ty() == MachineIntegerType::Int32
                        && operation != KernelIntegerOperator::Multiply
                        && observed != written_operation)
                        .then_some(written_operation);
                    let (left, right) = (Box::new(spelled_left), Box::new(spelled_right));
                    let value = match operation {
                        KernelIntegerOperator::Subtract => SyntaxTerm::Subtract(left, right),
                        KernelIntegerOperator::Multiply => SyntaxTerm::Multiply(left, right),
                        _ => SyntaxTerm::Add(left, right),
                    };
                    (observed, value, signed_operation)
                }
                (IntegerNode::Machine(_), None) => {
                    let Some(spelled) = operands.spelling(value) else {
                        return Ok(Err(failed.clone()));
                    };
                    let Some(observed) = operands.spelling(observed) else {
                        return Ok(Err(failed.clone()));
                    };
                    (observed, spelled, None)
                }
                _ => return Ok(Err(failed.clone())),
            };
            let identity = SyntaxProposition::Comparison {
                left: spelled_observed.clone(),
                operator: ComparisonOperator::Equal,
                right: spelled_value.clone(),
            };
            // The identity is checked at the format of the observation's
            // value reading (rule W).
            let (min, max) = match observed
                .observation_value_reading()
                .and_then(|read| read.machine())
            {
                Some(read) => read.ty().bounds(),
                None => machine.ty().bounds(),
            };
            let lower =
                CitedPremise::integer_bound(value, spelled_value.clone(), min.clone(), false);
            let upper =
                CitedPremise::integer_bound(value, spelled_value.clone(), max.clone(), true);
            // For a narrowing of a previously proved machine sum, cite
            // that exact identity before composing the operand ranges.
            let sum_identity = if matches!(node, IntegerNode::Machine(_)) {
                established.iter().find_map(|(kernel, surface)| {
                    match kernel.written_integer_comparison() {
                        Some((Op::Equal, [observed, exact], true))
                            if observed.same_node(value)
                                && matches!(
                                    exact.node(),
                                    IntegerNode::Binary(KernelIntegerOperator::Add, ..)
                                ) =>
                        {
                            Some(CitedPremise {
                                kernel: kernel.clone(),
                                spelling: surface.clone(),
                            })
                        }
                        _ => None,
                    }
                })
            } else {
                None
            };
            for (endpoint, target, is_lower) in [(&lower, &min, true), (&upper, &max, false)] {
                let bound = &endpoint.spelling;
                let scope = proof
                    .driver()
                    .open_have_kernel(endpoint.kernel.clone(), bound.clone())?;
                let intrinsic = if let Some(identity) = &sum_identity {
                    attempt::candidate_outcome((|| {
                        let rewritten = scope.driver().apply_cited_rewrite(identity)?;
                        if rewritten.is_complete() {
                            return Ok(Some(rewritten));
                        }
                        rewritten.driver().try_intrinsic_sum_bound()
                    })())?
                    .flatten()
                } else {
                    None
                };
                let closed = if intrinsic.is_some() {
                    intrinsic
                } else if let Some(listed) = listed {
                    let mut premises = listed.to_vec();
                    premises.extend(established.iter().map(|(kernel, surface)| CitedPremise {
                        kernel: kernel.clone(),
                        spelling: surface.clone(),
                    }));
                    scope.driver().apply_cited_arithmetic(&premises).ok()
                } else if let Some(closed) = (scope).driver().try_direct_logical_closure()? {
                    // A complete arithmetic domain already contains these
                    // ordinary bounds. Use the available fact before a
                    // refutation search, which excludes the exact goal.
                    Some(closed)
                } else {
                    scope
                        .driver()
                        .try_selected_arithmetic_without_identities()?
                };
                let closed = match closed {
                    Some(closed) => Some(closed.join()?),
                    None if product => {
                        let Some((KernelIntegerOperator::Multiply, left, right)) = operation else {
                            unreachable!("a product identity's value is a product")
                        };
                        let SyntaxTerm::Multiply(spelled_left, spelled_right) = &spelled_value
                        else {
                            unreachable!("a product is spelled as one")
                        };
                        crate::surface::proof::ProofSearch::prove_product_bound_from_ranges(
                            &proof,
                            [(left, spelled_left), (right, spelled_right)],
                            bound,
                            target,
                            is_lower,
                        )?
                    }
                    None => None,
                };
                let Some(closed) = closed else {
                    if product {
                        proof = before_product;
                        left_out.push(failed.clone());
                        continue 'identities;
                    }
                    return Ok(Err(failed.clone()));
                };
                proof = closed;
                established.extend(
                    proof
                        .added_facts()
                        .iter()
                        .map(|fact| (fact.clone(), bound.clone())),
                );
            }
            // The observation identity consumes only the exact outer range,
            // which is `defined(native-expression)` over total operands.
            // Native theorem arguments establish their operands' domains where
            // they are actually applied.
            if !conversion
                && let Some(domain) =
                    integer_composition::observed_domains(&machine, &spelled_observed).next()
                && !integer_composition::domain_has_compound_operand(&domain.spelling)
                && crate::kernel::machine_integer::definedness::range_domain_query(&domain.kernel)
                    .is_some()
            {
                let scope = proof
                    .driver()
                    .open_have_kernel(domain.kernel, domain.spelling)?;
                proof = scope.driver().apply_step(ProofStep::CloseByFact)?.join()?;
            }
            let identity_surface = identity.clone();
            let scope = proof.driver().open_have_kernel(
                CitedPremise::integer_relation(Op::Equal, observed.clone(), value.clone()),
                identity.clone(),
            )?;
            // Prove the operation observation from the established range.
            // A retained read of the stored result can then use the checked
            // fact through its read-over-write comparison form.
            let closed = if let Some(closed) =
                attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
            {
                closed
            } else if let Some(closed) = attempt::candidate_outcome((|| {
                let step = if let Some(arguments) = unsigned_sum {
                    ProofStep::ApplyPlannedTheorem {
                        application: TheoremApplication {
                            name: "click::integer::uint64_add_to_integer".into(),
                            arguments: arguments.into(),
                        },
                        premises: vec![upper.spelling.clone()],
                    }
                } else if let Some(operation) = signed_operation
                    && scope
                        .body()
                        .goal()
                        .and_then(crate::kernel::comparison_form)
                        .is_some()
                {
                    let operation = SyntaxProposition::Comparison {
                        left: operation,
                        operator: ComparisonOperator::Equal,
                        right: spelled_value,
                    };
                    have(operation, vec![ProofStep::CloseByFact])
                } else {
                    return Ok(None);
                };
                let applied = scope.driver().apply_step(step)?;
                if applied.is_complete() {
                    return Ok(Some(applied));
                }
                applied
                    .driver()
                    .apply_step(ProofStep::CloseByFact)
                    .map(Some)
            })())?
            .flatten()
                && closed.is_complete()
            {
                closed
            } else {
                return Ok(Err(failed.clone()));
            };
            proof = closed.join()?;
            established.extend(
                proof
                    .added_facts()
                    .iter()
                    .map(|fact| (fact.clone(), identity_surface.clone())),
            );
        }
        Ok(Ok(ProvedIdentities {
            proof,
            established,
            left_out,
        }))
    }

    /// A bound `target <= a * b` (`lower`) or `a * b <= target` on a product
    /// of two machine observations, from the operands' type ranges:
    /// each operand's two range bounds as a `have`, then the product bound
    /// by explicit library application using those four premises,
    /// the shape `click expand` writes. The four corner products of the
    /// ranges are compared with `target` first, so a range that cannot give
    /// the bound costs no step. Reads no fact and no other premise: the work
    /// is the two operands' formats and four constant products.
    pub(in crate::surface::proof) fn prove_product_bound_from_ranges(
        search_input: &Proof<'a>,
        operands: [(&crate::kernel::SharedIntegerTerm, &SyntaxTerm); 2],
        bound: &SyntaxProposition,
        target: &num_bigint::BigInt,
        lower: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prove_product_bound_from_ranges");
        let mut ranges = Vec::with_capacity(2);
        for (operand, _) in &operands {
            let Some(read) = operand.value_reading_or_self().machine() else {
                return Ok(None);
            };
            ranges.push(read.ty().bounds());
        }
        let follows = [&ranges[0].0, &ranges[0].1].into_iter().all(|left| {
            [&ranges[1].0, &ranges[1].1].into_iter().all(|right| {
                let corner = left * right;
                if lower {
                    target <= &corner
                } else {
                    &corner <= target
                }
            })
        });
        if !follows {
            return Ok(None);
        }
        let mut proof = search_input.clone();
        let mut premises = Vec::with_capacity(4);
        for ((_, spelled), (min, max)) in operands.iter().zip(&ranges) {
            for range_bound in [
                SyntaxProposition::Comparison {
                    left: surface_signed_integer_literal(min),
                    operator: ComparisonOperator::LessEqual,
                    right: (**spelled).clone(),
                },
                SyntaxProposition::Comparison {
                    left: (**spelled).clone(),
                    operator: ComparisonOperator::LessEqual,
                    right: surface_signed_integer_literal(max),
                },
            ] {
                let scope = proof.driver().open_have(range_bound.clone())?;
                let closed = match scope.driver().try_direct_logical_closure()? {
                    Some(closed) => Some(closed),
                    None => scope
                        .driver()
                        .try_selected_arithmetic_without_identities()?,
                };
                let Some(closed) = closed else {
                    return Ok(None);
                };
                proof = closed.join()?;
                premises.push(range_bound);
            }
        }
        let scope = proof.driver().open_have(bound.clone())?;
        let premises = scope.body().cite_premises(&premises, "range bound")?;
        let closed = scope.driver().try_product_bound_using(&premises)?;
        let Some(closed) = closed else {
            return Ok(None);
        };
        Ok(Some(closed.join()?))
    }

    /// Establish the in-range machine `+` and `-` identities of the
    /// operations this goal observes, and those of their operands, before
    /// an equality is split into its two bounds, so both bounds read them
    /// rather than each proving them inside its own `have`. An unspellable
    /// identity or a missing bound leaves the proof unchanged.
    pub(in crate::surface::proof) fn with_goal_operation_identities(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("with_goal_operation_identities");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let identities = operation_identities(machine_observations(goal, &[]))
            .into_iter()
            .filter(|(_, _, identity)| !search_input.facts().contains(identity))
            .collect::<Vec<_>>();
        if identities.is_empty() {
            return Ok(None);
        }
        check_verification_deadline()?;
        let identities = identities.iter().collect::<Vec<_>>();
        Ok(
            crate::surface::proof::ProofSearch::prove_operation_identities(
                search_input,
                &identities,
                None,
            )?
            .ok()
            .map(|proved| proved.proof),
        )
    }

    pub(in crate::surface::proof) fn try_flat_solve_conjunction(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_flat_solve_conjunction");
        let Some(leaves) = search_input.wide_conjunction_leaves() else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        for (leaf, surface) in leaves {
            let scope = proof.driver().open_have_kernel(leaf.clone(), surface)?;
            let Some(closed) = (scope)
                .driver()
                .try_solve_closure_with_facts(introduced_facts)?
            else {
                return Ok(None);
            };
            proof = closed.join()?;
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Try the explicit zero witness for a machine-integer existential.
    /// The recursive solve sees its instantiated body, not the existential.
    pub(in crate::surface::proof) fn try_zero_witness_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_zero_witness_closure");
        let goal_spelling = search_input.goal_spelling();
        let Some(SyntaxProposition::Exists {
            click_type: ClickType::Program(crate::languages::interface::InterfaceType::Int32),
            ..
        }) = goal_spelling.as_ref()
        else {
            return Ok(None);
        };
        let Some(witnessed) = attempt::candidate_outcome(search_input.driver().apply_step(
            ProofStep::Witness(ProofWitness::single(SyntaxTerm::ProgramExpression(
                ProgramExpression::value(crate::kernel::int32(0)),
            ))),
        ))?
        else {
            return Ok(None);
        };
        crate::surface::proof::ProofSearch::try_solve_closure(&witnessed)
    }

    /// Reuse a witness from a function-entry existential, then preserve its
    /// leaves through the effect-free prefix. This is an ordinary solve
    /// strategy; it receives no call-site obligation or private premise list.
    pub(in crate::surface::proof) fn try_entry_existential_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_entry_existential_closure");
        let goal_spelling = search_input.goal_spelling();
        if !matches!(
            goal_spelling.as_ref(),
            Some(SyntaxProposition::Exists { .. })
        ) {
            return Ok(None);
        }
        let ProofContext::Execution(context) = search_input.context.as_ref() else {
            return Ok(None);
        };
        let Some(execution) = search_input.execution() else {
            return Ok(None);
        };
        if !execution.core.effect_facts.is_empty() {
            return Ok(None);
        }
        let Some(owner) = &context.constants.caller_source_owner else {
            return Ok(None);
        };
        for outer_ordinal in 0..context.function_block.requires().len() {
            check_verification_deadline()?;
            let source_id = RequirementSourceId {
                owner: owner.clone(),
                outer_ordinal,
            };
            let Some(selection) = context
                .constants
                .caller_requirement_index
                .lookup_source_requirement(&source_id)
            else {
                continue;
            };
            let SyntaxProposition::PredicateCall { .. } = &selection.source_proposition else {
                continue;
            };
            let source = CitedPremise {
                kernel: selection.principal_fact.clone(),
                spelling: SyntaxProposition::At {
                    selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    }),
                    proposition: Box::new(selection.source_proposition),
                },
            };
            let Some((proof, exposed)) =
                attempt::candidate_outcome(search_input.driver().apply_cited_reveal(&source))?
            else {
                continue;
            };
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_selected_entry_existential_closure(
                    &proof,
                    exposed.body,
                    selection.source_id.outer_ordinal,
                )?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    pub(in crate::surface::proof) fn try_selected_entry_existential_closure(
        search_input: &Proof<'a>,
        exposed: CitedPremise,
        ordinal: usize,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_entry_existential_closure");
        let ProofContext::Execution(context) = search_input.context.as_ref() else {
            return Ok(None);
        };
        let SyntaxProposition::At {
            selector,
            proposition,
        } = exposed.spelling
        else {
            return Ok(None);
        };
        let SyntaxProposition::Exists {
            click_type,
            name: source_name,
            body,
            ..
        } = *proposition
        else {
            return Ok(None);
        };
        let source_name = source_name.written().unwrap_or("value");
        let candidate_names = std::iter::once(source_name.to_owned())
            .chain((0..4096).map(|suffix| format!("{}_witness_{}_{suffix}", source_name, ordinal)));
        let Some(choice_name) = candidate_names.into_iter().find(|candidate| {
            search_input.local_binding(candidate).is_none()
                && !context
                    .parsed_function
                    .parameters()
                    .iter()
                    .any(|parameter| parameter.name() == candidate)
                && search_input
                    .execution()
                    .is_none_or(|execution| !execution.core.state.locals().contains_name(candidate))
        }) else {
            return Ok(None);
        };
        let replacement = match &click_type {
            ClickType::Proposition | ClickType::Function { .. } | ClickType::Resource => {
                return Ok(None);
            }
            ClickType::Integer | ClickType::Algebraic(_) => {
                SyntaxTerm::Binding(choice_name.clone())
            }
            ClickType::Program(_) => SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                (choice_name.clone()).into(),
            )),
            ClickType::Parameter(_) => return Ok(None),
        };
        let body =
            substitute_click_proposition(&body, &BTreeMap::from([(source_name, replacement)]))
                .map_err(|message| search_input.step_error(message))?;
        // The proof step opens this exact entry existential. The chosen
        // variable replaces its binder; no memory expression is read again.
        let source = CitedPremise {
            kernel: exposed.kernel,
            spelling: SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(SyntaxProposition::Exists {
                    click_type: click_type.clone(),
                    name: choice_name.clone().into(),
                    written_name: None,
                    body: Box::new(body.clone()),
                }),
            },
        };
        let Some((chosen, kernel)) = attempt::candidate_outcome(
            search_input
                .driver()
                .apply_cited_obtain(&source, choice_name.clone(), click_type),
        )?
        else {
            return Ok(None);
        };
        if chosen.focused_discharged() {
            return Ok(Some(chosen));
        }
        let opened = CitedPremise {
            kernel,
            spelling: body,
        };
        let Some(mut source_leaves) = opened.written_conjuncts() else {
            return Ok(None);
        };
        for leaf in &mut source_leaves {
            leaf.spelling = surface_at_program_point(&leaf.spelling, &selector)?;
        }
        let goal_spelling = chosen.goal_spelling();
        let Some(SyntaxProposition::Exists { .. }) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let Some(witnessed) = attempt::candidate_outcome(chosen.driver().apply_step(
            ProofStep::Witness(ProofWitness::single(SyntaxTerm::ProgramExpression(
                ProgramExpression::Variable((choice_name).into()),
            ))),
        ))?
        else {
            return Ok(None);
        };
        let mut proof = witnessed;
        for source in &source_leaves {
            // At the entry state the leaves already close the goal.
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
            let Some(extracted) =
                attempt::candidate_outcome(Self::publish_selected_fact(&proof, source))?
            else {
                return Ok(None);
            };
            proof = extracted;
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        // The leaves hold at function entry. Establish the conjuncts that
        // still need a proof at this frontier before closing the whole goal.
        let (Some(goal), Some(spelling)) = (proof.goal(), proof.goal_spelling()) else {
            return Ok(None);
        };
        let target = CitedPremise {
            kernel: goal.clone(),
            spelling,
        };
        let Some(conjuncts) = target.written_conjuncts() else {
            return Ok(None);
        };
        for conjunct in conjuncts {
            check_verification_deadline()?;
            if proof.facts().pure_known_available(&conjunct.kernel) {
                continue;
            }
            let Some(carried) = crate::surface::proof::ProofSearch::try_carry_entry_conjunct(
                &proof,
                &conjunct,
                &source_leaves,
            )?
            else {
                return Ok(None);
            };
            proof = carried;
        }
        crate::surface::proof::ProofSearch::try_solve_closure_with_facts(&(proof), &source_leaves)
    }

    /// Reuse an entry conjunct with ordinary facts and footprint preservation.
    /// Specialize a guarded universal before proving its conclusion.
    pub(in crate::surface::proof) fn try_carry_entry_conjunct(
        search_input: &Proof<'a>,
        fact: &CitedPremise,
        sources: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_carry_entry_conjunct");
        let conjunct = &fact.spelling;
        let entry = |proposition: &SyntaxProposition| SyntaxProposition::At {
            selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: CodeRegionRef::Function,
                kind: ProgramPointKind::Entry,
            }),
            proposition: Box::new(proposition.clone()),
        };
        let Some(mut scope) = attempt::candidate_outcome(
            search_input
                .driver()
                .open_have_kernel(fact.kernel.clone(), conjunct.clone()),
        )?
        else {
            return Ok(None);
        };
        let mut openings = Vec::new();
        let conclusion = if let SyntaxProposition::ForAll { name, body, .. } = conjunct {
            let SyntaxProposition::Implies(_, consequent) = body.as_ref() else {
                return Ok(None);
            };
            for step in [
                ProofStep::IntroBinder(name.clone()),
                ProofStep::Intro,
                ProofStep::Instantiate {
                    quantified: entry(conjunct),
                    arguments: vec![SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        (name.clone()).into(),
                    ))],
                },
            ] {
                let introduces = matches!(&step, ProofStep::Intro | ProofStep::IntroBinder(_));
                let Some(next) = attempt::candidate_outcome(scope.driver().apply_step(step))?
                else {
                    return Ok(None);
                };
                if introduces {
                    openings.push((scope.body().clone(), next.body().clone()));
                }
                scope = next;
            }
            consequent.as_ref()
        } else {
            conjunct
        };
        if !scope.is_complete() {
            if let Some(closed) =
                attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
            {
                scope = closed;
            } else if let Some(closed) = scope
                .driver()
                .try_preserve_selected_fact(conclusion, sources)?
            {
                scope = closed;
            } else {
                return Ok(None);
            }
        }
        for (parent, introduced) in openings.into_iter().rev() {
            scope = scope.finish_generated_intro(&parent, &introduced)?;
        }
        attempt::candidate_outcome(scope.join())
    }

    pub(in crate::surface::proof) fn try_preserve_selected_fact(
        body: &Proof<'a>,
        conclusion: &SyntaxProposition,
        sources: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_preserve_selected_fact");
        if let Some(goal @ Proposition::MemoryLoadable { .. }) = body.goal() {
            return Ok(Self::try_local_viewability_preservation(
                body, goal, sources,
            ));
        }
        if let Some(proof) = Self::try_indexed_read_preservation(
            body,
            conclusion,
            MAX_TRANSPORT_SOURCE_POINTS,
            true,
        )? {
            return Ok(Some(proof));
        }
        Self::try_store_read_rewrite(body, conclusion)
    }

    pub(in crate::surface::proof) fn try_solve_closure_strategies(
        search_input: &Proof<'a>,
        direct_logical_missed: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_strategies");
        let mut scope = attempt::search_scope("solve closure");
        if let Some(proof) = Self::try_conditional_disequality_cases(search_input) {
            scope.succeed();
            return Ok(Some(proof));
        }
        // Prefer the whole `close()` closure, including computation, before
        // decomposing the goal or searching for another derivation.
        if !direct_logical_missed
            && let Some(proof) = attempt::candidate_outcome(
                search_input.driver().apply_step(ProofStep::CloseByFact),
            )?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        // Each entry member keeps its own spelling and binder record. Only
        // a miss on the entire proposition asks for individual proofs.
        if let Some(members) = search_input
            .proposition_obligation()
            .and_then(|goal| goal.presentation.loop_entry.as_deref())
        {
            let proof = search_input.driver().close_loop_entry(members)?;
            scope.succeed();
            return Ok(Some(proof));
        }
        // A goal the facts refute outright has no proof here once direct
        // fact closure has missed; every strategy below would only spend its
        // budget failing to find one.
        if let Some(goal) = search_input.goal()
            && search_input.facts().refutes_equality_goal(goal)
        {
            return Ok(None);
        }
        if let Some(proof) = Self::try_footprint_observation(search_input, None)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            Self::try_loaded_array_frame(search_input, MAX_TRANSPORT_SOURCE_POINTS)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_struct_field_equalities(search_input)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = attempt::candidate_outcome(
            Self::try_bounded_observation_identity_closure(search_input),
        )?
        .flatten()
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_pointer_translation_closure(search_input)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_quotient_shift_using(search_input, None)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_integer_algebra(search_input)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = super::super::program_termination::try_closure(search_input)? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_bounded_arithmetic_closure(search_input, &[])? {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_flat_solve_conjunction(search_input, &[])?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if !direct_logical_missed
            && let Some(proof) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(search_input)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_zero_witness_closure(search_input)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_entry_existential_closure(search_input)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if crate::surface::proof::ProofSearch::scalar_equality_goal_is_refuted(search_input) {
            // The facts decide the goal false, so only an undetected
            // contradiction proves it; a rewrite chain may expose one.
            let result =
                crate::surface::proof::ProofSearch::try_connected_fact_closure(search_input)?;
            if result.is_some() {
                scope.succeed();
            }
            return Ok(result);
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_direct_structural_closure_under_binders(
                search_input,
            )?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        // Publish the focused proposition at its own read points. A
        // `have` borrows this proof's immutable context, including at an
        // execution frontier. Moving a raised spelling to the previous
        // statement could turn it into a different proposition.
        if let Some(goal) = search_input.goal()
            && let Some(surface) = search_input.goal_spelling()
            && let Ok(proof) = Self::publish_selected_fact(
                search_input,
                &CitedPremise {
                    kernel: goal.clone(),
                    spelling: surface,
                },
            )
            && match search_input.context.as_ref() {
                ProofContext::Execution(_) => proof.is_complete(),
                _ => proof.focused_discharged(),
            }
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_direct_operation_identity(search_input)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        let result = match crate::surface::proof::ProofSearch::try_solve_closure_after_direct(search_input, false)? {
            Some(proof) => Some(proof),
            None => match crate::surface::proof::ProofSearch::try_restated_constant_upper_bound(search_input)? {
                Some(proof) => Some(proof),
                None => match crate::surface::proof::ProofSearch::try_connected_fact_closure(search_input)? {
                    Some(proof) => Some(proof),
                    None => match crate::surface::proof::ProofSearch::try_late_arithmetic_with_selected_premises(search_input)? {
                        Some(proof) => Some(proof),
                        None => match crate::surface::proof::ProofSearch::try_disequality_by_refuted_equality(search_input)? {
                            Some(proof) => Some(proof),
                            None => match crate::surface::proof::ProofSearch::try_element_address_disequality(search_input)? {
                                Some(proof) => Some(proof),
                                None => match crate::surface::proof::ProofSearch::try_element_separation(search_input)? {
                                    Some(proof) => Some(proof),
                                    None => match crate::surface::proof::ProofSearch::try_copied_value(search_input)? {
                                        Some(proof) => Some(proof),
                                        None => crate::surface::proof::ProofSearch::try_conditional_premises(search_input)?,
                                    },
                                },
                            },
                        },
                    },
                },
            },
        };
        if result.is_some() {
            scope.succeed();
        }
        Ok(result)
    }

    /// Proves a disequality `a != b` from an available disequality `p != q`
    /// that `a == b` contradicts, such as the `int32` word fact
    /// `((m - 1) as int32) != 0` from the Integer fact `m - 1 != 0` where the
    /// facts keep `m - 1` in range, or the converse. Arithmetic reads no
    /// disequality premise, so the proof is by cases on `a == b`: that arm
    /// states `p == q`, which `close()` proves from `a == b`, and `close()`
    /// closes it on the contradictory pair; the other arm holds the goal. The
    /// certificate is an ordinary proof `if`.
    ///
    /// It runs only after every other strategy has missed, on a disequality
    /// goal, over at most [`MAX_REFUTED_EQUALITY_PREMISES`] disequalities
    /// connected to the goal. The goals it states are equalities, and the
    /// strategy does not nest inside itself.
    pub(in crate::surface::proof) fn try_disequality_by_refuted_equality(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_disequality_by_refuted_equality");
        /// The equality a written disequality denies, under its state.
        fn denied_surface(surface: &SyntaxProposition) -> Option<SyntaxProposition> {
            match surface {
                SyntaxProposition::At {
                    selector,
                    proposition,
                } => Some(SyntaxProposition::At {
                    selector: selector.clone(),
                    proposition: Box::new(denied_surface(proposition)?),
                }),
                SyntaxProposition::Comparison {
                    operator: ComparisonOperator::NotEqual,
                    ..
                } => Some(negate_click_proposition(surface)),
                SyntaxProposition::Not(body)
                    if matches!(
                        body.as_ref(),
                        SyntaxProposition::Comparison {
                            operator: ComparisonOperator::Equal,
                            ..
                        }
                    ) =>
                {
                    Some(body.as_ref().clone())
                }
                _ => None,
            }
        }
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(surface_goal)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let Some(equality) = denied_equality(goal) else {
            return Ok(None);
        };
        let Some(equal) = denied_surface(surface_goal) else {
            return Ok(None);
        };
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::RefutedEquality) else {
            return Ok(None);
        };
        let Some(connected) =
            crate::kernel::search::proposition_search::arithmetic_connected_premises(
                search_input.facts().assumptions(),
                goal,
            )
        else {
            return Ok(None);
        };
        check_verification_deadline()?;
        let premises = connected
            .into_iter()
            .filter(|fact| fact != goal)
            .filter_map(|fact| denied_equality(&fact))
            .take(MAX_REFUTED_EQUALITY_PREMISES)
            .collect::<Vec<_>>();
        if premises.is_empty() {
            return Ok(None);
        }
        let Some((split_proof, split, ids)) =
            attempt::candidate_outcome(search_input.split_focused_if_kernel(equality.clone()))?
        else {
            return Ok(None);
        };
        let marker = split_proof.checkpoint();
        let equal_arm = split_proof.focus_branch(ids[0])?;
        let introduced = [CitedPremise {
            kernel: equality,
            spelling: equal.clone(),
        }];
        for contradicted in premises {
            // The denied equality is spelled by construction at this state,
            // as a requirement is; a missing spelling is the candidate's miss.
            let requirement = UnresolvedRequirement {
                proposition: contradicted,
                context: None,
                introductions: Default::default(),
                call_site: None,
                assertion_condition: None,
                theorem_source: None,
                statement_safety: false,
                surface: None,
            };
            let Some(Some(spelling)) = attempt::candidate_outcome(
                equal_arm.requirement_surface(&requirement, &ProofStep::Step),
            )?
            else {
                continue;
            };
            let Some(scope) = attempt::candidate_outcome(spelling.open_observed(&requirement).1)?
            else {
                continue;
            };
            let Some(stated) = scope.driver().try_solve_closure_with_facts(&introduced)? else {
                continue;
            };
            let Some(refuted) = attempt::candidate_outcome(stated.join())? else {
                continue;
            };
            let Some(equal_done) =
                attempt::candidate_outcome(refuted.driver().apply_step(ProofStep::CloseByFact))?
            else {
                continue;
            };
            let other_arm = equal_done.focus_branch(ids[1])?;
            let Some(other_done) =
                attempt::candidate_outcome(other_arm.driver().apply_step(ProofStep::CloseByFact))?
            else {
                return Ok(None);
            };
            return other_done
                .join_focused_if(&marker, split, ids, equal)
                .map(Some);
        }
        Ok(None)
    }

    /// Proves `&p[i] != &p[j]` from `i != j`: states the index disequality
    /// with `have i != j`, proved by `close()`, then closes the goal with
    /// `apply(click::separation::distinct_elements(p, i, j))`.
    /// `p` is the written goal's base; `i` and `j` are spelled from the
    /// kernel's two index words as the store search spells its index
    /// disequality (`((m - 1) as int32)`, `n - 1u64`, `0u64`), so the steps
    /// are spelled by construction and expansion writes them; the expanded
    /// proof searches nothing. It runs after every other strategy has missed, on a
    /// goal the kernel reads as two element addresses of one common base
    /// with indices of one width and format (`int32`, or 64-bit of one
    /// signedness), once (it does not nest inside itself), and it searches in
    /// the nested `close()` of the index disequality and of the law's span
    /// premises.
    pub(in crate::surface::proof) fn try_element_address_disequality(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_element_address_disequality");
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(surface_goal)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let Some((left, right, format)) =
            crate::kernel::search::store_separation::element_address_disequality_indices(goal)
        else {
            return Ok(None);
        };
        let SyntaxProposition::Comparison {
            left: left_address,
            operator: ComparisonOperator::NotEqual,
            right: right_address,
        } = surface_goal
        else {
            return Ok(None);
        };
        let (Some(base), Some(other_base)) = (
            element_address_base(left_address),
            element_address_base(right_address),
        ) else {
            return Ok(None);
        };
        if base != other_base {
            return Ok(None);
        }
        Self::try_element_law(
            search_input,
            "click::separation::distinct_elements",
            SyntaxTerm::ProgramExpression(base.clone()),
            (left, right, format),
        )
    }

    /// Proves `separate(memory(p[i]), memory(p[j]))` from `i != j` as
    /// [`Self::try_element_address_disequality`] proves its goal, with
    /// `apply(click::separation::separate_elements(p, i, j))`. The goal may
    /// also write an element as the range `(p + i)[0..1]`, as a call that
    /// borrows it does.
    pub(in crate::surface::proof) fn try_element_separation(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_element_separation");
        let goal_spelling = search_input.goal_spelling();
        let (Some(mut goal), Some(SyntaxProposition::Separate { left, right })) =
            (search_input.goal(), goal_spelling.as_ref())
        else {
            return Ok(None);
        };
        // Resource lowering appends formation conditions to the stated fact.
        while let Proposition::And(stated, _) = goal {
            goal = stated;
        }
        let Some(indices) =
            crate::kernel::search::store_separation::element_separation_indices(goal)
        else {
            return Ok(None);
        };
        let (Some(base), Some(other_base)) =
            (element_resource_base(left), element_resource_base(right))
        else {
            return Ok(None);
        };
        if base != other_base {
            return Ok(None);
        }
        Self::try_element_law(
            search_input,
            "click::separation::separate_elements",
            base,
            indices,
        )
    }

    /// States that two element indices differ, proved by `close()`, applies
    /// the law about the elements of `base` they select, and closes the goal
    /// from its conclusion.
    fn try_element_law(
        search_input: &Proof<'a>,
        law: &str,
        base: SyntaxTerm,
        (left, right, format): (
            crate::kernel::SharedMachineIntegerTerm,
            crate::kernel::SharedMachineIntegerTerm,
            crate::kernel::MachineIntegerType,
        ),
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_element_law");
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ElementAddress) else {
            return Ok(None);
        };
        check_verification_deadline()?;
        // The two indices are spelled from the kernel's index words, as the
        // store search spells its disequality, and are the law's arguments.
        let Some(indices_differ) = search_input.index_disequality_surface(&left, &right, format)
        else {
            return Ok(None);
        };
        let SyntaxProposition::Comparison {
            left: i, right: j, ..
        } = &indices_differ
        else {
            return Ok(None);
        };
        let arguments = vec![base, i.clone(), j.clone()];
        let Some(scope) =
            attempt::candidate_outcome(search_input.driver().open_have(indices_differ.clone()))?
        else {
            return Ok(None);
        };
        let Some(closed) = scope.driver().try_solve_closure()? else {
            return Ok(None);
        };
        let Some(proof) = attempt::candidate_outcome(closed.join())? else {
            return Ok(None);
        };
        // The application proves what remains: that the elements lie within one
        // 2^64-byte span, unless the index format alone says so.
        let application = TheoremApplication {
            name: law.into(),
            arguments: separation_index_arguments(arguments).into(),
        };
        let Some(applied) =
            attempt::candidate_outcome(proof.driver().apply_theorem_application(&application))?
        else {
            return Ok(None);
        };
        Self::try_direct_logical_closure(&applied)
    }

    /// Proves a goal about one copied value from its source: that the value is
    /// defined, or a comparison one side of which reads it. Selects the known
    /// fact `representation(d, 0, n) == representation(s, 0, n)` whose `d`
    /// side holds the value (`copied_values::copied_value`), states the goal
    /// for the source value, proved by `close()`, narrows the fact to the
    /// value's own bytes with `bytes::representation_part`, and applies the
    /// decode law of the value's type at both places.
    ///
    /// The steps are the ones an author writes, spelled from the fact, and
    /// expansion writes them. The fact's origin does not matter. One fact is
    /// tried; a source that is itself a copy nests one round for each
    /// equality followed. Integers and typed pointers at a constant place
    /// have a decode law; other values and places stay explicit.
    pub(in crate::surface::proof) fn try_copied_value(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_copied_value");
        use crate::surface::proof::surface_synthesis;
        /// The point a written term reads, when it names one, and what it
        /// reads there.
        fn point_read(term: &SyntaxTerm) -> (Option<ProgramPointSelector>, &SyntaxTerm) {
            match term {
                SyntaxTerm::At {
                    selector,
                    expression,
                } => (Some(selector.clone()), expression),
                SyntaxTerm::Old(expression) => {
                    let entry = ProgramPointRef {
                        region: CodeRegionRef::Function,
                        kind: ProgramPointKind::Entry,
                    };
                    (Some(ProgramPointSelector::ProgramPoint(entry)), expression)
                }
                term => (None, term),
            }
        }
        /// The byte array and the end of a written snapshot from index zero,
        /// with the point that reads it, written on the snapshot or its array.
        fn snapshot(term: &SyntaxTerm) -> Option<(Option<ProgramPointSelector>, [&SyntaxTerm; 2])> {
            let (outer, term) = point_read(term);
            let SyntaxTerm::Call { name, arguments } = term else {
                return None;
            };
            let [array, _, end] = &**arguments else {
                return None;
            };
            let (inner, array) = point_read(array);
            (name == crate::kernel::REPRESENTATION_FUNCTION_NAME
                && (outer.is_none() || inner.is_none()))
            .then_some((outer.or(inner), [array, end]))
        }
        fn read_at(selector: &Option<ProgramPointSelector>, term: SyntaxTerm) -> SyntaxTerm {
            match selector {
                Some(selector) => SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(term),
                },
                None => term,
            }
        }
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let used = FollowedCopyScope::followed();
        let select = |read: &GoalRead| {
            crate::kernel::search::copied_values::copied_value(
                search_input.facts().assumptions(),
                read,
                &used,
            )
        };
        // The side of a comparison that reads the copied value, or none for a
        // definedness goal.
        let (side, copied) = if let Some(read) = GoalRead::of_definedness(goal) {
            (None, select(&read))
        } else if let (Some((format, _, _, true)), Some(reads)) = (
            goal.machine_comparison_operands(),
            goal_comparison_reads(search_input),
        ) {
            if reads.iter().all(Option::is_none) {
                return Ok(None);
            }
            let goal_spelling = search_input.goal_spelling();
            let written = match &goal_spelling {
                Some(SyntaxProposition::Comparison { left, right, .. }) => Some([left, right]),
                _ => None,
            };
            let mut found = (None, None);
            for (side, read) in reads.into_iter().enumerate() {
                let Some(read) = read else {
                    continue;
                };
                let value_type = if format.bits() == 64 {
                    // The goal's word has no signedness. The written read says
                    // how its cell is declared.
                    written
                        .as_ref()
                        .and_then(|written| surface_synthesis::spelled_read_type(written[side]))
                } else {
                    read.kind.scalar_read_type()
                };
                let Some(value_type) = value_type else {
                    continue;
                };
                let copied = select(&GoalRead {
                    point: read.point,
                    address: read.address,
                    value_type,
                });
                if copied.is_some() {
                    found = (Some(side), copied);
                    break;
                }
            }
            found
        } else {
            return Ok(None);
        };
        let Some(copied) = copied else {
            return Ok(None);
        };
        check_verification_deadline()?;
        let law = match copied.value_type {
            ProgramType::Number(crate::kernel::NumericType::Integer(format))
                if format.is_signed() =>
            {
                "click::bytes::decode_signed"
            }
            ProgramType::Number(crate::kernel::NumericType::Integer(_)) => {
                "click::bytes::decode_unsigned"
            }
            pointer if pointer.pointee().is_some() => "click::bytes::decode_pointer",
            _ => return Ok(None),
        };
        let Some(SyntaxProposition::Comparison { left, right, .. }) =
            search_input.structural_proposition_candidate(&copied.equality)
        else {
            return Ok(None);
        };
        let [copy, source] = if copied.copy_is_left {
            [&left, &right]
        } else {
            [&right, &left]
        };
        let (Some((copy_point, [copy, bytes])), Some((source_point, [source, _]))) =
            (snapshot(copy), snapshot(source))
        else {
            return Ok(None);
        };
        let count = |bytes| {
            SyntaxTerm::ProgramExpression(crate::kernel::program_expression::uint64_literal(bytes))
        };
        let place = |bytes: &SyntaxTerm| {
            surface_synthesis::synthesize_value_in_bytes(
                bytes.clone(),
                copied.offset,
                copied.value_type,
            )
        };
        let (Some((copy_address, _)), Some((source_address, source_value))) =
            (place(copy), place(source))
        else {
            return Ok(None);
        };
        let _scope = FollowedCopyScope::enter(copied.equality.clone());
        // The goal for the source comes first: without it the laws say nothing.
        let of_source = match side {
            None => {
                let defined = SyntaxProposition::Defined {
                    expression: source_value,
                };
                match &source_point {
                    Some(selector) => SyntaxProposition::At {
                        selector: selector.clone(),
                        proposition: Box::new(defined),
                    },
                    None => defined,
                }
            }
            Some(side) => {
                let Some(SyntaxProposition::Comparison {
                    operator,
                    mut left,
                    mut right,
                }) = search_input.goal_spelling()
                else {
                    return Ok(None);
                };
                *[&mut left, &mut right][side] = read_at(&source_point, source_value);
                SyntaxProposition::Comparison {
                    operator,
                    left,
                    right,
                }
            }
        };
        let Some(scope) = attempt::candidate_outcome(search_input.driver().open_have(of_source))?
        else {
            return Ok(None);
        };
        let Some(closed) = scope.driver().try_solve_closure()? else {
            return Ok(None);
        };
        let Some(mut proof) = attempt::candidate_outcome(closed.join())? else {
            return Ok(None);
        };
        let width = u64::from(copied.value_type.byte_width());
        let whole = copied.offset == 0
            && matches!(bytes, SyntaxTerm::ProgramExpression(end) if *end
                == crate::kernel::program_expression::uint64_literal(width));
        let mut applications = Vec::new();
        if !whole {
            applications.push(TheoremApplication {
                name: "click::bytes::representation_part".into(),
                arguments: vec![
                    read_at(&copy_point, copy.clone()),
                    read_at(&source_point, source.clone()),
                    bytes.clone(),
                    count(copied.offset),
                    count(width),
                ]
                .into(),
            });
        }
        for (point, address) in [(&source_point, source_address), (&copy_point, copy_address)] {
            applications.push(TheoremApplication {
                name: law.into(),
                arguments: vec![read_at(point, address)].into(),
            });
        }
        for application in &applications {
            let Some(applied) =
                attempt::candidate_outcome(proof.driver().apply_theorem_application(application))?
            else {
                return Ok(None);
            };
            proof = applied;
        }
        Self::try_solve_closure(&proof)
    }

    /// A goal that reads stored cells, proved over the values stored there:
    /// `have` the goal's read-over-write form (`kernel::comparison_form`)
    /// by `close()`, then close the goal by `close()`, which matches a read
    /// through the value its cell holds. The stored-value form is the goal
    /// `close()` would have seen had the reads been folded, so this recovers
    /// what its rules prove about the stored values. One level: the inner
    /// `close()` does not take this route again.
    pub(in crate::surface::proof) fn try_stored_value_goal(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_stored_value_goal");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let Some(resolved) = crate::kernel::comparison_form(goal) else {
            return Ok(None);
        };
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::StoredValue) else {
            return Ok(None);
        };
        let surface = search_input
            .context_surface_propositions()
            .and_then(|recorded| {
                Self::proposed_surface_goal(search_input, recorded, &resolved).or_else(|| {
                    Self::proposed_surface_goal(
                        search_input,
                        search_input.local_surface_facts(),
                        &resolved,
                    )
                })
            });
        let Some(surface) = surface else {
            return Ok(None);
        };
        let observed = observed_reordered_indicator_sum(&surface);
        let Some(scope) =
            attempt::candidate_outcome(search_input.driver().open_have_kernel(resolved, surface))?
        else {
            return Ok(None);
        };
        if scope.body().goal() == search_input.goal() {
            return Ok(None);
        }
        // This goal already names the value held in the cell. If it closes
        // directly, keep that step instead of searching for a second proof.
        let driver = scope.driver();
        let closed = if let Some(closed) =
            attempt::candidate_outcome(driver.apply_step(ProofStep::CloseByFact))?
        {
            closed
        } else if let Some(observed) = observed
            && let Some(established) = attempt::candidate_outcome(
                driver.apply_step(have(observed, vec![ProofStep::CloseByFact])),
            )?
            && let Some(closed) =
                attempt::candidate_outcome(established.driver().apply_step(ProofStep::CloseByFact))?
        {
            closed
        } else {
            let Some(closed) = driver.try_solve_closure()? else {
                return Ok(None);
            };
            closed
        };
        let Some(proof) = attempt::candidate_outcome(closed.join())? else {
            return Ok(None);
        };
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// `close()`'s strategy over the facts connected to the goal: read
    /// the goal out of a function fact's definition; rewrite the goal by a
    /// connected equality once and then `close()`, then as a bounded
    /// chain whose rewritten goals the cheap closers and a nested `close()`
    /// try; and join two constructor equations of one value. A nested
    /// `close()` inside these does not start them again.
    pub(in crate::surface::proof) fn try_connected_fact_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_connected_fact_closure");
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ConnectedFacts) else {
            return Ok(None);
        };
        // A scalar match was opaque to arithmetic before its constructor
        // rewrite. Only that shape permits arithmetic to restart inside the
        // connected search; general equality chains must not repeat all its
        // failed planners at every rewritten goal.
        let scalar_match = match search_input.goal() {
            Some(goal)
                if let Some((Op::Equal, [left, right], _)) = goal.written_integer_comparison() =>
            {
                matches!(left.node(), crate::kernel::IntegerNode::Match(_))
                    || matches!(right.node(), crate::kernel::IntegerNode::Match(_))
            }
            _ => false,
        };
        let _match_arithmetic = scalar_match
            .then(|| SolveFallbackScope::enter(SolveFallback::MatchArithmetic))
            .flatten();
        // The four strategies read the same connected equalities of one
        // goal and context: select them once.
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let Some(equalities) = crate::kernel::search::proposition_search::connected_equalities(
            search_input.facts().assumptions(),
            goal,
        ) else {
            return Ok(None);
        };
        // First: it costs little when it does not apply.
        if let Some(closed) = crate::surface::proof::ProofSearch::try_definition_condition_closure(
            search_input,
            &equalities,
        )? {
            return Ok(Some(closed));
        }
        if let Some(closed) = crate::surface::proof::ProofSearch::try_single_rewrite_closure(
            search_input,
            &equalities,
        )? {
            return Ok(Some(closed));
        }
        if let Some(closed) = crate::surface::proof::ProofSearch::try_equality_chain_closure_over(
            search_input,
            equalities.clone(),
            RewriteClosers::Ambient,
        )? {
            return Ok(Some(closed));
        }
        crate::surface::proof::ProofSearch::try_constructor_join_closure(search_input, &equalities)
    }

    /// Closes `value <= c` over a constant by proving the same bound
    /// written `value < c + 1`. The two are one claim, but an order chain
    /// that ends at `c + 1` concludes the strict form, and the derivation
    /// asked for the non-strict form finds no chain ending at `c`.
    ///
    /// It runs only after every other strategy has missed, on a goal of
    /// exactly this shape, and the restated goal is strict, so it does not
    /// recur.
    pub(in crate::surface::proof) fn try_restated_constant_upper_bound(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_restated_constant_upper_bound");
        let Some((
            format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            CompareRelation::LessEqual,
            [value, bound],
            true,
        )) = search_input
            .goal()
            .and_then(Proposition::machine_comparison_operands)
        else {
            return Ok(None);
        };
        let unsigned = format == MachineIntegerType::UInt32;
        // `c + 1` must not wrap in the order the comparison is made in.
        let Some(bound) = bound.word32_constant().filter(|bound| {
            if unsigned {
                *bound != u32::MAX
            } else {
                *bound as i32 != i32::MAX
            }
        }) else {
            return Ok(None);
        };
        let goal_spelling = search_input.goal_spelling();
        let Some(SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessEqual,
            right,
        }) = goal_spelling.as_ref().cloned()
        else {
            return Ok(None);
        };
        // The source bound is the kernel bound; the successor is spelled in
        // the operand's own type.
        let successor = match &right {
            value
                if unsigned
                    && value
                        .machine_word(MachineIntegerType::UInt32)
                        .and_then(|word| word.written_input_view().written_word32())
                        == Some(bound) =>
            {
                SyntaxTerm::ProgramExpression(ProgramExpression::value(crate::kernel::uint32(
                    bound + 1,
                )))
            }
            SyntaxTerm::IntegerLiteral(literal)
                if !unsigned && literal.parse::<i32>().ok() == Some(bound as i32) =>
            {
                SyntaxTerm::IntegerLiteral((i64::from(bound as i32) + 1).to_string())
            }
            _ => return Ok(None),
        };
        let strict = SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::LessThan,
            right: successor,
        };
        let next = crate::kernel::KernelTerm::written_machine_literal(
            format,
            u128::from(bound.wrapping_add(1)),
        );
        let kernel = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [value, MachineOperandView::Shared(&next)],
            ),
            true,
        );
        let Ok(scope) = search_input.driver().open_have_kernel(kernel, strict) else {
            return Ok(None);
        };
        let Some(proved) = (scope).driver().try_solve_closure()? else {
            return Ok(None);
        };
        let Ok((joined, strict)) = proved.join_cited() else {
            return Ok(None);
        };
        Ok(joined
            .driver()
            .apply_cited_arithmetic(&[strict])
            .ok()
            .filter(|proof| proof.is_complete() || proof.goal() != search_input.goal()))
    }

    /// Exclude two distinct constants for the same signed word. This closes
    /// the overflow guard of `x / x` and `x % x` with one explicit proof split.
    fn try_distinct_constant_exclusion(
        search_input: &Proof<'a>,
        left: &Proposition,
        right: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_distinct_constant_exclusion");
        let Proposition::ConditionIs(left_equality, false) = left else {
            return Ok(None);
        };
        let (
            Some((
                format @ (MachineIntegerType::Int32 | MachineIntegerType::Int64),
                CompareRelation::Equal,
                [left_word, left_literal],
            )),
            Some((right_format, CompareRelation::Equal, [right_word, right_literal])),
        ) = (
            left_equality.producer_view().comparison(),
            match right {
                Proposition::ConditionIs(right_equality, false) => {
                    right_equality.producer_view().comparison()
                }
                _ => None,
            },
        )
        else {
            return Ok(None);
        };
        let constant =
            |literal: MachineOperandView<'_>| literal.written_literal()?.constant_at(format);
        if format != right_format
            || !left_word.same_predicate_operand(right_word)
            || !constant(left_literal)
                .zip(constant(right_literal))
                .is_some_and(|(left, right)| left != right)
        {
            return Ok(None);
        }
        let equality = Proposition::condition_is(left_equality.clone(), true);
        let (Some(condition), Some(other_exclusion)) = (
            search_input.structural_proposition_candidate(&equality),
            search_input.structural_proposition_candidate(right),
        ) else {
            return Ok(None);
        };
        let Some((proof, split, ids)) =
            attempt::candidate_outcome(search_input.split_focused_if_kernel(equality.clone()))?
        else {
            return Ok(None);
        };
        let marker = proof.checkpoint();
        let then_arm = proof.focus_branch(ids[0])?;
        let Some(scope) = attempt::candidate_outcome(
            then_arm
                .driver()
                .open_have_kernel(right.clone(), other_exclusion),
        )?
        else {
            return Ok(None);
        };
        let Some(rewritten) =
            attempt::candidate_outcome(scope.driver().apply_cited_rewrite(&CitedPremise {
                kernel: equality,
                spelling: condition.clone(),
            }))?
        else {
            return Ok(None);
        };
        let Some(proved) =
            attempt::candidate_outcome(rewritten.driver().apply_step(ProofStep::CloseByFact))?
        else {
            return Ok(None);
        };
        let Some(then_done) =
            attempt::candidate_outcome(proved.join()?.driver().apply_step(ProofStep::CloseByFact))?
        else {
            return Ok(None);
        };
        let else_arm = then_done.focus_branch(ids[1])?;
        let Some(done) =
            attempt::candidate_outcome(else_arm.driver().apply_step(ProofStep::CloseByFact))?
        else {
            return Ok(None);
        };
        done.join_focused_if(&marker, split, ids, condition)
            .map(Some)
    }

    /// A computed count must be in range before the written nonzero
    /// comparison itself can be opened as a goal.
    pub(in crate::surface::proof) fn retain_computed_shift_divisor_bound(
        input: &Proof<'a>,
        goal: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retain_computed_shift_divisor_bound");
        let Some(bound) =
            crate::kernel::proof::arithmetic_special::computed_shift_divisor_bound(goal)
        else {
            return Ok(None);
        };
        if input.facts().listed_premise_available(&bound, &[], false) {
            return Ok(None);
        }
        let Some(surface) = input.structural_proposition_candidate(&bound) else {
            return Ok(None);
        };
        let Some(scope) =
            attempt::candidate_outcome(input.driver().open_have_kernel(bound, surface))?
        else {
            return Ok(None);
        };
        let Some(closed) = scope.driver().try_solve_closure_with_facts(&[])? else {
            return Ok(None);
        };
        closed.join().map(Some)
    }

    /// Prove and cite the fixed premises of a local arithmetic rule.
    /// Each recursive goal is a bound on an operand of the original goal.
    fn try_close_after_arithmetic_bounds(
        input: &Proof<'a>,
        requirements: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_close_after_arithmetic_bounds");
        let Some((proof, surfaces)) =
            Self::establish_arithmetic_bounds(input, requirements, introduced_facts)?
        else {
            return Ok(None);
        };
        if let ([source], [surface]) = (requirements, surfaces.as_slice())
            && let Some(goal) = proof.goal()
            && let Some(closed) = Self::try_float_bound_link(&proof, source, goal, surface)?
        {
            return Ok(Some(closed));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    pub(super) fn establish_arithmetic_bounds(
        input: &Proof<'a>,
        requirements: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<(Proof<'a>, Vec<SyntaxProposition>)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("establish_arithmetic_bounds");
        let mut proof = input.clone();
        let mut surfaces = Vec::with_capacity(requirements.len());
        for required in requirements {
            check_verification_deadline()?;
            let Some(surface) = Self::resolve_solve_premises_unmeasured(
                &proof,
                std::slice::from_ref(required),
                introduced_facts,
            )
            .and_then(|mut pairs| pairs.pop().map(|(_, surface)| surface))
            .or_else(|| proof.structural_proposition_candidate(required)) else {
                return Ok(None);
            };
            if !proof.facts().listed_premise_available(required, &[], false) {
                let Some(scope) = attempt::candidate_outcome(
                    proof
                        .driver()
                        .open_have_kernel(required.clone(), surface.clone()),
                )?
                else {
                    return Ok(None);
                };
                let Some(closed) = scope
                    .driver()
                    .try_solve_closure_with_facts(introduced_facts)?
                else {
                    return Ok(None);
                };
                proof = closed.join()?;
            }
            surfaces.push(surface);
        }
        Ok(Some((proof, surfaces)))
    }

    fn try_signed_max_shift_bound(
        input: &Proof<'a>,
        bound: &Proposition,
        count: &Proposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_signed_max_shift_bound");
        use crate::kernel::proof::arithmetic_special::{
            signed_max_shift_bound_identity, signed_max_shift_signed_identity,
        };
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let Some((proof, surfaces)) = Self::establish_arithmetic_bounds(
            input,
            &[bound.clone(), count.clone()],
            introduced_facts,
        )?
        else {
            return Ok(None);
        };
        if let Some(closed) =
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(closed));
        }
        // The execution checker can know the count via its range index
        // before that exact bound has been published as an available fact.
        let Some(count_surface) = surfaces.last() else {
            return Ok(None);
        };
        let Some(proof) = attempt::candidate_outcome(
            proof
                .driver()
                .apply_step(have(count_surface.clone(), vec![ProofStep::CloseByFact])),
        )?
        else {
            return Ok(None);
        };
        let identities = signed_max_shift_bound_identity(bound, goal)
            .into_iter()
            .chain(std::iter::once_with(|| signed_max_shift_signed_identity(goal)).flatten());
        for identity in identities {
            if let Some(equality) = proof.structural_proposition_candidate(&identity)
                && let Some(with_identity) = attempt::candidate_outcome(
                    proof
                        .driver()
                        .apply_step(have(equality.clone(), vec![ProofStep::CloseByFact])),
                )?
                && let Some(rewritten) = attempt::candidate_outcome(
                    with_identity
                        .driver()
                        .apply_step(ProofStep::Rewrite(equality)),
                )?
                && let Some(closed) = attempt::candidate_outcome(
                    rewritten.driver().apply_step(ProofStep::CloseByFact),
                )?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    fn try_intermediate_float_bound(
        input: &Proof<'a>,
        plan: &crate::kernel::proof::arithmetic_special::FloatBoundWeakening,
        intermediate: SyntaxProposition,
        step: ProofStep,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_intermediate_float_bound");
        let Some(scope) =
            attempt::candidate_outcome(input.driver().open_have(intermediate.clone()))?
        else {
            return Ok(None);
        };
        let Some(mut proof) = attempt::candidate_outcome(scope.driver().apply_step(step))? else {
            return Ok(None);
        };
        if !proof.is_complete() {
            // A theorem can give both operand orders. Close the focused one.
            let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
            else {
                return Ok(None);
            };
            proof = closed;
        }
        Self::try_float_bound_weakening(&proof.join()?, plan, intermediate)
    }

    fn try_same_float_bound_weakening(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_same_float_bound_weakening");
        use crate::kernel::KernelFloatType;
        use crate::kernel::proof::arithmetic_special::same_float_bound_weakening;

        let Some((plan, source_strict)) = same_float_bound_weakening(source, goal) else {
            return Ok(None);
        };
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let step = if source_strict && !plan.intermediate_strict {
            let comparison = surface_comparison_with_anchored_operands(source_surface);
            let Some((left, right)) =
                super::super::surface_certificates::surface_strict_parts(&comparison)
            else {
                return Ok(None);
            };
            let name = match plan.format {
                KernelFloatType::Float32 => "click::float_order::float32_lt_to_le",
                KernelFloatType::Float64 => "click::float_order::float64_lt_to_le",
            };
            ProofStep::ApplyPlannedTheorem {
                application: TheoremApplication {
                    name: name.into(),
                    arguments: vec![left, right].into(),
                },
                premises: vec![source_surface.clone()],
            }
        } else {
            ProofStep::CloseByFact
        };
        Self::try_intermediate_float_bound(input, &plan, intermediate, step)
    }

    fn try_exact_float_bound_transfer(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_exact_float_bound_transfer");
        use crate::kernel::proof::arithmetic_special::exact_float_bound_transfer;
        let Some(plan) = exact_float_bound_transfer(source, goal) else {
            return Ok(None);
        };
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let Some(proof) = attempt::candidate_outcome(
            input
                .driver()
                .apply_step(have(intermediate.clone(), vec![ProofStep::CloseByFact])),
        )?
        else {
            return Ok(None);
        };
        Self::try_float_bound_weakening(&proof, &plan, intermediate)
    }

    pub(in crate::surface::proof) fn try_float_bound_weakening(
        proof: &Proof<'a>,
        plan: &crate::kernel::proof::arithmetic_special::FloatBoundWeakening,
        intermediate: SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_bound_weakening");
        use crate::kernel::KernelFloatType;
        if let Some(closed) =
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(closed));
        }
        let SyntaxProposition::Comparison { left: operand, .. } =
            surface_comparison_with_anchored_operands(&intermediate)
        else {
            return Ok(None);
        };
        let literal = |bits| {
            SyntaxTerm::ProgramExpression(match plan.format {
                KernelFloatType::Float32 => {
                    crate::kernel::program_expression::float32_literal(bits as u32)
                }
                KernelFloatType::Float64 => {
                    crate::kernel::program_expression::float64_literal(bits)
                }
            })
        };
        let actual = literal(plan.actual_endpoint);
        let requested = literal(plan.requested_endpoint);
        let (left, right, arguments) = if plan.lower {
            (
                requested.clone(),
                actual.clone(),
                vec![requested, actual, operand],
            )
        } else {
            (
                actual.clone(),
                requested.clone(),
                vec![operand, actual, requested],
            )
        };
        let endpoint_order = SyntaxProposition::Comparison {
            left,
            operator: if plan.endpoint_strict {
                ComparisonOperator::LessThan
            } else {
                ComparisonOperator::LessEqual
            },
            right,
        };
        let strict_left = if plan.lower {
            plan.endpoint_strict
        } else {
            plan.intermediate_strict
        };
        let strict_right = if plan.lower {
            plan.intermediate_strict
        } else {
            plan.endpoint_strict
        };
        let name = match (plan.format, strict_left, strict_right) {
            (KernelFloatType::Float32, false, false) => "float32_le_le",
            (KernelFloatType::Float32, false, true) => "float32_le_lt",
            (KernelFloatType::Float32, true, false) => "float32_lt_le",
            (KernelFloatType::Float64, false, false) => "float64_le_le",
            (KernelFloatType::Float64, false, true) => "float64_le_lt",
            (KernelFloatType::Float64, true, false) => "float64_lt_le",
            (_, true, true) => unreachable!("only one comparison needs to be strict"),
        };
        let Some(proof) = attempt::candidate_outcome(proof.driver().apply_step(
            ProofStep::ApplyPlannedTheorem {
                application: TheoremApplication {
                    name: format!("click::float_order::{name}"),
                    arguments: arguments.into(),
                },
                premises: vec![intermediate, endpoint_order],
            },
        ))?
        else {
            return Ok(None);
        };
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    fn try_selected_float_interval(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_float_interval");
        if let Ok(pair_bounds) = bounds.try_into() {
            if let Some(closed) =
                Self::try_float_pair_bound(input, goal, pair_bounds, introduced_facts)?
            {
                return Ok(Some(closed));
            }
            if let Some(closed) =
                Self::try_positive_float_product_bound(input, goal, pair_bounds, introduced_facts)?
            {
                return Ok(Some(closed));
            }
            if let Some(closed) =
                Self::try_float_zero_product_bound(input, goal, pair_bounds, introduced_facts)?
            {
                return Ok(Some(closed));
            }
            if let Some(closed) =
                Self::try_float_square_bound(input, goal, pair_bounds, introduced_facts)?
            {
                return Ok(Some(closed));
            }
        }
        if let Ok(corners) = bounds.try_into()
            && let Some(closed) =
                Self::try_float_corner_bound(input, goal, corners, introduced_facts)?
        {
            return Ok(Some(closed));
        }
        Ok(None)
    }

    fn try_float_pair_bound(
        input: &Proof<'a>,
        goal: &Proposition,
        bounds: &[Proposition; 2],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_pair_bound");
        use crate::kernel::proof::arithmetic_special::float_pair_bound_weakening;
        let Some((plan, subtract, tightened)) = float_pair_bound_weakening(goal, bounds) else {
            return Ok(None);
        };
        let resolve = |bound| {
            Self::resolve_solve_premises_unmeasured(
                input,
                std::slice::from_ref(bound),
                introduced_facts,
            )
            .and_then(|mut pairs| pairs.pop().map(|(_, surface)| surface))
            .or_else(|| input.structural_proposition_candidate(bound))
        };
        let [Some(first), Some(second)] = bounds.each_ref().map(resolve) else {
            return Ok(None);
        };
        let mut premises = [first, second];
        let mut proof = input.clone();
        for (premise, tighter) in premises.iter_mut().zip(tightened) {
            let Some(tighter) = tighter else {
                continue;
            };
            let Some((retained, surface)) = Self::retain_float_adjacent_bound(&proof, &tighter)?
            else {
                return Ok(None);
            };
            *premise = surface;
            proof = retained;
        }
        Self::try_apply_float_pair_bound(&proof, &plan, subtract, premises)
    }

    fn try_float_literal_sum_or_difference_bound(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_literal_sum_or_difference_bound");
        use crate::kernel::KernelFloatType;
        use crate::kernel::proof::arithmetic_special::{
            FloatLiteralSumOperation::{AddAtInfinity, Subtract, SubtractAtInfinity},
            float_literal_sum_or_difference_bound,
        };
        let Some((plan, bits, literal_on_left, operation)) =
            float_literal_sum_or_difference_bound(source, goal)
        else {
            return Ok(None);
        };
        let literal = SyntaxTerm::ProgramExpression(match plan.format {
            KernelFloatType::Float32 => {
                crate::kernel::program_expression::float32_literal(bits as u32)
            }
            KernelFloatType::Float64 => crate::kernel::program_expression::float64_literal(bits),
        });
        if matches!(operation, AddAtInfinity | SubtractAtInfinity) {
            return Self::try_float_sum_or_difference_at_infinite_bound(
                input,
                &plan,
                matches!(operation, SubtractAtInfinity),
                literal,
                source_surface,
            );
        }
        let reflexive = SyntaxProposition::Comparison {
            left: literal.clone(),
            operator: ComparisonOperator::LessEqual,
            right: literal.clone(),
        };
        let premises = if literal_on_left {
            [reflexive, source_surface.clone()]
        } else {
            [source_surface.clone(), reflexive]
        };
        Self::try_apply_float_pair_bound(input, &plan, matches!(operation, Subtract), premises)
    }

    fn try_float_sum_or_difference_at_infinite_bound(
        input: &Proof<'a>,
        plan: &crate::kernel::proof::arithmetic_special::FloatBoundWeakening,
        subtract: bool,
        literal: SyntaxTerm,
        source: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_sum_or_difference_at_infinite_bound");
        use crate::kernel::KernelFloatType;
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let Some((proof, ordered, left, right)) =
            Self::prepare_float_bound(input, plan.format, source.clone())?
        else {
            return Ok(None);
        };
        let less_equal = SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessEqual,
            right: right.clone(),
        };
        let proof = if ordered == less_equal {
            proof
        } else {
            let step = have(less_equal.clone(), vec![ProofStep::CloseByFact]);
            let Some(retained) = attempt::candidate_outcome(proof.driver().apply_step(step))?
            else {
                return Ok(None);
            };
            retained
        };
        let finite = SyntaxProposition::FloatClassification {
            expression: literal.clone(),
            classification: syntax::CFloatClassification::Finite,
        };
        let name = match (plan.format, subtract) {
            (KernelFloatType::Float32, false) => "click::float_order::float32_add_finite_monotone",
            (KernelFloatType::Float64, false) => "click::float_order::float64_add_finite_monotone",
            (KernelFloatType::Float32, true) => {
                "click::float_order::float32_subtract_finite_monotone"
            }
            (KernelFloatType::Float64, true) => {
                "click::float_order::float64_subtract_finite_monotone"
            }
        };
        let application = ProofStep::ApplyPlannedTheorem {
            application: TheoremApplication {
                name: name.into(),
                arguments: vec![literal, left, right].into(),
            },
            premises: vec![less_equal, finite],
        };
        Self::try_intermediate_float_bound(&proof, plan, intermediate, application)
    }

    pub(super) fn retain_float_adjacent_bound(
        input: &Proof<'a>,
        tighter: &Proposition,
    ) -> Result<Option<(Proof<'a>, SyntaxProposition)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retain_float_adjacent_bound");
        let Some(surface) = input.structural_proposition_candidate(tighter) else {
            return Ok(None);
        };
        let step = have(surface.clone(), vec![ProofStep::CloseByFact]);
        Ok(attempt::candidate_outcome(input.driver().apply_step(step))?
            .map(|retained| (retained, surface)))
    }

    /// Rounding can merge distinct operands. Turn a strict input comparison
    /// into the explicitly checked non-strict premise used by the rounded laws.
    pub(super) fn prepare_float_bound(
        input: &Proof<'a>,
        format: crate::kernel::KernelFloatType,
        source: SyntaxProposition,
    ) -> Result<Option<(Proof<'a>, SyntaxProposition, SyntaxTerm, SyntaxTerm)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("prepare_float_bound");
        let comparison = surface_comparison_with_anchored_operands(&source);
        if let Some((left, right)) = surface_nonstrict_parts(&comparison) {
            return Ok(Some((input.clone(), source, left, right)));
        }
        let Some((left, right)) =
            super::super::surface_certificates::surface_strict_parts(&comparison)
        else {
            return Ok(None);
        };
        let bound = SyntaxProposition::Comparison {
            left: left.clone(),
            operator: ComparisonOperator::LessEqual,
            right: right.clone(),
        };
        let name = match format {
            crate::kernel::KernelFloatType::Float32 => "click::float_order::float32_lt_to_le",
            crate::kernel::KernelFloatType::Float64 => "click::float_order::float64_lt_to_le",
        };
        let weakening = ProofStep::ApplyPlannedTheorem {
            application: TheoremApplication {
                name: name.into(),
                arguments: vec![left.clone(), right.clone()].into(),
            },
            premises: vec![source],
        };
        let Some(proof) = attempt::candidate_outcome(
            input
                .driver()
                .apply_step(have(bound.clone(), vec![weakening, ProofStep::CloseByFact])),
        )?
        else {
            return Ok(None);
        };
        Ok(Some((proof, bound, left, right)))
    }

    fn try_apply_float_pair_bound(
        input: &Proof<'a>,
        plan: &crate::kernel::proof::arithmetic_special::FloatBoundWeakening,
        subtract: bool,
        [first, second]: [SyntaxProposition; 2],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_apply_float_pair_bound");
        use crate::kernel::KernelFloatType;
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let name = match (plan.format, subtract, plan.lower) {
            (KernelFloatType::Float32, false, true) => "float32_add_lower",
            (KernelFloatType::Float32, false, false) => "float32_add_upper",
            (KernelFloatType::Float64, false, true) => "float64_add_lower",
            (KernelFloatType::Float64, false, false) => "float64_add_upper",
            (KernelFloatType::Float32, true, true) => "float32_sub_lower",
            (KernelFloatType::Float32, true, false) => "float32_sub_upper",
            (KernelFloatType::Float64, true, true) => "float64_sub_lower",
            (KernelFloatType::Float64, true, false) => "float64_sub_upper",
        };
        let Some((proof, first, left, right)) =
            Self::prepare_float_bound(input, plan.format, first)?
        else {
            return Ok(None);
        };
        let (x, a) = if plan.lower {
            (right, left)
        } else {
            (left, right)
        };
        let Some((proof, second, left, right)) =
            Self::prepare_float_bound(&proof, plan.format, second)?
        else {
            return Ok(None);
        };
        let (y, b) = if plan.lower != subtract {
            (right, left)
        } else {
            (left, right)
        };
        let finite = |expression| SyntaxProposition::FloatClassification {
            expression,
            classification: syntax::CFloatClassification::Finite,
        };
        let application = ProofStep::ApplyPlannedTheorem {
            application: TheoremApplication {
                name: format!("click::float_order::{name}"),
                arguments: vec![x, y, a.clone(), b.clone()].into(),
            },
            premises: vec![first, second, finite(a), finite(b)],
        };
        let Some(proof) = attempt::candidate_outcome(proof.driver().apply_step(have(
            intermediate.clone(),
            vec![application, ProofStep::CloseByFact],
        )))?
        else {
            return Ok(None);
        };
        Self::try_float_bound_weakening(&proof, plan, intermediate)
    }

    fn try_float_scale_bound(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_scale_bound");
        use crate::kernel::KernelFloatType;
        use crate::kernel::proof::arithmetic_special::{
            FloatScaleOperation::{
                DivideNegative, DividePositive, MultiplyLeft, MultiplyNegativeLeft,
                MultiplyNegativeRight, MultiplyRight,
            },
            float_scale_bound_weakening,
        };
        let Some((plan, factor, scale)) = float_scale_bound_weakening(source, goal) else {
            return Ok(None);
        };
        let reverse = matches!(
            scale,
            DivideNegative | MultiplyNegativeLeft | MultiplyNegativeRight
        );
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let literal = |bits| {
            SyntaxTerm::ProgramExpression(match plan.format {
                KernelFloatType::Float32 => {
                    crate::kernel::program_expression::float32_literal(bits as u32)
                }
                KernelFloatType::Float64 => {
                    crate::kernel::program_expression::float64_literal(bits)
                }
            })
        };
        let factor = literal(factor);
        let finite = SyntaxProposition::FloatClassification {
            expression: factor.clone(),
            classification: syntax::CFloatClassification::Finite,
        };
        let (sign_left, sign_right) = if reverse {
            (factor.clone(), literal(0))
        } else {
            (literal(0), factor.clone())
        };
        let sign = SyntaxProposition::Comparison {
            left: sign_left,
            operator: ComparisonOperator::LessThan,
            right: sign_right,
        };
        let name = match (scale, plan.lower) {
            (MultiplyLeft, true) => "scale_lower",
            (MultiplyLeft, false) => "scale_upper",
            (MultiplyRight, true) => "scale_right_lower",
            (MultiplyRight, false) => "scale_right_upper",
            (MultiplyNegativeLeft, true) => "scale_negative_lower",
            (MultiplyNegativeLeft, false) => "scale_negative_upper",
            (MultiplyNegativeRight, true) => "scale_negative_right_lower",
            (MultiplyNegativeRight, false) => "scale_negative_right_upper",
            (DividePositive, true) => "divide_positive_lower",
            (DividePositive, false) => "divide_positive_upper",
            (DivideNegative, true) => "divide_negative_lower",
            (DivideNegative, false) => "divide_negative_upper",
        };
        let module_width = match plan.format {
            KernelFloatType::Float32 => "float32",
            KernelFloatType::Float64 => "float64",
        };
        let Some((proof, source_bound, left, right)) =
            Self::prepare_float_bound(input, plan.format, source_surface.clone())?
        else {
            return Ok(None);
        };
        let (x, endpoint) = if plan.lower != reverse {
            (right, left)
        } else {
            (left, right)
        };
        let application = ProofStep::ApplyPlannedTheorem {
            application: TheoremApplication {
                name: format!("click::float_order::{module_width}_{name}"),
                arguments: vec![factor, x, endpoint].into(),
            },
            premises: vec![source_bound, finite, sign],
        };
        let Some(proof) = attempt::candidate_outcome(proof.driver().apply_step(have(
            intermediate.clone(),
            vec![application, ProofStep::CloseByFact],
        )))?
        else {
            return Ok(None);
        };
        Self::try_float_bound_weakening(&proof, &plan, intermediate)
    }

    fn try_float_narrow_bound(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_narrow_bound");
        use crate::kernel::proof::arithmetic_special::float_narrow_bound_weakening;
        let Some((plan, strict)) = float_narrow_bound_weakening(source, goal) else {
            return Ok(None);
        };
        let comparison = surface_comparison_with_anchored_operands(source_surface);
        let (parts, name) = if strict {
            (
                super::super::surface_certificates::surface_strict_parts(&comparison),
                "click::float_order::float64_narrow_lt",
            )
        } else {
            (
                surface_nonstrict_parts(&comparison),
                "click::float_order::float64_narrow_le",
            )
        };
        let Some((left, right)) = parts else {
            return Ok(None);
        };
        let Some(intermediate) = input.structural_proposition_candidate(&plan.intermediate) else {
            return Ok(None);
        };
        let application = ProofStep::ApplyPlannedTheorem {
            application: TheoremApplication {
                name: name.into(),
                arguments: vec![left, right].into(),
            },
            premises: vec![source_surface.clone()],
        };
        Self::try_intermediate_float_bound(input, &plan, intermediate, application)
    }

    pub(in crate::surface::proof) fn try_float_bound_link(
        input: &Proof<'a>,
        source: &Proposition,
        goal: &Proposition,
        source_surface: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_bound_link");
        if let Some(closed) =
            Self::try_same_float_bound_weakening(input, source, goal, source_surface)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_exact_float_bound_transfer(input, source, goal)? {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_float_narrow_bound(input, source, goal, source_surface)? {
            return Ok(Some(closed));
        }
        if let Some(closed) =
            Self::try_float_literal_sum_or_difference_bound(input, source, goal, source_surface)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_float_reciprocal_bound(input, source, goal, source_surface)?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_rounded_integer_cast(input, source, goal, source_surface)? {
            return Ok(Some(closed));
        }
        Self::try_float_scale_bound(input, source, goal, source_surface)
    }

    /// Materialize each link of a selected bound chain. Each have cites the
    /// previous bound, with its own endpoint.
    fn try_float_bound_chain(
        input: &Proof<'a>,
        bounds: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_float_bound_chain");
        let [source, intermediate @ ..] = bounds else {
            return Ok(None);
        };
        let Some((_, mut previous)) = Self::resolve_solve_premises_unmeasured(
            input,
            std::slice::from_ref(source),
            introduced_facts,
        )
        .and_then(|mut pairs| pairs.pop()) else {
            return Ok(None);
        };
        let mut proof = input.clone();
        let mut previous_bound = source;
        for bound in intermediate {
            check_verification_deadline()?;
            let Some(surface) = proof.structural_proposition_candidate(bound) else {
                return Ok(None);
            };
            let Some(scope) = attempt::candidate_outcome(
                proof
                    .driver()
                    .open_have_kernel(bound.clone(), surface.clone()),
            )?
            else {
                return Ok(None);
            };
            let Some(closed) =
                scope
                    .driver()
                    .try_float_bound_link(previous_bound, bound, &previous)?
            else {
                return Ok(None);
            };
            proof = closed.join()?;
            previous = surface;
            previous_bound = bound;
        }
        let Some(goal) = proof.goal() else {
            return Ok(None);
        };
        Self::try_float_bound_link(&proof, previous_bound, goal, &previous)
    }

    /// Close the small domain conjunction as ordinary checked `have` steps.
    /// In particular, `defined(cast)` is written as one term even though
    /// its lowered goal has two ordered bounds.
    fn try_bounded_arithmetic_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_bounded_arithmetic_closure");
        use crate::kernel::proof::arithmetic_special::{
            float_compound_bound_operand, float_finiteness_source, float_zero_product_premise,
            is_float_bound, positive_divisor_product_guards, promoted_right_shift_bound,
            shift_count_mask_requirements, shifted_one_bounds, shifted_one_widened_count_bound,
            signed_max_shift_count_bound, signed_product_guard_candidates,
            signed_shift_bound_mask_identity,
        };
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        if let Proposition::Or(left, right) = goal {
            return Self::try_distinct_constant_exclusion(search_input, left, right);
        }
        if let Some(requirements) = shift_count_mask_requirements(goal)
            && let Some((proof, _)) =
                Self::establish_arithmetic_bounds(search_input, &requirements, introduced_facts)?
        {
            return attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact));
        }
        if let Some(identity) = signed_shift_bound_mask_identity(goal)
            && let Some(equality) = search_input.structural_proposition_candidate(&identity)
            && let Some(scope) =
                attempt::candidate_outcome(search_input.driver().open_have(equality.clone()))?
            && let Some(closed) = scope
                .driver()
                .try_solve_closure_with_facts(introduced_facts)?
            && let Some(rewritten) = attempt::candidate_outcome(
                closed
                    .join()?
                    .driver()
                    .apply_step(ProofStep::Rewrite(equality)),
            )?
        {
            if let Some(closed) =
                attempt::candidate_outcome(rewritten.driver().apply_step(ProofStep::CloseByFact))?
            {
                return Ok(Some(closed));
            }
            if rewritten
                .goal()
                .is_some_and(|goal| signed_max_shift_count_bound(goal).is_some())
            {
                return Self::try_solve_closure_with_facts(&rewritten, introduced_facts);
            }
            return Ok(None);
        }
        if let Proposition::And(left, right) = goal
            && [left.as_ref(), right.as_ref()].iter().all(|leaf| {
                is_float_bound(leaf)
                    || promoted_right_shift_bound(leaf) == Some(true)
                    || signed_product_guard_candidates(leaf).next().is_some()
            })
        {
            let mut proof = search_input.clone();
            for leaf in [left, right] {
                let Some(surface) = proof.structural_proposition_candidate(leaf) else {
                    return Ok(None);
                };
                let Some(scope) = attempt::candidate_outcome(
                    proof
                        .driver()
                        .open_have_kernel(leaf.as_ref().clone(), surface),
                )?
                else {
                    return Ok(None);
                };
                let Some(closed) = scope
                    .driver()
                    .try_solve_closure_with_facts(introduced_facts)?
                else {
                    return Ok(None);
                };
                proof = closed.join()?;
            }
            return attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact));
        }

        if let Some(bound) = shifted_one_widened_count_bound(goal)
            && let Some(closed) =
                Self::try_close_after_arithmetic_bounds(search_input, &[bound], introduced_facts)?
        {
            return Ok(Some(closed));
        }

        'counts: for signed in [false, true] {
            let Some(bounds) = shifted_one_bounds(goal, signed) else {
                continue;
            };
            let Some((mut proof, _)) =
                Self::establish_arithmetic_bounds(search_input, &bounds, introduced_facts)?
            else {
                continue;
            };
            for bound in &bounds {
                if proof.facts().contains(bound) {
                    continue;
                }
                // Publish this exact count reading even if the execution
                // checker could already prove it through a different fact.
                let Some(surface) = proof.structural_proposition_candidate(bound) else {
                    continue 'counts;
                };
                let Some(materialized) = attempt::candidate_outcome(
                    proof
                        .driver()
                        .apply_step(have(surface, vec![ProofStep::CloseByFact])),
                )?
                else {
                    continue 'counts;
                };
                proof = materialized;
            }
            if let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
            {
                return Ok(Some(closed));
            }
        }
        if let Some(bound) = crate::kernel::search::ProofSearch::select_arithmetic_bound(
            search_input.facts().assumptions(),
            goal,
        ) {
            if let Some(count) = signed_max_shift_count_bound(goal) {
                if let Some(closed) = Self::try_signed_max_shift_bound(
                    search_input,
                    &bound,
                    &count,
                    introduced_facts,
                )? {
                    return Ok(Some(closed));
                }
                if let Some(closed) = Self::try_close_after_arithmetic_bounds(
                    search_input,
                    &[bound, count],
                    introduced_facts,
                )? {
                    return Ok(Some(closed));
                }
            } else {
                let source = Self::resolve_solve_premises_unmeasured(
                    search_input,
                    std::slice::from_ref(&bound),
                    introduced_facts,
                )
                .and_then(|mut pairs| pairs.pop().map(|(_, surface)| surface))
                .or_else(|| search_input.structural_proposition_candidate(&bound));
                let closed = if let Some(source) = source {
                    Self::try_float_bound_link(search_input, &bound, goal, &source)?
                } else {
                    Self::try_exact_float_bound_transfer(search_input, &bound, goal)?
                };
                if let Some(closed) = closed {
                    return Ok(Some(closed));
                }
            }
        }
        if let Some(bounds) = crate::kernel::search::ProofSearch::select_float_pair_bounds(
            search_input.facts().assumptions(),
            goal,
        ) && let Some(closed) =
            Self::try_selected_float_interval(search_input, goal, &bounds, introduced_facts)?
        {
            return Ok(Some(closed));
        }
        if let Some(bounds) = crate::kernel::search::ProofSearch::select_float_bound_chain(
            search_input.facts().assumptions(),
            goal,
        ) && let Some(closed) =
            Self::try_float_bound_chain(search_input, &bounds, introduced_facts)?
        {
            return Ok(Some(closed));
        }
        if let Some(source) =
            float_finiteness_source(goal).or_else(|| float_zero_product_premise(goal))
            && let Some((proof, _)) =
                Self::establish_arithmetic_bounds(search_input, &[source], introduced_facts)?
            && let Some(closed) =
                attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(closed));
        }
        if let Some(closed) = Self::try_float_finite_interval(search_input, goal, introduced_facts)?
        {
            return Ok(Some(closed));
        }
        let derived_requirements = [false, true]
            .into_iter()
            .filter_map(|swap| positive_divisor_product_guards(goal, swap))
            .chain(float_compound_bound_operand(goal).map(|bound| vec![bound]));
        for requirements in derived_requirements {
            if let Some(closed) = Self::try_close_after_arithmetic_bounds(
                search_input,
                &requirements,
                introduced_facts,
            )? {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    /// Continues smart closure after direct logical candidates have either
    /// missed or been deliberately rejected as non-checkable. When
    /// `exclude_exact_goal` is true, the atomic derivation query may not cite
    /// the goal's own ambient fact; every selected theorem step is still
    /// checked against this unchanged Proof.
    pub(in crate::surface::proof) fn try_solve_closure_after_direct(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_after_direct");
        let mut scope = attempt::search_scope("solve closure after direct candidates");
        let result = crate::surface::proof::ProofSearch::try_solve_closure_after_direct_with_facts(
            search_input,
            exclude_exact_goal,
            &[],
        )?;
        if result.is_some() {
            scope.succeed();
        }
        Ok(result)
    }

    pub(in crate::surface::proof) fn try_solve_closure_with_facts(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_with_facts");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return Err(search_input.step_error(
                "checked-only verification forbids close(); write its proof steps explicitly",
            ));
        }
        let mut scope = attempt::search_scope("solve closure with surfaces");
        // Prefer the whole `close()` closure, including computation, before
        // decomposing the goal or searching for another derivation.
        if let Some(proof) =
            attempt::candidate_outcome(search_input.driver().apply_step(ProofStep::CloseByFact))?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_direct_logical_closure(search_input)?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_direct_structural_closure_under_binders(
                search_input,
            )?
        {
            scope.succeed();
            return Ok(Some(proof));
        }
        let result = crate::surface::proof::ProofSearch::try_solve_closure_after_direct_with_facts(
            search_input,
            false,
            introduced_facts,
        )?;
        if result.is_some() {
            scope.succeed();
        }
        Ok(result)
    }

    pub(in crate::surface::proof) fn try_solve_closure_after_direct_with_facts(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_solve_closure_after_direct_with_facts");
        crate::surface::proof::ProofSearch::try_solve_closure_after_direct_with_facts_and_function_unfold(search_input,
            exclude_exact_goal,
            introduced_facts,
            true,
        )
    }

    pub(in crate::surface::proof) fn try_solve_closure_after_direct_with_facts_and_function_unfold(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
        introduced_facts: &[CitedPremise],
        allow_function_unfold: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery(
            "try_solve_closure_after_direct_with_facts_and_function_unfold",
        );
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            return Err(search_input.step_error(
                "checked-only verification forbids implicit solve; write its proof steps explicitly",
            ));
        }
        // A goal the facts refute outright has no proof here; every closer
        // below would only spend its budget failing to find one.
        if let Some(goal) = search_input.goal()
            && search_input.facts().refutes_equality_goal(goal)
        {
            return Ok(None);
        }
        let goal_spelling = search_input.goal_spelling();
        if let Some(member) = goal_spelling.as_ref().and_then(exact_zero_count_member) {
            // The kernel population law produces its own exact guard.
            // Check it as an ordinary bare application with solving off.
            if let Some(closed) =
                attempt::candidate_outcome(search_input.driver().apply_step_then_close(
                    ProofStep::ApplyTheorem(population_zero_application(member)),
                ))?
            {
                return Ok(Some(closed));
            }
        }
        if let Some(proof) = Self::try_recorded_allocation_alignment(search_input)? {
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_bounded_arithmetic_closure(search_input, introduced_facts)? {
            return Ok(Some(proof));
        }
        let goal_spelling = search_input.goal_spelling();
        if let (Some(surface_goal), Some(goal)) = (goal_spelling.as_ref(), search_input.goal()) {
            // A stated positive bound refutes equality to zero. Use the
            // same checked split and rewrite as disjunctive word bounds.
            if matches!(
                surface_goal,
                SyntaxProposition::Comparison {
                    operator: ComparisonOperator::NotEqual,
                    ..
                }
            ) && let Some((
                MachineIntegerType::Int64 | MachineIntegerType::UInt64,
                CompareRelation::Equal,
                [left, right],
                false,
            )) = goal.machine_comparison_operands()
            {
                // Equality erases signedness. Select an actual strict order at
                // either reading of the same words and use its own spelling.
                for (word, zero) in [(left, right), (right, left)] {
                    if !is_zero_word64(zero) {
                        continue;
                    }
                    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
                        for (op, operands) in [
                            (CompareRelation::GreaterThan, [word, zero]),
                            (CompareRelation::LessThan, [zero, word]),
                        ] {
                            check_verification_deadline()?;
                            let bound = Proposition::condition_is(
                                StoredConditionTerm::machine_compare(format, op, operands),
                                true,
                            );
                            if search_input.facts().assumptions().states_required_goal(&bound)
                                && crate::kernel::proof::arithmetic_special::word_order_excludes_literal(goal, &bound)
                                && let Some(pairs) = Self::resolve_solve_premises_unmeasured(search_input, std::slice::from_ref(&bound), introduced_facts)
                                && let [pair] = pairs.as_slice()
                                && let Some(proof) = Self::try_word_order_exclusion_case(search_input, &CitedPremise::from_pair(pair))
                            {
                                return Ok(Some(proof));
                            }
                        }
                    }
                }
            }
        }
        if let Some(goal) = search_input.goal()
            && !(exclude_exact_goal && search_input.facts().contains(goal))
            && let Some(chain) = crate::kernel::search::ProofSearch::signed_order_chain_premises(
                search_input.facts().assumptions(),
                goal,
            )
            // Short paths have their own checked rules.
            && chain.len() > 2
            && let Some(pairs) = Self::resolve_solve_premises_unmeasured(
                search_input,
                &chain,
                introduced_facts,
            )
        {
            let premises = pairs
                .into_iter()
                .map(|(kernel, spelling)| CitedPremise { kernel, spelling })
                .collect::<Vec<_>>();
            if !matches!(search_input.context.as_ref(), ProofContext::Pure(_))
                && let Some(closed) = Self::close_selected_signed_order(search_input, &premises)
            {
                return Ok(Some(closed));
            }
            if let Some(closed) = attempt::candidate_outcome(Self::try_integer_composition_using(
                search_input,
                &premises,
            ))?
            .flatten()
            {
                return Ok(Some(closed));
            }
        }
        // A separating conjunction already states its structural proof tree.
        // Decompose it before selecting ambient arithmetic/history candidates;
        // each child still runs ordinary solve and emits ordinary library steps.
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(proof) = Self::try_resource_star_separation_closure(
                search_input,
                surface_goal,
                introduced_facts,
            )?
        {
            return Ok(Some(proof));
        }
        // Prefer ordinary equalities between resource descriptors to a
        // historical transport of the whole separation proposition.
        if let Some(proof) = Self::try_resource_descriptor_rewrite_closure(search_input)? {
            return Ok(Some(proof));
        }
        // Restrict a current separation fact before trying historical
        // transport. The library application records both containment
        // premises for replay.
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(proof) = Self::try_resource_separation_restriction_closure(
                search_input,
                surface_goal,
                introduced_facts,
                false,
            )?
        {
            return Ok(Some(proof));
        }
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(proof) =
                Self::try_resource_contains_chain_closure(search_input, surface_goal)?
        {
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_ordinary_viewability_restriction_closure(search_input, None)
        {
            return Ok(Some(proof));
        }
        // Plain solve and recursive logical closure share the same memory
        // strategies. A structural child must not lose read-over-write or
        // explicit frame transport merely because it was reached by `both`.
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface) = goal_spelling.as_ref()
            && let Some(proof) =
                crate::surface::proof::ProofSearch::try_cell_frame_transport_closure(
                    search_input,
                    surface,
                )?
        {
            return Ok(Some(proof));
        }
        // A goal that reads stored cells is first tried over the stored
        // values, the goal the search saw before reads kept their version
        // names; the full search over the reads follows only when that
        // misses.
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_stored_value_goal(search_input)?
        {
            return Ok(Some(proof));
        }
        // The uint32 lemmas state the wrapping steps of a `uint32` order, so
        // a goal of one of their shapes is closed by naming the lemma, from
        // the exact premise it requires.
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_unsigned_order_step(search_input)
        {
            return Ok(Some(proof));
        }
        // Population bounds are arithmetic on the authority's count, even
        // when that count shares a carrier with a C field. Try its indexed
        // bounds before searching memory equalities and recorded states.
        // Compound signed orders likewise select indexed bounds before
        // spelling historical aliases, including terminal outcomes with
        // many earlier clauses. Simple terminal comparisons retain their
        // result-aware rewrites and named-rule routes first.
        let goal_spelling = search_input.goal_spelling();
        let population_count_comparison = matches!(
            goal_spelling.as_ref(),
            Some(
                SyntaxProposition::Comparison {
                    left: SyntaxTerm::ResourceCount(_),
                    ..
                } | SyntaxProposition::Comparison {
                    right: SyntaxTerm::ResourceCount(_),
                    ..
                }
            )
        );
        let word_order = matches!(
            search_input
                .goal()
                .and_then(Proposition::machine_comparison_kind),
            Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                CompareRelation::LessThan
                    | CompareRelation::LessEqual
                    | CompareRelation::GreaterThan
                    | CompareRelation::GreaterEqual,
                _,
            ))
        );
        let goal_spelling = search_input.goal_spelling();
        let compound_signed_order = word_order
            && matches!(
                goal_spelling.as_ref(),
                Some(SyntaxProposition::Comparison { left, right, .. })
                    if [left, right].into_iter().any(|term| matches!(
                        term,
                        SyntaxTerm::Add(..)
                            | SyntaxTerm::Subtract(..)
                            | SyntaxTerm::Multiply(..)
                    ))
            );
        let indexed_arithmetic_tried = population_count_comparison
            || compound_signed_order
            || (search_input.focused_outcome_data().is_none() && word_order);
        if indexed_arithmetic_tried
            && let Some(proof) = crate::instrumentation::measure_operation(
                "surface",
                "solve closure",
                "solve closure: indexed bounds",
                || {
                    crate::surface::proof::ProofSearch::try_execution_signed_arithmetic(
                        search_input,
                    )
                },
            )
        {
            return Ok(Some(proof));
        }
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_equality_from_opposite_bounds(search_input)
        {
            return Ok(Some(proof));
        }
        // Try direct Integer identities even when an unfold refreshed the goal.
        if search_input.goal().is_some_and(|goal| {
            integer_affine_claim(goal).is_some() && normalizes_context_free(goal)
        }) && let Some(closed) = Self::try_local_checked_closure(search_input, Some(Vec::new()))?
        {
            return Ok(Some(closed));
        }
        if let Some(proof) = Self::try_goal_conditional_closure(search_input) {
            return Ok(Some(proof));
        }
        // Close an indexed equality rewrite before deriving a longer
        // arithmetic proof of the same fact. Connected chains still wait
        // until selected arithmetic has had the goal.
        let direct_rewrite = crate::instrumentation::measure_operation(
            "surface",
            "solve closure",
            "solve closure: goal equality rewrite",
            || {
                Ok::<_, ClickError>(
                    crate::surface::proof::ProofSearch::try_indexed_direct_equality_rewrite(
                        search_input,
                        exclude_exact_goal,
                    ),
                )
            },
        )?;
        let chain_rewrites = match direct_rewrite {
            std::ops::ControlFlow::Break(Some(rewritten)) => return Ok(Some(rewritten)),
            std::ops::ControlFlow::Break(None) => false,
            std::ops::ControlFlow::Continue(()) => true,
        };
        let rewrite_chain = |allow_unfold| {
            crate::instrumentation::measure_operation(
                "surface",
                "solve closure",
                "solve closure: goal equality rewrite",
                || Self::try_connected_goal_equality_chain_closure(search_input, allow_unfold),
            )
        };
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(proof) =
                Self::try_selected_unchanged_load_forall_goal(search_input, surface_goal)
        {
            return Ok(Some(proof));
        }
        // At a loop back edge, a bounded read can be restored from the
        // iteration-entry bound and a separately proved pointwise equality.
        // Construct only this certificate and let the ordinary driver check
        // every introduction, instantiation, and rewrite.
        let goal_spelling = search_input.goal_spelling();
        if let Some(context) = search_input.execution_context()
            && let Some(loop_context) = &context.constants.invariant_body_context
            && let Some(selector) = &loop_context.iteration_entry_selector
            && let Some(
                surface_goal @ SyntaxProposition::ForAll {
                    click_type,
                    name,
                    written_name,
                    body,
                },
            ) = goal_spelling.as_ref()
            && let SyntaxProposition::Implies(guard, bounded) = body.as_ref()
            && let SyntaxProposition::And(lower, upper) = bounded.as_ref()
            && let (
                SyntaxProposition::Comparison {
                    right: lower_read,
                    operator: ComparisonOperator::LessEqual,
                    ..
                },
                SyntaxProposition::Comparison {
                    left: upper_read,
                    operator: ComparisonOperator::LessThan,
                    ..
                },
            ) = (lower.as_ref(), upper.as_ref())
            && lower_read == upper_read
        {
            let old_read = SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(lower_read.clone()),
            };
            let quantified = |body| SyntaxProposition::ForAll {
                click_type: click_type.clone(),
                name: name.clone(),
                written_name: written_name.clone(),
                body: Box::new(body),
            };
            let entry_bound = SyntaxProposition::At {
                selector: selector.clone(),
                proposition: Box::new(surface_goal.clone()),
            };
            let same_read = quantified(SyntaxProposition::Implies(
                guard.clone(),
                Box::new(SyntaxProposition::Comparison {
                    left: old_read.clone(),
                    operator: ComparisonOperator::Equal,
                    right: lower_read.clone(),
                }),
            ));
            let argument =
                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone().into()));
            // Both quantified statements are new claims about a different
            // memory state. Read them where the introduced index is bound.
            let at_entry = || -> Result<Proof<'a>, ClickError> {
                let first = search_input.driver().apply_step(ProofStep::Intro)?;
                let second = first.driver().apply_step(ProofStep::Intro)?;
                let mut proof = second.clone();
                for step in [
                    ProofStep::Instantiate {
                        quantified: entry_bound,
                        arguments: vec![argument.clone()],
                    },
                    ProofStep::Instantiate {
                        quantified: same_read,
                        arguments: vec![argument],
                    },
                    ProofStep::Rewrite(SyntaxProposition::Comparison {
                        left: lower_read.clone(),
                        operator: ComparisonOperator::Equal,
                        right: old_read,
                    }),
                ] {
                    proof = proof.driver().apply_step(step)?;
                }
                if !proof.focused_discharged() {
                    proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
                }
                let proof = first.finish_generated_intro(&second, proof)?;
                search_input.finish_generated_intro(&first, proof)
            };
            if let Some(proof) = attempt::candidate_outcome(at_entry())? {
                return Ok(Some(proof));
            }
        }
        // A written conjunction is split before any whole-goal derivation,
        // rewrite, transport, or instantiation strategy below runs over it.
        // Each of those costs work in the ambient facts per attempt, and on
        // a conjunction chain the structural recursion would otherwise
        // repeat them on every suffix of the chain before reaching its
        // leaves, which is quadratic in the chain. Each conjunct still gets
        // the complete closure, including these strategies, and the
        // whole-goal strategies still run, unchanged, when the split misses.
        if let Some(flat) = crate::surface::proof::ProofSearch::try_flat_solve_conjunction(
            search_input,
            introduced_facts,
        )? {
            return Ok(Some(flat));
        }
        let goal_spelling = search_input.goal_spelling();
        let structural_tried = if let Some(surface_goal) = goal_spelling.as_ref()
            && matches!(search_input.goal(), Some(Proposition::And(_, _)))
            // A machine guard can raise as two comparisons. Prefer its
            // indexed domain theorem before splitting the conjunction.
            && !search_input.goal().is_some_and(scalar_arithmetic_guard)
            && surface_logical_children(surface_goal, true).is_some()
        {
            if let Some(structural) = crate::instrumentation::measure_operation(
                "surface",
                "solve closure",
                "solve closure: structural",
                || {
                    crate::surface::proof::ProofSearch::try_structural_solve_closure_with_facts(
                        search_input,
                        surface_goal,
                        introduced_facts,
                    )
                },
            )? {
                return Ok(Some(structural));
            }
            true
        } else {
            false
        };
        // A constructor-disjoint guard needs only its indexed model equation.
        // Refute it before the whole implication's connected memory facts are
        // selected and given historical source spellings.
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_constructor_guard_refutation(search_input)?
        {
            return Ok(Some(closed));
        }
        // Retain the selected premises for the anchored fallbacks. The proof
        // is unchanged by a declined candidate, so repeating derivation
        // discovery here would perform the same search a second time.
        let mut anchored_pairs = Vec::new();
        let atomic = (|| {
            let (goal, derivation) =
                crate::surface::proof::ProofSearch::selected_solve_derivation_plan(
                    search_input,
                    exclude_exact_goal,
                )?;
            // A derivation that records the exact path it used names its
            // own premises. Spell only those first: the selection it ran in
            // holds every fact connected to the goal's variables, and
            // spelling them all costs work in the path's length for a
            // closer that cites one or two.
            let cited_pairs = derivation.recorded_path_premises().and_then(|cited| {
                crate::surface::proof::ProofSearch::resolve_solve_premises(
                    search_input,
                    &cited,
                    introduced_facts,
                )
                .filter(|pairs| pairs.len() == cited.len())
            });
            if let Some(pairs) = &cited_pairs
                && let Some(closed) =
                    crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                        search_input,
                        &goal,
                        &derivation,
                        pairs,
                    )
            {
                return Some(closed);
            }
            // A derivation that only selects a disjunct proves nothing the
            // atomic closers below can check: its premises belong to that
            // disjunct, which the structural closure proves on its own goal.
            if derivation.disjunction_choice().is_some() {
                return None;
            }
            anchored_pairs = crate::surface::proof::ProofSearch::resolve_solve_premises(
                search_input,
                &derivation.context_premises(),
                introduced_facts,
            )?;
            let premise_pairs = &anchored_pairs;
            // This rule constructs its checked nonnegative scope directly.
            // Avoid a speculative generic candidate for this same predecessor
            // goal before constructing that scope.
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_selected_predecessor_upper_bound(
                    search_input,
                    &goal,
                    premise_pairs,
                )
            {
                return Some(closed);
            }
            // The same derivation already failed to check over the premises
            // it cites; the wider context does not translate it either.
            let goal_spelling = search_input.goal_spelling();
            let typed_atomic =
                match crate::surface::proof::ProofSearch::extract_special_conjunct_premises(
                    search_input,
                    &derivation,
                    premise_pairs,
                ) {
                    Ok(Some(extracted)) if extracted.is_complete() => Some(extracted),
                    _ if cited_pairs.is_some() => None,
                    Ok(Some(extracted)) => {
                        crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                            &(extracted),
                            &goal,
                            &derivation,
                            premise_pairs,
                        )
                    }
                    Ok(None) | Err(()) => {
                        crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                            search_input,
                            &goal,
                            &derivation,
                            premise_pairs,
                        )
                    }
                };
            typed_atomic
                .or_else(|| {
                    crate::surface::proof::ProofSearch::try_selected_pointer_inequality_rewrite(
                        search_input,
                        &goal,
                        premise_pairs,
                    )
                })
                .or_else(|| {
                    crate::surface::proof::ProofSearch::try_premise_equality_chain_closure(
                        search_input,
                        premise_pairs,
                        RewriteClosers::Selected,
                    )
                    .ok()
                    .flatten()
                })
                .or_else(|| {
                    crate::surface::proof::ProofSearch::try_selected_constant_bound_weakening(
                        search_input,
                        &goal,
                        &derivation,
                    )
                })
                .or_else(|| {
                    goal_spelling.as_ref().and_then(|surface_goal| {
                        Self::try_selected_forall_goal(
                            search_input,
                            &goal,
                            surface_goal,
                            premise_pairs,
                        )
                    })
                })
                .or_else(|| {
                    crate::surface::proof::ProofSearch::try_selected_forall_instantiation(
                        search_input,
                        &goal,
                        premise_pairs,
                    )
                })
                .or_else(|| {
                    crate::surface::proof::ProofSearch::try_selected_disjunction_cases(
                        search_input,
                        premise_pairs,
                    )
                })
        })();
        check_verification_deadline()?;
        if let Some(atomic) = atomic {
            return Ok(Some(atomic));
        }
        if matches!(search_input.context.as_ref(), ProofContext::Pure(_)) {
            for (kernel, surface) in &anchored_pairs {
                let opposite = match kernel {
                    Proposition::ConditionIs(condition, truth) => {
                        Proposition::condition_is(condition.clone(), !truth)
                    }
                    proposition => Proposition::Not(Box::new(proposition.clone())),
                };
                if (search_input.facts().holds_false()
                    || search_input.facts().contains(&opposite)
                    || order_claim_forms(&opposite)
                        .iter()
                        .any(|form| search_input.facts().contains(form))
                    || normalizes_context_free_leaf(&opposite))
                    && let Some(closed) = attempt::candidate_outcome(Self::close_refuted_fact(
                        search_input,
                        &CitedPremise {
                            kernel: kernel.clone(),
                            spelling: surface.clone(),
                        },
                    ))?
                {
                    return Ok(Some(closed));
                }
            }
        }
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(goal) = search_input.goal()
            && !anchored_pairs.is_empty()
        {
            let kernels = anchored_pairs
                .iter()
                .map(|(kernel, _)| kernel.clone())
                .collect::<Vec<_>>();
            // The bounded affine planner first, then simplex for a bound
            // that needs more of the selected premises than it combines.
            for engine in [
                ArithmeticEngine::IntegerAffine,
                ArithmeticEngine::IntegerRefutation,
            ] {
                let Some(plan) = plan_arithmetic(engine, goal, &kernels)
                    .and_then(ArithmeticPlan::integer_affine)
                else {
                    continue;
                };
                if let Some(proof) = attempt::candidate_outcome(Self::apply_integer_composition(
                    search_input,
                    &plan,
                    &anchored_pairs,
                    surface_goal,
                    &[],
                ))?
                .flatten()
                {
                    return Ok(Some(proof));
                }
            }
            check_verification_deadline()?;
        }
        if let Some(anchored) =
            crate::surface::proof::ProofSearch::try_outcome_anchored_order_transitivity(
                search_input,
                &anchored_pairs,
            )
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_outcome_anchored_increment_order(
                    search_input,
                    &anchored_pairs,
                )
            })
        {
            return Ok(Some(anchored));
        }
        // An arithmetic goal the cheap derivations above missed goes to
        // `arithmetic` from premises it selects, before the rewrite, unfold
        // and transport strategies below spend their work in the context's
        // facts.
        if let Some(proof) =
            crate::surface::proof::ProofSearch::try_arithmetic_with_selected_premises(search_input)?
        {
            return Ok(Some(proof));
        }
        if chain_rewrites && let Some(rewritten) = rewrite_chain(allow_function_unfold)? {
            return Ok(Some(rewritten));
        }
        // Indexed rewrite planning uses Option for an ordinary candidate
        // miss; preserve an exhausted budget before trying another closer.
        check_verification_deadline()?;
        if allow_function_unfold
            && let Some(rewritten) =
                crate::surface::proof::ProofSearch::try_introduced_equality_then_function_unfold_closure(search_input, introduced_facts)?
        {
            return Ok(Some(rewritten));
        }
        // A recursive call over constants: evaluate it one level at a time.
        if allow_function_unfold
            && let Some(evaluated) =
                crate::surface::proof::ProofSearch::try_ground_recursion_closure(
                    search_input,
                    introduced_facts,
                )?
        {
            return Ok(Some(evaluated));
        }
        // A goal over a value a fact equates to a constructor, as a proof
        // `match` arm's case states it: evaluate from a rewrite.
        if allow_function_unfold
            && search_input
                .facts()
                .assumptions()
                .has_algebraic_constructor_facts()
            && let Some(rewritten) =
                crate::surface::proof::ProofSearch::try_constructor_evaluation_closure(
                    search_input,
                    introduced_facts,
                )?
        {
            return Ok(Some(rewritten));
        }
        let goal_spelling = search_input.goal_spelling();
        if !super::selected_arithmetic::machine_equality_bridge_active()
            && let Some(target) = goal_spelling.as_ref()
            && let Some(proof) = Self::try_store_read_rewrite(search_input, target)?
        {
            return Ok(Some(proof));
        }
        if let Some(proof) =
            Self::try_selected_load_equality_bridge(search_input, introduced_facts)?
        {
            return Ok(Some(proof));
        }
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(proof) = crate::surface::proof::ProofSearch::try_state_transport_closure(
                search_input,
                surface_goal,
            )?
        {
            return Ok(Some(proof));
        }
        if let Some(instantiated) =
            crate::surface::proof::ProofSearch::try_indexed_forall_instantiation(search_input)
        {
            return Ok(Some(instantiated));
        }
        if let Some(defined) =
            crate::surface::proof::ProofSearch::try_signed_definedness_closure(search_input)?
        {
            return Ok(Some(defined));
        }
        if let Some(eliminated) =
            crate::surface::proof::ProofSearch::try_disjunctive_syllogism_closure(search_input)
        {
            return Ok(Some(eliminated));
        }
        if let Some(guarded) =
            crate::surface::proof::ProofSearch::try_guarded_consequent_closure(search_input)?
        {
            return Ok(Some(guarded));
        }
        // The atomic helpers still classify their internal candidate misses
        // as `Option`; surface a deadline that fired inside them here rather
        // than continuing into structural search with it exceeded.
        check_verification_deadline()?;
        let goal_spelling = search_input.goal_spelling();
        if goal_spelling.as_ref().is_none()
            && matches!(search_input.goal(), Some(Proposition::And(_, _)))
        {
            return crate::surface::proof::ProofSearch::try_structural_and_solve_closure(
                search_input,
                introduced_facts,
            );
        }
        let goal_spelling = search_input.goal_spelling();
        let Some(surface_goal) = goal_spelling.as_ref().cloned() else {
            return Ok(None);
        };
        if let Some(enumerated) = crate::surface::proof::ProofSearch::try_finite_forall_enumeration(
            search_input,
            &surface_goal,
        )? {
            return Ok(Some(enumerated));
        }
        // A pure goal that its own signed bounds already decide gets the one
        // checked arithmetic step, not a case split over those same
        // bounds. The certificate reads the goal's own bound buckets and
        // emits a single leaf, while the split searches for a pivot and then
        // owes a proof on each arm — including a dead arm closed only by a
        // contradiction between the pivot and a premise. Keep this ahead of
        // the split so the cheaper, smaller expansion wins whenever it
        // applies; the split still runs for everything the certificate
        // declines.
        if let Some(arithmetic) =
            crate::surface::proof::ProofSearch::try_pure_signed_arithmetic(search_input)
        {
            return Ok(Some(arithmetic));
        }
        if let Some(split) = crate::surface::proof::ProofSearch::try_upper_bound_split_closure(
            search_input,
            introduced_facts,
        )? {
            return Ok(Some(split));
        }
        // Enter logical binders before looking for function applications.
        // An application below `forall (x)` cannot be checked until `intro`
        // has associated the surface name `x` with its fresh kernel variable.
        // The recursive structural call retains that checked `Intro` step and
        // then discovers applications in the now-focused body goal.
        // An early structural candidate already tried the same closure;
        // no proof step has been applied since, so it would miss again.
        if !structural_tried
            && let Some(structural) = crate::instrumentation::measure_operation(
                "surface",
                "solve closure",
                "solve closure: structural",
                || {
                    crate::surface::proof::ProofSearch::try_structural_solve_closure_with_facts(
                        search_input,
                        &surface_goal,
                        introduced_facts,
                    )
                },
            )?
        {
            return Ok(Some(structural));
        }
        if allow_function_unfold
            && let Some(unfolded) =
                crate::surface::proof::ProofSearch::try_function_unfold_solve_closure(
                    search_input,
                    introduced_facts,
                )?
        {
            return Ok(Some(unfolded));
        }
        if let Some(appended) =
            crate::surface::proof::ProofSearch::try_range_fold_append_closure(search_input)?
        {
            return Ok(Some(appended));
        }
        // A Special fact such as `aligned(p + i, 8)` is not generally a
        // solve-derivation: the kernel's pointer rule consumes a matching
        // alignment/relation fact directly. Use the selected pairs when
        // `deduce` supplied them; otherwise recover only typed Special
        // candidates from the recorded Surface map for generic `close()`.
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(goal) = search_input.goal()
        {
            let special_pairs = if !anchored_pairs.is_empty() {
                anchored_pairs.clone()
            } else {
                let Some(surface_facts) = search_input.context_surface_propositions() else {
                    return Ok(None);
                };
                search_input
                    .facts()
                    .special_candidates_mentioning(goal)
                    .into_iter()
                    .filter(|premise| {
                        if let Some(kind) = premise.machine_comparison_kind() {
                            return kind
                                == (MachineIntegerType::Int64, CompareRelation::Equal, true);
                        }
                        if let Proposition::ConditionIs(field, truth) = premise
                            && field.operand_view().float_predicate().is_some()
                        {
                            return *truth && field.operand_view().float_classification().is_some();
                        }
                        matches!(premise, Proposition::ConditionIs(field, true) if field.is_pointer_equality())
                    })
                    .chain(crate::kernel::search::ProofSearch::select_arithmetic_bound(
                        search_input.facts().assumptions(),
                        goal,
                    ))
                    .filter_map(|premise| {
                        crate::surface::proof::ProofSearch::available_surface_fact(
                            search_input,
                            surface_facts,
                            &premise,
                        )
                        .map(|surface| (premise.clone(), surface))
                    })
                    .collect::<Vec<_>>()
            };
            let kernels = special_pairs
                .iter()
                .map(|(kernel, _)| kernel.clone())
                .collect::<Vec<_>>();
            if let Some(plan) = plan_arithmetic(ArithmeticEngine::Special, goal, &kernels)
                .and_then(ArithmeticPlan::special)
            {
                let certificate = special_plan_to_surface(&plan, &special_pairs, surface_goal);
                let signed_width = certificate.nodes.iter().find_map(|n| {
                    if let SpecialArithmeticNode::SignedDefined { width, .. } = n {
                        Some(*width)
                    } else {
                        None
                    }
                });
                if let Some(width) = signed_width {
                    if let Some(proof) = Self::try_signed_definedness_bounds(
                        search_input,
                        width,
                        special_pairs.iter().map(CitedPremise::from_pair).collect(),
                    )? {
                        return Ok(Some(proof));
                    }
                } else if let Some(proof) =
                    Self::apply_specialized_composition(search_input, &certificate)?
                {
                    return Ok(Some(proof));
                }
            }
        }
        // Signed arithmetic over the selected premises is the final
        // fallback. All established equality, transport, quantifier,
        // structural, and function-unfold routes must get first choice so
        // their selected proof steps remain visible in expansion. Population
        // comparisons already tried indexed bounds before memory rewriting;
        // pure arithmetic ran ahead of the case split it would hide behind.
        let goal_spelling = search_input.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && let Some(goal) = search_input.goal()
            && !anchored_pairs.is_empty()
            && let Some(plan) = plan_arithmetic(
                ArithmeticEngine::SignedInt32,
                goal,
                &anchored_pairs
                    .iter()
                    .map(|(kernel, _)| kernel.clone())
                    .collect::<Vec<_>>(),
            )
            .and_then(ArithmeticPlan::signed_int32)
            && let Ok(Some(proof)) = Self::apply_signed_interval_composition(
                search_input,
                &plan,
                &anchored_pairs,
                surface_goal,
            )
        {
            return Ok(Some(proof));
        }
        if !indexed_arithmetic_tried
            && let Some(arithmetic) = crate::instrumentation::measure_operation(
                "surface",
                "solve closure",
                "solve closure: indexed bounds",
                || {
                    crate::surface::proof::ProofSearch::try_execution_signed_arithmetic(
                        search_input,
                    )
                },
            )
        {
            return Ok(Some(arithmetic));
        }
        // The pure signed certificate already ran above on this same proof
        // state; repeating it here would redo identical work for an
        // identical answer.
        check_verification_deadline()?;
        Ok(None)
    }

    /// Select signed bounds only from the goal variables' persistent buckets.
    /// This is a smart query; the resulting certificate checks every premise.
    pub(in crate::surface::proof) fn try_pure_signed_arithmetic(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_pure_signed_arithmetic");
        let ProofContext::Pure(context) = search_input.context.as_ref() else {
            return None;
        };
        crate::surface::proof::ProofSearch::try_indexed_signed_arithmetic(
            search_input,
            &context.theorem_context.surface_requirements,
        )
    }

    /// The same indexed bound selection on an execution proof: at function
    /// exit, at a statement frontier, or inside a loop phase, so solve reads a
    /// variable's bounds the same way wherever it runs. A bound can also be
    /// the negation of a branch condition. A goal that is itself an available
    /// fact is left to `close()`. Pre-return signed orders and population
    /// bounds run before broad premise raising, preferring named rules on
    /// the selected premises; other goals retain the final fallback.
    pub(in crate::surface::proof) fn try_execution_signed_arithmetic(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_execution_signed_arithmetic");
        let goal = search_input.goal()?;
        if std::iter::once(goal.clone())
            .chain(condition_polarity_forms(goal))
            .any(|form| search_input.facts().contains(&form))
        {
            return None;
        }
        let surfaces = match search_input.context.as_ref() {
            ProofContext::Pure(_) => return None,
            ProofContext::FixedState(context) => context.surface_propositions,
            ProofContext::Execution(_) => match search_input.focused_outcome_data() {
                Some(data) => &data.surface_propositions,
                None => &search_input.execution()?.surface_propositions,
            },
        };
        crate::surface::proof::ProofSearch::try_indexed_signed_arithmetic(search_input, surfaces)
    }

    /// An equality of two machine integers from the two opposite order facts
    /// on them, `l <= r` and `r <= l` in any spelling: an `arithmetic()
    /// using` step citing just those two facts. The signed `int32` order has
    /// its own named rules; this covers `uint32` and both 64-bit orders, which
    /// the atomic derivation does not combine into an equality. Each
    /// candidate fact is one exact index lookup per spelling, so the route
    /// costs a fixed number of lookups per goal.
    pub(in crate::surface::proof) fn try_equality_from_opposite_bounds(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_equality_from_opposite_bounds");
        // Each candidate is the two opposite orders, each with whether it
        // holds of every value: `0 <= x` in an unsigned order, which no
        // fact states and the step's own range reasoning supplies.
        let (format, CompareRelation::Equal, [left, right], true) =
            search_input.goal()?.machine_comparison_operands()?
        else {
            return None;
        };
        let pair = |order| {
            let bound = |a: MachineOperandView<'_>, b| {
                let automatic = match order {
                    MachineIntegerType::UInt32 | MachineIntegerType::UInt64 => {
                        a.word32_constant() == Some(0) || a.uint64_constant() == Some(0)
                    }
                    _ => false,
                };
                (
                    StoredConditionTerm::machine_compare(order, CompareRelation::LessEqual, [a, b]),
                    automatic,
                )
            };
            (bound(left, right), bound(right, left))
        };
        let pairs = match format {
            MachineIntegerType::Int32 | MachineIntegerType::UInt32 => {
                vec![pair(MachineIntegerType::UInt32)]
            }
            MachineIntegerType::Int64 => vec![
                pair(MachineIntegerType::Int64),
                pair(MachineIntegerType::UInt64),
            ],
            _ => return None,
        };
        let available = |condition: crate::kernel::StoredConditionTerm| {
            let fact = Proposition::condition_is(condition, true);
            std::iter::once(fact.clone())
                .chain(crate::surface::proof::order_claim_forms(&fact))
                .find(|form| search_input.facts().contains(form))
        };
        let surfaces = match search_input.context.as_ref() {
            ProofContext::Pure(_) => None,
            ProofContext::FixedState(context) => Some(context.surface_propositions),
            ProofContext::Execution(_) => match search_input.focused_outcome_data() {
                Some(data) => Some(&data.surface_propositions),
                None => Some(&search_input.execution()?.surface_propositions),
            },
        };
        for ((lower, lower_total), (upper, upper_total)) in pairs {
            let mut facts = Vec::new();
            let mut missing = false;
            for (condition, total) in [(lower, lower_total), (upper, upper_total)] {
                match available(condition) {
                    Some(fact) => facts.push(fact),
                    None if total => {}
                    None => missing = true,
                }
            }
            if missing || facts.is_empty() {
                continue;
            }
            let spelled = facts
                .iter()
                .map(|fact| match surfaces {
                    Some(surfaces) => crate::surface::proof::ProofSearch::available_surface_fact(
                        search_input,
                        surfaces,
                        fact,
                    )
                    .or_else(|| search_input.raised_comparison_surface(fact)),
                    None => search_input.raised_comparison_surface(fact),
                })
                .collect::<Option<Vec<_>>>();
            if let Some(spelled) = spelled {
                let cited = CitedPremise::pairs(facts, spelled);
                let goal_spelling = search_input.goal_spelling();
                if goal_spelling.as_ref().is_none() {
                    // The order law's written operands also name its equality
                    // conclusion, even for a generated outcome obligation.
                    let SyntaxProposition::Comparison { left, right, .. } =
                        surface_comparison_with_anchored_operands(&cited[0].spelling)
                    else {
                        continue;
                    };
                    let equality = SyntaxProposition::Comparison {
                        left,
                        operator: ComparisonOperator::Equal,
                        right,
                    };
                    // Use the first *available* order, which can be
                    // mirrored or the second bound when zero is implicit.
                    // Its spelling and our equality must agree on the sides.
                    let Some((order, _, operands, _)) =
                        cited[0].kernel.machine_comparison_operands()
                    else {
                        continue;
                    };
                    let claim = Proposition::condition_is(
                        StoredConditionTerm::written_machine_comparison(
                            CompareRelation::Equal.fact_format(order),
                            CompareRelation::Equal,
                            operands,
                        ),
                        true,
                    );
                    let Ok(scope) = search_input.driver().open_have_kernel(claim, equality) else {
                        continue;
                    };
                    if let Some(closed) = scope.driver().try_deduce_from(&cited)
                        && let Ok(joined) = closed.join()
                        && let Ok(closed) = joined.driver().apply_step(ProofStep::CloseByFact)
                    {
                        return Some(closed);
                    }
                } else if let Ok(proof) = Self::apply_cited_arithmetic(search_input, &cited) {
                    return Some(proof);
                }
            }
        }
        None
    }

    /// The facts the indexed signed arithmetic route plans over: the bounds
    /// reachable from the goal's variables, and with `with_equalities` the
    /// equalities naming them too, followed to their own variables. Each
    /// visited variable costs its indexed bound entries and, with
    /// equalities, one indexed lookup of the facts that mention it.
    pub(in crate::surface::proof) fn indexed_arithmetic_premises(
        search_input: &Proof<'a>,
        goal: &Proposition,
        with_equalities: bool,
    ) -> (Vec<Proposition>, bool) {
        #[cfg(test)]
        crate::kernel::search::record_discovery("indexed_arithmetic_premises");
        let mut available = BTreeSet::new();
        let mut has_equalities = false;
        let mut visited = BTreeSet::new();
        let unsigned_goal = crate::surface::checking::is_unsigned_order_goal(goal);
        // Count lowering can leave a read expression where the bounds index
        // names its registered load variable. Seed from that canonical value,
        // not from variables in the read's address or memory state.
        let canonical_goal = crate::kernel::canonical_condition_fact(goal);
        let mut pending = crate::kernel::proposition_variables(&canonical_goal)
            .into_iter()
            .collect::<std::collections::VecDeque<_>>();
        while let Some(variable) = pending.pop_front() {
            if visited.len() == MAX_BOUND_VARIABLES {
                break;
            }
            if !visited.insert(variable) {
                continue;
            }
            let assumptions = search_input.facts().assumptions();
            let term = crate::kernel::KernelTerm::variable(
                crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
                variable,
            );
            // A `uint32` goal's bounds are `uint32` orders, filed in their
            // own index.
            let entries = assumptions
                .signed_order_bound_views(MachineOperandView::Shared(&term))
                .map(|entry| (MachineIntegerType::Int32, entry))
                .chain(
                    unsigned_goal
                        .then(|| {
                            assumptions.uint32_order_bound_views(MachineOperandView::Shared(&term))
                        })
                        .into_iter()
                        .flatten()
                        .map(|entry| (MachineIntegerType::UInt32, entry)),
                )
                .collect::<Vec<_>>();
            for (format, (endpoint, other, strict, forward)) in entries {
                let (left, right) = if forward {
                    (endpoint, other)
                } else {
                    (other, endpoint)
                };
                let condition = StoredConditionTerm::written_machine_comparison(
                    format,
                    if strict {
                        CompareRelation::LessThan
                    } else {
                        CompareRelation::LessEqual
                    },
                    [left, right],
                );
                let fact = Proposition::condition_is(condition, true);
                let mut found = false;
                for form in std::iter::once(fact.clone()).chain(condition_polarity_forms(&fact)) {
                    if search_input.facts().contains(&form) {
                        available.insert(form);
                        found = true;
                    }
                }
                if found {
                    pending.extend(
                        crate::kernel::proposition_variables(
                            &crate::kernel::canonical_condition_fact(&fact),
                        )
                        .into_iter()
                        .filter(|next| !visited.contains(next)),
                    );
                }
            }
            // An equality names the variable through another: a call's
            // `o.size == old(o.size) + 1` relates the goal's field to the
            // entry value its bounds name.
            if !with_equalities {
                continue;
            }
            let equalities = search_input
                .facts()
                .assumptions()
                .word32_equality_premises_mentioning_variable(variable)
                .into_iter()
                .flatten()
                // A load's defining equation only names that same value.
                // It adds no arithmetic relation, and following its memory
                // term would pull unrelated address variables into the search.
                .filter(|fact| !crate::kernel::is_load_variable_defining_fact(fact))
                .collect::<Vec<_>>();
            for fact in equalities {
                if !search_input.facts().contains(&fact) {
                    continue;
                }
                has_equalities = true;
                pending.extend(
                    crate::kernel::proposition_variables(&crate::kernel::canonical_condition_fact(
                        &fact,
                    ))
                    .into_iter()
                    .filter(|next| !visited.contains(next)),
                );
                available.insert(fact);
            }
        }
        (available.into_iter().collect(), has_equalities)
    }

    /// Selects the bounds reachable from the goal's variables: each goal
    /// variable's bounds, then the bounds on the variables those bounds
    /// name (`i < n` leads to `n`'s bounds), breadth-first in variable order,
    /// visiting at most [`MAX_BOUND_VARIABLES`] variables. Each visited
    /// variable costs one O(log n) bucket lookup and one indexed membership
    /// test per bound it lists; a leaf conjunct of a fact is itself an
    /// indexed fact, so a bound written inside a conjunction needs no
    /// `have`. Literal bounds on the goal variables are tried first, so
    /// unrelated relational claims do not crowd out those operands' ranges.
    /// The certificate is planned over the kernel facts before any
    /// of them is spelled, so a goal the bounds do not decide is declined
    /// without surface work.
    pub(in crate::surface::proof) fn try_indexed_signed_arithmetic(
        search_input: &Proof<'a>,
        surfaces: &SurfacePropositionMap,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_indexed_signed_arithmetic");
        let goal = search_input.goal()?;
        let goal_spelling = search_input.goal_spelling();
        let surface_goal = goal_spelling.as_ref()?;
        let is_pure = matches!(search_input.context.as_ref(), ProofContext::Pure(_));
        // A `uint32` order chain is an atomic derivation over the goal
        // variables' `uint32` bounds (`x <u n`, `n <=u 4`): its recorded
        // order path is closed by Integer arithmetic over the path's
        // premises, the bounds selected here and nothing else.
        if !is_pure
            && crate::surface::checking::is_unsigned_order_goal(goal)
            && let Some(closed) =
                crate::surface::proof::ProofSearch::try_indexed_unsigned_order_chain(
                    search_input,
                    surfaces,
                    goal,
                )
        {
            return Some(closed);
        }
        // A variable's literal bounds can settle the goal without admitting
        // every earlier relational claim on that variable to the planner's
        // bounded premise slice. Keep that slice local even in a contract
        // with hundreds of independently checked outcomes.
        let plan = |premises: &[Proposition]| {
            plan_arithmetic(ArithmeticEngine::SignedInt32, goal, premises)
                .and_then(ArithmeticPlan::signed_int32)
        };
        let mut available =
            indexed_constant_arithmetic_premises(search_input.facts().assumptions(), goal);
        let mut compact_plan = plan(&available);
        // If the literal bounds miss, retain the existing relational-bound
        // and equality routes.
        if compact_plan.is_none() {
            let (bounds, _) = crate::surface::proof::ProofSearch::indexed_arithmetic_premises(
                search_input,
                goal,
                false,
            );
            if bounds != available {
                available = bounds;
                compact_plan = plan(&available);
            }
        }
        let plan = if let Some(plan) = compact_plan {
            plan
        } else {
            let (expanded, has_equalities) =
                crate::surface::proof::ProofSearch::indexed_arithmetic_premises(
                    search_input,
                    goal,
                    true,
                );
            // Without a selected equality, the second traversal follows the
            // same bounds graph and cannot change the first planning miss.
            if !has_equalities || expanded == available {
                return None;
            }
            available = expanded;
            plan(&available)?
        };
        let planned_premises = available.len();
        let mut pairs = Vec::new();
        for fact in available {
            let source = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                surfaces,
                &fact,
            )
            .or_else(|| (!is_pure).then(|| search_input.raised_comparison_surface(&fact))?);
            if let Some(source) = source {
                pairs.push((fact, source));
            }
        }
        let kernels = pairs
            .iter()
            .map(|(fact, _)| fact.clone())
            .collect::<Vec<_>>();
        // Preserve the existing named-rule expansion when these selected
        // bounds support it. Searching this compact context avoids spelling
        // the entire ambient atomic component merely to recover that rule.
        if !is_pure
            && let Some(SolveEvidence::Derivation(derivation)) =
                plan_solve_certificate(goal, &assumptions_from_propositions(&kernels))
            && let Some(closed) =
                crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                    search_input,
                    goal,
                    &derivation,
                    &pairs,
                )
        {
            return Some(closed);
        }
        let plan = if kernels.len() == planned_premises {
            plan
        } else {
            plan_arithmetic(ArithmeticEngine::SignedInt32, goal, &kernels)
                .and_then(ArithmeticPlan::signed_int32)?
        };
        Self::apply_signed_interval_composition(search_input, &plan, &pairs, surface_goal)
            .ok()
            .flatten()
    }

    /// [`Self::try_indexed_signed_arithmetic`]'s route for a `uint32` order
    /// goal: the goal variables' `uint32` bounds, spelled, and the named
    /// rule or recorded order path a derivation over exactly those selects.
    pub(in crate::surface::proof) fn try_indexed_unsigned_order_chain(
        search_input: &Proof<'a>,
        surfaces: &SurfacePropositionMap,
        goal: &Proposition,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_indexed_unsigned_order_chain");
        let available = crate::surface::proof::ProofSearch::indexed_arithmetic_premises(
            search_input,
            goal,
            false,
        )
        .0;
        let mut pairs = Vec::new();
        for fact in available {
            let source = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                surfaces,
                &fact,
            )
            .or_else(|| search_input.raised_comparison_surface(&fact));
            if let Some(source) = source {
                pairs.push((fact, source));
            }
        }
        let kernels = pairs
            .iter()
            .map(|(fact, _)| fact.clone())
            .collect::<Vec<_>>();
        let Some(SolveEvidence::Derivation(derivation)) =
            plan_solve_certificate(goal, &assumptions_from_propositions(&kernels))
        else {
            return None;
        };
        crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
            search_input,
            goal,
            &derivation,
            &pairs,
        )
    }

    /// Select only guards actually occurring in the goal, through indexed
    /// fact/source lookups. The emitted simple step checks every selection.
    pub(in crate::surface::proof) fn try_goal_conditional_closure(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_goal_conditional_closure");
        let goal = search_input.goal()?;
        let choices = machine_bridges::visible_choices(goal).ok()?;
        if !choices.is_empty() {
            let mut selected = Vec::new();
            for choice in &choices {
                let positive = machine_bridges::choice_guard(choice)?;
                let negative =
                    crate::surface::proof::surface_lowering::lowered_negation(positive.clone());
                for kernel in [positive, negative] {
                    if (search_input.facts().pure_known_available(&kernel)
                        || crate::surface::planning::solve::computes_with_known(&kernel))
                        && let Some(spelling) =
                            search_input.structural_proposition_candidate(&kernel)
                    {
                        selected.push(CitedPremise { kernel, spelling });
                    }
                }
            }
            let established;
            let input = if selected.is_empty()
                && integer_affine_claim(goal).is_some()
                && search_input.focused_outcome_data().is_some()
                && let Some(first) = machine_bridges::choice_guard(&choices[0])
                && let Some((proof, guard)) =
                    Self::try_prove_outcome_conditional_guard(search_input, &first)
            {
                selected.push(guard);
                established = proof;
                &established
            } else {
                search_input
            };
            if !selected.is_empty()
                && let Ok(Some((rewritten, _))) =
                    Self::rewrite_conditional_arms_using(input, &selected)
            {
                if rewritten.focused_discharged() {
                    return Some(rewritten);
                }
                if let Some(closed) = Self::try_solve_closure(&rewritten).ok().flatten() {
                    return Some(closed);
                }
            }
        }
        if matches!(&search_input.goal(), Some(condition_source_0 @ Proposition::ConditionIs(
                _,
                true
            )) if (condition_source_0.written_address_equality().is_some() || condition_source_0.written_pointer_equality().is_some()))
            && let Ok(Some(proof)) = Self::try_local_checked_closure(search_input, Some(Vec::new()))
            && proof.is_complete()
        {
            return Some(proof);
        }
        let guards = crate::kernel::proof::term_rewrite::TermRewrite::conditional_guards(
            search_input.goal()?,
        );
        let surfaces = match search_input.context.as_ref() {
            ProofContext::Pure(context) => &context.theorem_context.surface_requirements,
            ProofContext::FixedState(context) => context.surface_propositions,
            ProofContext::Execution(_) => match search_input.focused_outcome_data() {
                Some(data) => &data.surface_propositions,
                None => &search_input.execution()?.surface_propositions,
            },
        };
        let mut premises = Vec::new();
        let mut selected = BTreeSet::new();
        for condition in guards {
            for value in [true, false] {
                let fact = Proposition::condition_is(condition.clone(), value);
                if !search_input.facts().contains(&fact)
                    && !condition_polarity_forms(&fact)
                        .iter()
                        .any(|form| search_input.facts().contains(form))
                {
                    continue;
                }
                let cited = crate::surface::proof::ProofSearch::available_surface_fact(
                    search_input,
                    surfaces,
                    &fact,
                )
                .map(|spelling| CitedPremise {
                    kernel: fact.clone(),
                    spelling,
                })
                .or_else(|| {
                    condition_polarity_forms(&fact).iter().find_map(|form| {
                        crate::surface::proof::ProofSearch::available_surface_fact(
                            search_input,
                            surfaces,
                            form,
                        )
                        .map(|spelling| CitedPremise {
                            kernel: form.clone(),
                            spelling,
                        })
                    })
                });
                if let Some(cited) = cited
                    && selected.insert(fact)
                {
                    premises.push(cited);
                }
            }
        }
        if premises.is_empty() {
            return None;
        }
        Self::try_local_checked_closure(search_input, Some(premises))
            .ok()
            .flatten()
    }

    /// Split the one outer conditional and prove its selected arm equation.
    /// The split and rewrite use the kernel terms. Only the certificate needs
    /// spellings for the guard and the two equations.
    fn try_conditional_disequality_cases(input: &Proof<'a>) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_conditional_disequality_cases");
        let goal = input.goal()?;
        let (guard, equations) = conditional_disequality(goal)?;
        if input.facts().contains(goal) {
            return None;
        }
        let condition = input.structural_proposition_candidate(&guard)?;
        let (mut proof, split, ids) = input.split_focused_if_kernel(guard).ok()?;
        let marker = proof.checkpoint();
        for (id, kernel) in ids.into_iter().zip(equations) {
            let arm = proof.focus_branch(id).ok()?;
            let spelling = arm.structural_proposition_candidate(&kernel)?;
            let have = arm
                .driver()
                .open_have_kernel(kernel.clone(), spelling.clone())
                .ok()?;
            let proved = have
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok()?
                .join()
                .ok()?;
            if proved.focused_discharged() {
                proof = proved;
                continue;
            }
            let rewritten = proved
                .driver()
                .apply_cited_rewrite(&CitedPremise { kernel, spelling })
                .ok()?;
            proof = if rewritten.focused_discharged() {
                rewritten
            } else {
                rewritten.driver().apply_step(ProofStep::CloseByFact).ok()?
            };
        }
        proof.join_focused_if(&marker, split, ids, condition).ok()
    }

    /// Establish the first outcome conditional's written guard when its
    /// equivalent execution guard uses an observation of a computed value.
    /// Try the two polarities in ordinary `have` scopes under the same tactic
    /// budget. A conditional guard is left to the existing rewrite routes.
    fn try_prove_outcome_conditional_guard(
        input: &Proof<'a>,
        condition: &Proposition,
    ) -> Option<(Proof<'a>, CitedPremise)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_prove_outcome_conditional_guard");
        if !machine_bridges::visible_choices(condition).ok()?.is_empty() {
            return None;
        }
        for kernel in [
            condition.clone(),
            crate::surface::proof::surface_lowering::lowered_negation(condition.clone()),
        ] {
            let spelling = input.structural_proposition_candidate(&kernel)?;
            let Ok(scope) = input.driver().open_have_kernel(kernel, spelling) else {
                continue;
            };
            if let Some(closed) = scope.driver().try_solve_closure().ok().flatten() {
                return closed.join_cited().ok();
            }
        }
        None
    }

    /// Uses one explicitly supplied equality before unfolding applications in
    /// the rewritten goal. Loop preservation supplies its entry invariants in
    /// this list: rewriting through that checked premise first changes a
    /// function-entry comparison into the smaller loop-entry frame that the
    /// defining equation can expose.
    pub(in crate::surface::proof) fn try_introduced_equality_then_function_unfold_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery(
            "try_introduced_equality_then_function_unfold_closure",
        );
        for fact in introduced_facts {
            if !has_rewrite_operands(&fact.spelling) {
                continue;
            }
            let reverse = fact.reversed_equality();
            for oriented in std::iter::once(fact).chain(&reverse) {
                let Some(rewritten) = attempt::candidate_outcome(
                    search_input.driver().apply_cited_rewrite(oriented),
                )?
                else {
                    continue;
                };
                if let Some(closed) =
                    crate::surface::proof::ProofSearch::try_direct_logical_closure(&(rewritten))?
                {
                    return Ok(Some(closed));
                }
                if let Some(closed) =
                    crate::surface::proof::ProofSearch::try_function_unfold_solve_closure(
                        &(rewritten),
                        introduced_facts,
                    )?
                {
                    return Ok(Some(closed));
                }
            }
        }
        Ok(None)
    }

    /// Plan one explicit definition citation and, when it applies, a
    /// separate substitution into the focused goal.
    pub(in crate::surface::proof) fn try_reveal_function_for_goal(
        proof: &Proof<'a>,
        point: Option<&ProgramPointSelector>,
        application: &ClickFunctionApplication,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_reveal_function_for_goal");
        let Some((revealed, equation)) =
            attempt::candidate_outcome(proof.driver().reveal_function(application, point))?
        else {
            return Ok(None);
        };
        if point.is_none()
            && let Some((Op::Equal, [_, definition], true)) =
                equation.kernel.written_integer_comparison()
            && let crate::kernel::IntegerNode::Fold(fold) = definition.node()
            && let Ok(parts) = fold.integer_parts()
        {
            for last in [false, true] {
                let Some(steps) = attempt::candidate_outcome(proof.plan_range_fold_law(
                    application,
                    &parts.index,
                    last,
                ))?
                .flatten() else {
                    continue;
                };
                let candidate = revealed.driver().apply_range_fold_steps(steps);
                if let Some(applied) = attempt::candidate_outcome(candidate)? {
                    if let Some(rewritten) = Self::try_rewrite_revealed_equation(&applied)? {
                        return Ok(Some(rewritten));
                    }
                    return Ok(Some(applied));
                }
            }
        }
        Ok(
            attempt::candidate_outcome(revealed.driver().apply_cited_rewrite(&equation))?
                .or(Some(revealed)),
        )
    }

    /// A goal over an Integer fold `(s..n + 1).fold(init, step)` closes
    /// through the append law at `s..n`, `fold(s..n + 1) ==
    /// step(fold(s..n), n)` given `s <= n`. The fold is the one in the goal,
    /// whatever function elaborated to it, so a goal stated through a
    /// function and one stated as its fold behave alike.
    pub(in crate::surface::proof) fn try_range_fold_append_closure(
        proof: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_range_fold_append_closure");
        let Some(goal) = proof.goal_spelling() else {
            return Ok(None);
        };
        let mut predecessors = Vec::new();
        appended_range_fold_predecessors(&goal, &mut predecessors);
        for predecessor in predecessors {
            let Some(applied) = attempt::candidate_outcome(proof.driver().apply_step(
                ProofStep::ApplyTheorem(TheoremApplication {
                    name: "integer_range_fold_append".into(),
                    arguments: vec![predecessor].into(),
                }),
            ))?
            else {
                continue;
            };
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&applied)?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    fn try_rewrite_revealed_equation(proof: &Proof<'a>) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_rewrite_revealed_equation");
        let Some(kernel) = proof.checked_facts().last() else {
            return Ok(None);
        };
        let Some(spelling) = proof.revealed_equation(kernel) else {
            return Ok(None);
        };
        // The immediately preceding reveal supplies the checked equation.
        attempt::candidate_outcome(proof.driver().apply_cited_rewrite(&CitedPremise {
            kernel: kernel.clone(),
            spelling: spelling.clone(),
        }))
    }

    /// Tries the finite set of function applications already present in the
    /// current surface goal. Each accepted candidate is a normal checked
    /// `unfold` step. The recursive simplification attempt disables further
    /// function unfolding, so recursive definitions cannot turn this smart
    /// tactic into unbounded evaluation.
    pub(in crate::surface::proof) fn try_function_unfold_solve_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_function_unfold_solve_closure");
        // The structural closer introduces these binders and searches their
        // bodies with the guard or fresh variable available. Unfolding the
        // whole binder would repeat that same search for every candidate.
        if matches!(
            search_input.goal(),
            Some(Proposition::Implies(..) | Proposition::ForAll { .. })
        ) {
            return Ok(None);
        }
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::FunctionUnfold) else {
            return Ok(None);
        };
        let goal_spelling = search_input.goal_spelling();
        let Some(surface_goal) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let applications =
            pure_theorems::click_function_applications(surface_goal, introduced_facts);
        if applications.is_empty() {
            return Ok(None);
        }
        // A recursion over constants is evaluated one level at a time before
        // anything unfolds in this goal, whose size each unfold would grow.
        if let Some(evaluated) = crate::surface::proof::ProofSearch::try_ground_recursion_closure(
            search_input,
            introduced_facts,
        )? {
            return Ok(Some(evaluated));
        }
        let mut unfolded_any = false;
        let mut proof = search_input.clone();
        for (point, application) in pure_theorems::applications_to_open(surface_goal, applications)
        {
            let Some(unfolded) =
                Self::try_reveal_function_for_goal(&proof, point.as_ref(), &application)?
            else {
                continue;
            };
            proof = unfolded;
            unfolded_any = true;
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))?
            {
                return Ok(Some(closed));
            }
            // A recursive definition over a known constructor exposes its
            // recursive call on a smaller argument. Evaluate those calls to a
            // fixed fuel before searching.
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_constructor_evaluation_closure(
                    &(proof),
                    introduced_facts,
                )?
            {
                return Ok(Some(closed));
            }
            if let Some(closed) = crate::surface::proof::ProofSearch::try_solve_closure_after_direct_with_facts_and_function_unfold(&(proof),
                    false,
                    introduced_facts,
                    false,
                )?
            {
                return Ok(Some(closed));
            }
        }
        // No application unfolds as it stands, as when its argument is a
        // variable a fact equates to a constructor: evaluate from a rewrite.
        if !unfolded_any {
            return crate::surface::proof::ProofSearch::try_constructor_evaluation_closure(
                search_input,
                introduced_facts,
            );
        }
        Ok(None)
    }

    /// Evaluate a recursive call over constants, such as a byte copy
    /// `output_from(lit, 0u64, 13)` that a fact or the goal names, one level
    /// at a time. Each level is a `have` that the call equals the arm of its
    /// definition that constant guards select, `output_from(lit, 0u64, 13) ==
    /// List::Cons(lit[0u64], output_from(lit, 0u64 + 1u64, 13 - 1))`, proved
    /// by `unfold` and `close()`; the next level is the arm's recursive call
    /// with its constants evaluated. Each `have` has the size of one level,
    /// so the evaluation is linear in its depth, unlike unfolding in the goal,
    /// which lowers the growing goal at each step. After the last level the
    /// goal is closed from the equations, without this strategy. At most
    /// `MAX_GROUND_RECURSION_LEVELS` levels.
    pub(in crate::surface::proof) fn try_ground_recursion_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_ground_recursion_closure");
        // Closing the goal after an evaluation runs `close()` again, which must
        // not evaluate again.
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::GroundRecursion) else {
            return Ok(None);
        };
        let functions = search_input.spec_functions();
        let goal_spelling = search_input.goal_spelling();
        let Some(surface_goal) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        // The goal and the facts connected to it, where a postcondition names
        // the call: `out.write_history == List::Cons(.. output_from(..) ..)`
        // or `result == f(..) or result < 0`.
        let mut surfaces = vec![surface_goal.clone()];
        if let Some(goal) = search_input.goal()
            && let Some(facts) = crate::kernel::search::proposition_search::connected_facts(
                search_input.facts().assumptions(),
                goal,
            )
        {
            for equality in facts.iter().take(CONSTRUCTOR_EVALUATION_FACTS) {
                // A call under a quantifier is over its bound variable, not
                // constants.
                if matches!(
                    equality,
                    crate::kernel::Proposition::ForAll { .. }
                        | crate::kernel::Proposition::Exists { .. }
                ) {
                    continue;
                }
                if let Some((_, surface)) =
                    crate::surface::proof::ProofSearch::resolve_solve_premises(
                        search_input,
                        std::slice::from_ref(equality),
                        &[],
                    )
                    .and_then(|mut spelled| spelled.pop())
                    // A fact that a `Bool` function holds, such as a
                    // precondition's `format_accepts(..)`, evaluates to
                    // `true` and relates nothing the goal names.
                    && !is_bare_application(&surface)
                {
                    surfaces.push(surface);
                }
            }
        }
        // Every distinct call over constants the goal or those facts name,
        // such as both the output and the length a postcondition states.
        // Each is evaluated at the point a fact names it, if any.
        let mut applications = Vec::new();
        for surface in &surfaces {
            let named = pure_theorems::click_function_applications(surface, &[])
                .into_iter()
                .filter(|application| pure_theorems::largest_constant_argument(application) > 0)
                .collect();
            for candidate in pure_theorems::application_points(surface, named) {
                if !applications.contains(&candidate) {
                    applications.push(candidate);
                }
            }
        }
        let mut proof = search_input.clone();
        let mut levels = 0;
        let mut evaluated_any = false;
        for (point, application) in applications {
            let at_point = |expression: SyntaxTerm| match &point {
                Some(selector) => SyntaxTerm::At {
                    selector: selector.clone(),
                    expression: Box::new(expression),
                },
                None => expression,
            };
            // The levels down to the base, read from the definition alone.
            let mut chain = Vec::new();
            let mut current = Some(application.clone());
            while let Some(call) = current {
                levels += 1;
                if levels > MAX_GROUND_RECURSION_LEVELS {
                    attempt::record_search_note(
                        "ground recursion evaluation",
                        format!(
                            "budget exhausted: {MAX_GROUND_RECURSION_LEVELS} levels of `{}`",
                            call.name
                        ),
                    );
                    return Ok(None);
                }
                check_verification_deadline()?;
                let Some((arm, next)) = pure_theorems::ground_recursion_level(functions, &call)
                else {
                    chain.clear();
                    break;
                };
                chain.push((call, arm));
                current = next;
            }
            let Some(value) = pure_theorems::ground_recursion_value(&application.name, &chain)
            else {
                continue;
            };
            // One `have` for the call's value, proved from one `have` per
            // level inside it: only the value joins the proof.
            let call_value = SyntaxProposition::Comparison {
                left: at_point(SyntaxTerm::Call {
                    name: application.name.clone(),
                    arguments: application.arguments.clone(),
                }),
                operator: ComparisonOperator::Equal,
                right: at_point(value),
            };
            let Some(mut scope) = attempt::candidate_outcome(proof.driver().open_have(call_value))?
            else {
                continue;
            };
            let mut complete = true;
            for (call, arm) in chain {
                check_verification_deadline()?;
                let call_expression = at_point(SyntaxTerm::Call {
                    name: call.name.clone(),
                    arguments: call.arguments.clone(),
                });
                let level = SyntaxProposition::Comparison {
                    left: call_expression.clone(),
                    operator: ComparisonOperator::Equal,
                    right: at_point(arm),
                };
                let Some(nested) = attempt::candidate_outcome(scope.driver().open_have(level))?
                else {
                    complete = false;
                    break;
                };
                let Some((revealed, equation)) = attempt::candidate_outcome(
                    nested
                        .body()
                        .driver()
                        .reveal_function(&call, point.as_ref()),
                )?
                else {
                    complete = false;
                    break;
                };
                let rewritten =
                    attempt::candidate_outcome(revealed.driver().apply_cited_rewrite(&equation))?;
                let mut nested = nested
                    .driver()
                    .with_checked_body(rewritten.unwrap_or(revealed));
                if !nested.is_complete() {
                    // `close()` decides a level a constructor states; a
                    // `Bool` level's guards are decided by `close()`, which does
                    // not evaluate again (the scope above).
                    if let Some(known) = attempt::candidate_outcome(
                        nested.driver().apply_step(ProofStep::CloseByFact),
                    )? {
                        nested = known;
                    } else if let Some(solved) = nested.driver().try_solve_closure()? {
                        nested = solved;
                    } else {
                        complete = false;
                        break;
                    }
                }
                let Some(joined) = attempt::candidate_outcome(scope.join_nested(nested))? else {
                    complete = false;
                    break;
                };
                scope = joined;
            }
            if !complete {
                continue;
            }
            if !scope.is_complete() {
                let Some(known) =
                    attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
                else {
                    continue;
                };
                scope = known;
            }
            let Some(joined) = attempt::candidate_outcome(scope.join())? else {
                continue;
            };
            proof = joined;
            evaluated_any = true;
        }
        if !evaluated_any {
            return Ok(None);
        }
        if proof.is_complete() {
            return Ok(Some(proof));
        }
        // The equations decide the goal through the equality closure:
        // each call equals a constructor over the next.
        if let Some(known) =
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(known));
        }
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_direct_logical_closure(&proof)?
        {
            return Ok(Some(closed));
        }
        crate::surface::proof::ProofSearch::try_solve_closure_after_direct_with_facts_and_function_unfold(
            &proof,
            false,
            introduced_facts,
            false,
        )
    }

    /// Evaluate a goal's recursive applications over known constructors, at
    /// most `CONSTRUCTOR_EVALUATION_FUEL` checked steps. Each step is the
    /// first that applies of: an `unfold` of an application in the goal
    /// (which the kernel accepts only when its argument selects one
    /// definition arm), or a `rewrite` by a supplied equation whose right
    /// side is a constructor, exposing one for the next unfold. There is no
    /// branching: one candidate per step, and the goal is checked for
    /// closure after each. Nothing is kept unless the goal closes.
    pub(in crate::surface::proof) fn try_constructor_evaluation_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_constructor_evaluation_closure");
        // A fact recorded at a program point keeps its anchor, `at(p, s) ==
        // at(p, Shape::Circle(r))`; the anchored constructor is still one.
        let is_constructor_equation = |surface: &SyntaxProposition| {
            let SyntaxProposition::Comparison {
                operator: ComparisonOperator::Equal,
                right,
                ..
            } = surface
            else {
                return false;
            };
            let mut right = right;
            while let SyntaxTerm::At { expression, .. } = right {
                right = expression;
            }
            matches!(right, SyntaxTerm::AlgebraicConstructor { .. })
        };
        let mut constructor_equations = introduced_facts
            .iter()
            .filter(|fact| is_constructor_equation(&fact.spelling))
            .cloned()
            .collect::<Vec<_>>();
        let mut fact_equations_gathered = false;
        let mut proof = search_input.clone();
        // Each step lowers the whole goal again, and the goal grows with each
        // unfold, so the fuel stays small: a longer recursion over constants
        // is `try_ground_recursion_closure`'s, one level at a time.
        for _ in 0..CONSTRUCTOR_EVALUATION_FUEL {
            check_verification_deadline()?;
            let goal_spelling = proof.goal_spelling();
            let Some(surface_goal) = goal_spelling.as_ref() else {
                return Ok(None);
            };
            let mut next = None;
            // The applications outside undecided guards come first. Only when
            // none unfolds are those in an arm a constant guard selects, such
            // as `if 2 <= 0`, tried as well.
            let outside = pure_theorems::click_function_applications(surface_goal, &[]);
            let in_selected_arms =
                pure_theorems::click_function_applications_deciding_constant_guards(surface_goal)
                    .into_iter()
                    .filter(|application| !outside.contains(application));
            for (point, application) in
                pure_theorems::applications_to_open(surface_goal, outside.clone())
                    .into_iter()
                    .chain(in_selected_arms.map(|application| (None, application)))
            {
                if let Some(unfolded) =
                    Self::try_reveal_function_for_goal(&proof, point.as_ref(), &application)?
                    && unfolded.goal() != proof.goal()
                {
                    next = Some(unfolded);
                    break;
                }
            }
            if next.is_none() && !fact_equations_gathered {
                // A constructor equation among the facts connected to the
                // goal, such as a requirement `u == Tree::Node(..)`, read
                // once and only when nothing supplied applies.
                fact_equations_gathered = true;
                if let Some(goal) = proof.goal()
                    && let Some(equalities) =
                        crate::kernel::search::proposition_search::connected_equalities(
                            proof.facts().assumptions(),
                            goal,
                        )
                {
                    for equality in equalities.iter().take(CONSTRUCTOR_EVALUATION_FACTS) {
                        if let Some((kernel, surface)) =
                            crate::surface::proof::ProofSearch::resolve_solve_premises(
                                &(proof),
                                std::slice::from_ref(equality),
                                &[],
                            )
                            .and_then(|mut spelled| spelled.pop())
                            && is_constructor_equation(&surface)
                            && !constructor_equations
                                .iter()
                                .any(|fact| fact.kernel == kernel)
                        {
                            constructor_equations.push(CitedPremise {
                                kernel,
                                spelling: surface,
                            });
                        }
                    }
                }
            }
            if next.is_none() {
                for equation in &constructor_equations {
                    let result = proof.driver().apply_cited_rewrite(equation);
                    if let Some(rewritten) = attempt::candidate_outcome(result)?
                        && rewritten.goal() != proof.goal()
                    {
                        next = Some(rewritten);
                        break;
                    }
                }
            }
            let Some(next) = next else {
                return Ok(None);
            };
            proof = next;
            if proof.is_complete() {
                return Ok(Some(proof));
            }
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&(proof))?
            {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    /// Splits one atomic goal at the final index licensed by an available
    /// upper bound. Selection happens over recorded Surface facts, and the
    /// result is an ordinary checked proof `if`: the then arm learns
    /// `variable < pivot`, while the else arm derives equality from the same
    /// bound and the exact negated branch fact through normal theorem search.
    ///
    /// Once either polarity of the proposed condition is available, the
    /// candidate is no longer a split. That structural fact is what makes
    /// recursive closure terminate inside both arms; no search-depth guard or
    /// hidden kernel recursion participates.
    pub(in crate::surface::proof) fn try_upper_bound_split_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_upper_bound_split_closure");
        // Each arm of a split runs the whole closure, which reaches this
        // split again on the next bound. Along a chain `x0 <= x1 <= ...`
        // that recursion followed every bound, so a goal no split decides
        // cost closure runs linear in the chain. Nest a fixed number.
        let Some(_scope) = UpperBoundSplitScope::enter() else {
            return Ok(None);
        };
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        if matches!(
            goal,
            Proposition::And(_, _)
                | Proposition::Or(_, _)
                | Proposition::Implies(_, _)
                | Proposition::ForAll { .. }
                | Proposition::Exists { .. }
        ) {
            return Ok(None);
        }
        let goal_variables = crate::kernel::proposition_variables(goal);
        if goal_variables.is_empty() {
            return Ok(None);
        }

        let Some(surface_facts) = search_input.context_surface_propositions() else {
            return Ok(None);
        };

        // An introduced implication guard is the nearest and smallest source
        // of the bound in the quantified-extension shape. Prefer those named
        // facts so ordinary closure does not clone and probe the ambient fact
        // set at every atomic leaf. Fall back to ambient facts only when no
        // introduced bound can concern this goal.
        // A citation keeps its original read point. Check it is still
        // available on this branch before proposing a split.
        let mut bound_sources = introduced_facts
            .iter()
            .filter_map(|fact| {
                let bound = &fact.kernel;
                if !search_input.facts().contains(bound) {
                    return None;
                }
                let (variable, _) = kernel_upper_bound_split_candidate(bound)?;
                goal_variables.contains(&variable).then(|| bound.clone())
            })
            .collect::<Vec<_>>();
        if bound_sources.is_empty() {
            // Read each goal variable's bounds from its indexed bucket; a
            // scan of every fact for the few that bound these variables
            // costs work in the whole context at each atomic leaf.
            let mut seen = BTreeSet::new();
            for variable in &goal_variables {
                for (endpoint, other, strict, forward) in
                    search_input.facts().assumptions().signed_order_bound_views(
                        MachineOperandView::Shared(&crate::kernel::KernelTerm::variable(
                            crate::kernel::KernelType::Program(crate::kernel::ProgramType::Int32),
                            *variable,
                        )),
                    )
                {
                    let (left, right) = if forward {
                        (endpoint, other)
                    } else {
                        (other, endpoint)
                    };
                    let condition = StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        if strict {
                            CompareRelation::LessThan
                        } else {
                            CompareRelation::LessEqual
                        },
                        [left, right],
                    );
                    let fact = Proposition::condition_is(condition, true);
                    for bound in
                        std::iter::once(fact.clone()).chain(condition_polarity_forms(&fact))
                    {
                        if search_input.facts().contains(&bound)
                            && kernel_upper_bound_split_candidate(&bound)
                                .is_some_and(|(bounded, _)| goal_variables.contains(&bounded))
                            && seen.insert(bound.clone())
                        {
                            bound_sources.push(bound);
                        }
                    }
                }
            }
        }
        let candidates = bound_sources
            .into_iter()
            .filter_map(|bound| {
                let (variable, pivot, successor) = kernel_upper_bound_split(&bound)?;
                let pivot_probe = Proposition::Equal(
                    Term::Integer(crate::kernel::IntegerTerm::Machine(pivot.clone()).into()),
                    Term::Integer(crate::kernel::IntegerTerm::Machine(pivot.clone()).into()),
                );
                if crate::kernel::proposition_variables(&pivot_probe).contains(&variable) {
                    return None;
                }
                // Structural raising preserves the selected operand and
                // its read point. Both the split and arithmetic use that
                // bound, including when a newer state reuses the same name.
                let bound_surface =
                    Self::available_surface_fact(search_input, surface_facts, &bound)?;
                let split_kernel = upper_bound_split_fact(
                    variable,
                    &pivot,
                    crate::kernel::CompareRelation::LessThan,
                    true,
                );
                let direct_bound = CitedPremise {
                    kernel: bound,
                    spelling: surface_upper_bound_direct_condition(&bound_surface)?,
                };
                // The split is the kernel condition `variable < pivot`; its
                // spelling is written from the bound's own spelling, which
                // states the same pivot at the same point.
                // When the bound's spelling has the kernel bound's shape it
                // spells the pivot itself. Otherwise the pivot is a value the
                // spelling names only through arithmetic, such as the entry
                // value of an incremented counter: raise it from its
                // retained source.
                let split_surface =
                    match surface_upper_bound_split_condition(&bound_surface, successor) {
                        Some(split_surface) => split_surface,
                        None => {
                            let SyntaxProposition::Comparison {
                                left,
                                operator:
                                    ComparisonOperator::LessThan | ComparisonOperator::LessEqual,
                                ..
                            } = &bound_surface
                            else {
                                return None;
                            };
                            let view = search_input.premise_fixed_state_view()?;
                            let _recorded =
                                super::surface_synthesis::SynthesisRecordedPointsScope::enter(
                                    view.fixed_state.recorded_states,
                                );
                            let pivot_surface = super::surface_synthesis::raise_kernel_term(
                                pivot.producer(),
                                view.parameter_binding,
                                view.fixed_state.state,
                                &BTreeMap::new(),
                            );
                            SyntaxProposition::Comparison {
                                left: left.clone(),
                                operator: ComparisonOperator::LessThan,
                                right: native_int32_split_operand(pivot_surface?),
                            }
                        }
                    };
                let split_negation =
                    crate::surface::proof::surface_lowering::lowered_negation(split_kernel.clone());
                if introduced_facts
                    .iter()
                    .any(|fact| fact.kernel == split_kernel || fact.kernel == split_negation)
                    || condition_polarity_forms(&split_kernel)
                        .iter()
                        .any(|form| search_input.facts().contains(form))
                {
                    return None;
                }
                Some((split_kernel, split_surface, direct_bound, variable, pivot))
            })
            .collect::<Vec<_>>();
        for (split_kernel, condition, direct_bound, variable, pivot) in candidates {
            let (split_proof, split, ids) =
                search_input.split_focused_if_kernel(split_kernel.clone())?;
            let marker = split_proof.checkpoint();
            let mut then_facts = introduced_facts.to_vec();
            then_facts.push(CitedPremise {
                kernel: split_kernel.clone(),
                spelling: condition.clone(),
            });
            let then_branch = split_proof.focus_branch(ids[0])?;
            let disequality = surface_split_comparison(&condition, ComparisonOperator::NotEqual)
                .expect("an upper-bound split condition is a strict comparison");
            let disequality_scope = then_branch.driver().open_have_kernel(
                upper_bound_split_fact(
                    variable,
                    &pivot,
                    crate::kernel::CompareRelation::Equal,
                    false,
                ),
                disequality.clone(),
            )?;
            let disequality_done = (disequality_scope)
                .driver()
                .try_solve_closure_with_facts(&then_facts)?;
            let Some(disequality_done) = disequality_done else {
                continue;
            };
            let (then_branch, disequality) = disequality_done.join_cited()?;
            then_facts.push(disequality);
            let Some(then_done) = crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
                &(then_branch),
                &then_facts,
            )?
            else {
                continue;
            };
            let negated = SyntaxProposition::Not(Box::new(condition.clone()));
            let mut else_facts = introduced_facts.to_vec();
            else_facts.push(CitedPremise {
                kernel: crate::surface::proof::surface_lowering::lowered_negation(split_kernel),
                spelling: negated.clone(),
            });
            let equality = surface_split_comparison(&condition, ComparisonOperator::Equal)
                .expect("an upper-bound split condition is a strict comparison");
            let nonstrict = surface_split_comparison(&condition, ComparisonOperator::LessEqual)
                .expect("an upper-bound split condition is a strict comparison");
            let else_branch = then_done.focus_branch(ids[1])?;
            let equality_scope = else_branch.driver().open_have_kernel(
                upper_bound_split_fact(
                    variable,
                    &pivot,
                    crate::kernel::CompareRelation::Equal,
                    true,
                ),
                equality.clone(),
            )?;
            let nonstrict = CitedPremise {
                kernel: upper_bound_split_fact(
                    variable,
                    &pivot,
                    crate::kernel::CompareRelation::LessEqual,
                    true,
                ),
                spelling: nonstrict,
            };
            let nonstrict_scope = equality_scope
                .driver()
                .open_have_kernel(nonstrict.kernel.clone(), nonstrict.spelling.clone())?;
            let nonstrict_done = nonstrict_scope
                .driver()
                .try_solve_closure_with_facts(&else_facts)?
                .or_else(|| {
                    // `x < pivot + 1` gives `x <= pivot` by arithmetic once
                    // `pivot + 1` is known not to wrap; a direct bound of
                    // the form `x <= pivot` needs nothing more.
                    std::iter::once(None)
                        .chain(
                            crate::surface::proof::ProofSearch::increment_headroom_premises(
                                search_input,
                                pivot.operand_view(),
                                surface_facts,
                            )
                            .into_iter()
                            .map(Some),
                        )
                        .find_map(|headroom| {
                            let premises = std::iter::once(direct_bound.clone())
                                .chain(headroom)
                                .collect::<Vec<_>>();
                            nonstrict_scope
                                .driver()
                                .apply_cited_arithmetic(&premises)
                                .ok()
                        })
                });
            let Some(nonstrict_done) = nonstrict_done else {
                continue;
            };
            let equality_scope = equality_scope.join_nested(nonstrict_done)?;
            else_facts.push(nonstrict);
            let Some(equality_done) = (equality_scope)
                .driver()
                .try_solve_closure_with_facts(&else_facts)?
            else {
                continue;
            };
            let (else_branch, checked_equality) = equality_done.join_cited()?;
            else_facts.push(checked_equality.clone());
            let goal_spelling = else_branch.goal_spelling();
            let rewritten_surface_goal =
                surface_strict_parts(&condition).and_then(|(left, right)| {
                    let SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                        crate::kernel::BindingName::Named(name),
                    )) = left
                    else {
                        return None;
                    };
                    substitute_click_proposition(
                        goal_spelling.as_ref()?,
                        &std::iter::once((name, right)).collect::<BTreeMap<_, _>>(),
                    )
                    .ok()
                });
            let transported_else = goal_spelling
                .as_ref()
                .and_then(old_reflexive_transport_source)
                .and_then(|source| {
                    crate::surface::proof::ProofSearch::try_execution_proposition_read_preservation(
                        &(else_branch),
                        &source,
                        goal_spelling.as_ref()?,
                        MAX_TRANSPORT_SOURCE_POINTS,
                    )
                    .ok()
                    .flatten()
                })
                .filter(Proof::focused_discharged);
            let rewritten_else = match else_branch.driver().apply_cited_rewrite(&checked_equality) {
                Ok(rewritten) if rewritten.focused_discharged() => Some(rewritten),
                Ok(rewritten) => {
                    let transported = rewritten_surface_goal
                        .as_ref()
                        .and_then(old_reflexive_transport_source)
                        .and_then(|source| {
                            crate::surface::proof::ProofSearch::try_execution_proposition_read_preservation(&(rewritten),
                                    &source,
                                    rewritten_surface_goal.as_ref()?,
                                    MAX_TRANSPORT_SOURCE_POINTS,
                                )
                                .ok()
                                .flatten()
                        })
                        .filter(Proof::focused_discharged);
                    if transported.is_some() {
                        transported
                    } else {
                        crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
                            &(rewritten),
                            &else_facts,
                        )?
                    }
                }
                Err(_) => None,
            };
            let else_done = if transported_else.is_some() {
                transported_else
            } else if rewritten_else.is_some() {
                rewritten_else
            } else {
                crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
                    &(else_branch),
                    &else_facts,
                )?
            };
            let Some(else_done) = else_done else {
                continue;
            };
            return else_done
                .join_focused_if(&marker, split, ids, condition)
                .map(Some);
        }
        Ok(None)
    }

    /// Compose the two selected comparisons at the states they actually
    /// name. A program point is part of a read, not a search parameter.
    pub(in crate::surface::proof) fn try_outcome_anchored_order_transitivity(
        search_input: &Proof<'a>,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_outcome_anchored_order_transitivity");
        use integer_composition::Comparison;
        search_input.focused_outcome_data()?;
        let ordered = premise_pairs
            .iter()
            .filter_map(|pair| {
                let cited = CitedPremise::from_pair(pair);
                let order = Comparison::of_fact(&cited)?;
                (order.operator == Op::LessEqual).then_some((cited, order))
            })
            .collect::<Vec<_>>();
        for (first, lower) in &ordered {
            for (second, upper) in &ordered {
                if lower.right.term != upper.left.term {
                    continue;
                }
                let composed = Comparison {
                    left: upper.right.clone(),
                    operator: Op::GreaterEqual,
                    right: lower.left.clone(),
                }
                .cited();
                let Ok((applied, _)) = search_input
                    .driver()
                    .have_by_integer_arithmetic(composed, &[second.clone(), first.clone()])
                else {
                    continue;
                };
                if applied.focused_discharged() {
                    return Some(applied);
                }
                if let Ok(Some(closed)) = Self::try_direct_logical_closure(&applied) {
                    return Some(closed);
                }
            }
        }
        None
    }

    /// Observe both native sums. Prove the order from the selected lower
    /// bound and headroom, then transport it to the returned values using
    /// checked equalities. Never retarget a read to a neighboring statement.
    pub(in crate::surface::proof) fn try_outcome_anchored_increment_order(
        search_input: &Proof<'a>,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_outcome_anchored_increment_order");
        use integer_composition::Comparison;
        search_input.focused_outcome_data()?;
        let goal = Comparison::of_fact(&CitedPremise {
            kernel: search_input.goal()?.clone(),
            spelling: search_input.goal_spelling()?,
        })?;
        if goal.operator != Op::LessEqual {
            return None;
        }

        fn successor(base: MachineOperandView<'_>, spelling: SyntaxTerm) -> Option<Operand> {
            use crate::kernel::KernelTerm;
            let sum = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [base.root().clone(), KernelTerm::int32_literal(1)],
            );
            let one = SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(1)));
            Operand::observe(
                MachineOperandView::Shared(&sum),
                MachineIntegerType::Int32,
                &SyntaxTerm::Add(Box::new(spelling), Box::new(one)),
            )
        }

        fn connect<'a>(
            proof: &Proof<'a>,
            goal: &Comparison,
            sums: &Comparison,
        ) -> Result<Proof<'a>, ClickError> {
            let mut proof = proof.clone();
            for (left, right) in [(&goal.left, &sums.left), (&goal.right, &sums.right)] {
                if proof.focused_discharged() || left.term == right.term {
                    continue;
                }
                let equality = Comparison {
                    left: left.clone(),
                    operator: Op::Equal,
                    right: right.clone(),
                }
                .cited();
                let (next, equality) = prove_integer_claim(&proof, equality, None)?;
                proof = next.driver().apply_cited_rewrite(&equality)?;
            }
            if proof.focused_discharged() {
                Ok(proof)
            } else {
                proof.driver().apply_step(ProofStep::CloseByFact)
            }
        }

        let upper_bounds = premise_pairs
            .iter()
            .filter_map(|pair| {
                let (value, _) = signed_strict_parts(&pair.0)?;
                Some((value, pair))
            })
            .collect::<Vec<_>>();
        for lower in premise_pairs {
            let Some((base, value)) = signed_nonstrict_parts(&lower.0) else {
                continue;
            };
            let Some((left, right)) = surface_nonstrict_parts(&lower.1) else {
                continue;
            };
            let (Some(left), Some(right)) = (successor(base.0, left), successor(value.0, right))
            else {
                continue;
            };
            let sums = Comparison {
                left,
                operator: Op::LessEqual,
                right,
            };
            for (bounded, upper) in &upper_bounds {
                if value != *bounded {
                    continue;
                }
                let Ok((applied, _)) = search_input.driver().have_by_integer_arithmetic(
                    sums.clone().cited(),
                    &[
                        CitedPremise::from_pair(lower),
                        CitedPremise::from_pair(upper),
                    ],
                ) else {
                    continue;
                };
                if applied.focused_discharged() {
                    return Some(applied);
                }
                if let Ok(closed) = applied.driver().apply_step(ProofStep::CloseByFact) {
                    return Some(closed);
                }
                if let Ok(closed) = connect(&applied, &goal, &sums) {
                    return Some(closed);
                }
                if let Ok(Some(closed)) = Self::try_direct_logical_closure(&applied) {
                    return Some(closed);
                }
            }
        }
        None
    }

    /// Select the equalities for a load bridge under solve's budget and
    /// submit them to the ordinary transport checker. The checked successor
    /// retains only its explicit proof steps, so opening the goal or replaying
    /// the certificate never enumerates the goal's equality buckets.
    fn try_selected_load_equality_bridge(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_load_equality_bridge");
        let goal_spelling = search_input.goal_spelling();
        let (Some(goal), Some(target)) = (search_input.goal(), goal_spelling.as_ref()) else {
            return Ok(None);
        };
        let facts = search_input.facts();
        if facts.pure_known_available(goal)
            || search_input.premise_fixed_state_view().is_none()
            || !matches!(goal, Proposition::ConditionIs(condition, true)
            if condition.pointer_offset_sides().is_some()
                || matches!(condition.producer_view().comparison(), Some((
                    MachineIntegerType::Int32 | MachineIntegerType::UInt32, CompareRelation::Equal, _
                ))))
        {
            return Ok(None);
        }
        if crate::instrumentation::replay_forbids_discovery("load equality bridge search") {
            return Err(search_input.step_error("load equality discovery requires solve"));
        }
        let candidates =
            crate::kernel::search::load_equality_candidates(facts, goal, MAX_SOLVE_SOURCE_PREMISES);
        check_verification_deadline()?;
        if candidates.is_empty() {
            return Ok(None);
        }

        let premises =
            Self::resolve_solve_premises_unmeasured(search_input, &candidates, introduced_facts);
        check_verification_deadline()?;
        let Some(premises) = premises else {
            return Ok(None);
        };
        let Some(first) = premises.first() else {
            return Ok(None);
        };
        Self::try_fixed_state_fact_transport(
            search_input,
            TransportSource::Selected(&CitedPremise::from_pair(first)),
            &CitedPremise {
                kernel: goal.clone(),
                spelling: target.clone(),
            },
            premises.iter().map(CitedPremise::from_pair),
        )
        .map(|proof| proof.filter(Proof::is_complete))
    }

    /// Prove a struct equality from its constructor's individual field
    /// equalities. Each proof names its stored reads and footprint.
    fn try_struct_field_equalities(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_struct_field_equalities");
        // A struct proof starts with a conjunction of field equations
        // or a single comparison. A binder has no fields to select.
        if !matches!(
            search_input.goal(),
            Some(Proposition::And(..) | Proposition::Equal(..) | Proposition::ConditionIs(..))
        ) {
            return Ok(None);
        }
        let goal_spelling = search_input.goal_spelling();
        if let Some(goal @ SyntaxProposition::And(..)) = goal_spelling.as_ref() {
            return Self::try_written_field_equalities(search_input, goal);
        }
        // One written field equality is a conjunction's single field: the
        // unchanged source, or the store bridge from the copy that wrote it.
        // Not through `try_written_field_equalities`, whose field proof
        // comes back here.
        if let Some(
            goal @ SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right: right @ SyntaxTerm::Field { .. },
            },
        ) = goal_spelling.as_ref()
            && is_field_observation(left)
        {
            if let Some(proof) = Self::try_unchanged_struct_operand(search_input, right)? {
                return Ok(Some(proof));
            }
            return Self::try_struct_field_store_bridge(search_input, goal, true);
        }
        let Some(SyntaxProposition::Comparison {
            left:
                SyntaxTerm::AlgebraicConstructor {
                    variant: left_variant,
                    arguments: left_fields,
                    ..
                },
            operator: ComparisonOperator::Equal,
            right:
                SyntaxTerm::AlgebraicConstructor {
                    variant: right_variant,
                    arguments: right_fields,
                    ..
                },
        }) = goal_spelling.as_ref()
        else {
            return Ok(None);
        };
        if left_variant != right_variant
            || left_fields.len() != right_fields.len()
            || !is_struct_value_type(search_input, left_variant)
        {
            return Ok(None);
        }
        if let Some(read) = right_fields.first()
            && let Some(proof) = Self::try_unchanged_struct_operand(search_input, read)?
        {
            return Ok(Some(proof));
        }

        let mut proof = search_input.clone();
        for (left, right) in left_fields.iter().zip(right_fields) {
            check_verification_deadline()?;
            let equality = SyntaxProposition::Comparison {
                left: left.clone(),
                operator: ComparisonOperator::Equal,
                right: right.clone(),
            };
            let Some(field) =
                attempt::candidate_outcome(proof.driver().open_have(equality.clone()))?
            else {
                return Ok(None);
            };
            let Some(closed) = field.driver().try_struct_field_equality(&equality)? else {
                return Ok(None);
            };
            proof = closed.join()?;
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    fn try_written_field_equalities(
        search_input: &Proof<'a>,
        target: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_written_field_equalities");
        let mut pending = vec![target];
        let mut fields = Vec::new();
        while let Some(proposition) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match proposition {
                SyntaxProposition::And(left, right) => {
                    pending.push(right);
                    pending.push(left);
                }
                SyntaxProposition::Comparison {
                    left,
                    operator: ComparisonOperator::Equal,
                    right: SyntaxTerm::Field { .. },
                } if is_field_observation(left) => fields.push(proposition),
                _ => return Ok(None),
            }
        }
        if let Some(SyntaxProposition::Comparison { right, .. }) = fields.first()
            && let Some(proof) = Self::try_unchanged_struct_operand(search_input, right)?
        {
            return Ok(Some(proof));
        }
        let mut proof = search_input.clone();
        for field in fields {
            check_verification_deadline()?;
            let Some(scope) = attempt::candidate_outcome(proof.driver().open_have(field.clone()))?
            else {
                return Ok(None);
            };
            let Some(closed) = scope.driver().try_struct_field_equality(field)? else {
                return Ok(None);
            };
            proof = closed.join()?;
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Make the unchanged source read available before checking the group.
    /// The other field reads may already have indexed versions at this point.
    fn try_unchanged_struct_operand(
        search_input: &Proof<'a>,
        read: &SyntaxTerm,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_unchanged_struct_operand");
        let SyntaxTerm::Field { .. } = read else {
            return Ok(None);
        };
        let Some(anchor) = search_input
            .focused_outcome_data()
            .and_then(|outcome| outcome.premise_anchor.as_ref())
        else {
            return Ok(None);
        };
        let at = |expression| SyntaxTerm::At {
            selector: ProgramPointSelector::ProgramPoint(anchor.clone()),
            expression: Box::new(expression),
        };
        let unchanged = SyntaxProposition::Comparison {
            left: at(SyntaxTerm::Old(Box::new(read.clone()))),
            operator: ComparisonOperator::Equal,
            right: at(read.clone()),
        };
        let Some(scope) =
            attempt::candidate_outcome(search_input.driver().open_have(unchanged.clone()))?
        else {
            return Ok(None);
        };
        let Some(closed) = scope.driver().try_struct_field_equality(&unchanged)? else {
            return Ok(None);
        };
        let proof = closed.join()?;
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    pub(in crate::surface::proof) fn try_struct_field_equality(
        search_input: &Proof<'a>,
        equality: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_struct_field_equality");
        if let Some(known) =
            attempt::candidate_outcome(search_input.driver().apply_step(ProofStep::CloseByFact))?
        {
            return Ok(Some(known));
        }
        if let Some(read) = Self::try_struct_field_store_bridge(search_input, equality, true)? {
            return Ok(Some(read));
        }
        Self::try_struct_field_equalities(search_input)
    }

    /// Retain a chain of checked field equalities across recent disjoint stores.
    /// At each entry, also try the mixed-state equality with the other operand.
    pub(in crate::surface::proof) fn try_struct_field_store_bridge(
        search_input: &Proof<'a>,
        goal_spelling: &SyntaxProposition,
        allow_distinct_fields: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_struct_field_store_bridge");
        let SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } = goal_spelling
        else {
            return Ok(None);
        };
        let index = if allow_distinct_fields
            && matches!(right, SyntaxTerm::Field { .. })
            && is_field_observation(left)
        {
            1
        } else if let Some(index) = field_at_two_points(left, right) {
            index
        } else {
            return Ok(None);
        };
        let Some((
            format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
            CompareRelation::Equal,
            sides,
            true,
        )) = search_input
            .goal()
            .and_then(Proposition::machine_comparison_operands)
        else {
            return Ok(None);
        };
        let stored_side = sides[1 - index];
        let Some(right_read) = comparison_read(sides[index]) else {
            return Ok(None);
        };
        if LoadKind::of_type(format.program_type()) != Some(right_read.kind) {
            return Ok(None);
        }
        // Only the region that wrote the other side's cell can state the
        // other side as the read at its entry.
        let stored_address = comparison_read(stored_side).map(|read| read.address);
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        let kept = Resource::Memory(crate::kernel::MemoryRange::new_with_element_width(
            right_read.address.clone(),
            &crate::kernel::KernelTerm::int32_literal(0),
            &crate::kernel::KernelTerm::int32_literal(1),
            4,
        ));
        let Some(spelling) = super::surface_synthesis::synthesize_surface_resource_subject(
            &kept,
            view.parameter_binding,
            view.fixed_state.state,
            &BTreeMap::new(),
        ) else {
            return Ok(None);
        };
        let kept = CitedResource {
            kernel: kept,
            spelling,
        };
        let records = view.fixed_state.recorded_states;
        fn equality(
            proof: &Proof<'_>,
            format: MachineIntegerType,
            left: MachineOperandView<'_>,
            right: MachineOperandView<'_>,
        ) -> Option<CitedPremise> {
            let kernel = Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    format,
                    CompareRelation::Equal,
                    [left, right],
                ),
                true,
            );
            Some(CitedPremise {
                spelling: proof.structural_proposition_candidate(&kernel)?,
                kernel,
            })
        }
        let mut proof = search_input.clone();
        // Follow the writes back from the current memory, one lookup of the
        // region whose recorded footprint ends at each memory: the chain is
        // bounded by the tactic's work budget and deadline, not by how many
        // points were recorded since.
        let mut next = region_writing_memory_or_latest(
            records,
            &crate::kernel::intern_memory_ref(view.fixed_state.state.memory()),
            false,
        );
        while let Some(region) = next.take() {
            check_verification_deadline()?;
            let region = &region;
            let Ok(Resource::Footprint(footprint)) = records.footprint(region) else {
                break;
            };
            if !footprint.complete || footprint.members.is_empty() {
                break;
            }
            next = records
                .region_writing_memory(&crate::kernel::intern_memory_ref(&footprint.before))
                .cloned();
            // Read this address at each endpoint with the same version
            // selection as a written load, even when the cell was untouched.
            let at = |kind| {
                let state = records.get(&ProgramPointRef {
                    region: region.clone(),
                    kind,
                })?;
                let read = crate::kernel::canonical_read_at(
                    &state.program_point(),
                    &right_read.address,
                    right_read.kind,
                );
                crate::kernel::StoredMachineTerm::from_root(read.integer_operand()?)
            };
            let (Some(entry), Some(exit)) =
                (at(ProgramPointKind::Entry), at(ProgramPointKind::Exit))
            else {
                continue;
            };
            // The other side can equal the read at this region's entry, and
            // the goal close, where this region wrote the other side's cell
            // or the chain ends: elsewhere each attempt would check the whole
            // chain again, making a long chain quadratic.
            let closing = next.is_none()
                || stored_address.as_ref().is_none_or(|stored| {
                    footprint.members.iter().any(|member| {
                        matches!(member, Resource::Memory(range)
                        if crate::kernel::assumptions::pointers_equal_ignoring_memories(
                            range.base(),
                            stored,
                        ))
                    })
                });
            let stored = if closing
                && let Some(claim) = equality(&proof, format, stored_side, entry.operand_view())
            {
                attempt::candidate_outcome(proof.driver().have_by_fact(claim))?
                    .map(|(proof, _)| proof)
            } else {
                None
            };
            let separation = kept.separate_from(region, &footprint);
            let Some(separated) = Self::try_memory_footprint_separation(
                stored.as_ref().unwrap_or(&proof),
                &separation,
                &[FootprintProof::Members],
            )?
            else {
                continue;
            };
            let Some(bridge) = equality(
                &separated,
                format,
                exit.operand_view(),
                entry.operand_view(),
            ) else {
                continue;
            };
            let Some((preserved, _)) =
                attempt::candidate_outcome(separated.driver().have_by_fact(bridge))?
            else {
                continue;
            };
            if closing
                && let Some(closed) = attempt::candidate_outcome(
                    preserved.driver().apply_step(ProofStep::CloseByFact),
                )?
            {
                return Ok(Some(closed));
            }
            proof = preserved;
        }
        Ok(None)
    }

    /// Follow recorded stores back from the current memory, checking each
    /// read equality before trying the comparison at the earlier point.
    fn try_store_read_rewrite(
        search_input: &Proof<'a>,
        target: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_store_read_rewrite");
        use crate::kernel::proof::preservation::CellObservation;
        let outcome = search_input.focused_outcome_data().is_some();
        let mut comparison = target;
        // The outcome closer may leave an indexed comparison grouped with
        // already discharged conjuncts. The final known checks the whole goal.
        while outcome && let SyntaxProposition::And(left, _) = comparison {
            comparison = left;
        }
        // These observations can surround either operand of a raised
        // comparison. Look through them only to select a read. The
        // rewrite and final check still use the complete original goal.
        fn observed(mut term: &SyntaxTerm) -> &SyntaxTerm {
            loop {
                match term {
                    SyntaxTerm::Call { name, arguments }
                        if name == "to_integer" && arguments.len() == 1 =>
                    {
                        term = &arguments[0]
                    }
                    SyntaxTerm::CUnary {
                        operand,
                        op: CUnaryOp::Cast(CastShape { target_type, .. }),
                    } if MachineIntegerType::from_program_type(*target_type).is_some() => {
                        term = operand
                    }
                    _ => return term,
                }
            }
        }
        fn is_integer_literal(expression: &SyntaxTerm) -> bool {
            match observed(expression) {
                SyntaxTerm::IntegerLiteral(_) => true,
                SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                    value.machine_literal().is_some()
                }
                _ => false,
            }
        }
        // Signed shift definedness can group two bounds of the same read.
        // Choose the read from the upper bound and rewrite the whole goal.
        if let SyntaxProposition::And(lower, upper) = comparison
            && let SyntaxProposition::Not(lower) = lower.as_ref()
            && let SyntaxProposition::Comparison {
                left: lower_read,
                operator: ComparisonOperator::LessThan,
                right: lower_bound,
            } = lower.as_ref()
            && let SyntaxProposition::Comparison {
                left: upper_read @ SyntaxTerm::Index(..),
                operator: ComparisonOperator::LessEqual,
                right: upper_bound,
            } = upper.as_ref()
            && lower_read == upper_read
            && is_integer_literal(lower_bound)
            && is_integer_literal(upper_bound)
        {
            comparison = upper;
        }
        let SyntaxProposition::Comparison {
            left,
            operator,
            right,
        } = comparison
        else {
            return Ok(None);
        };
        if *operator == ComparisonOperator::In {
            return Ok(None);
        }
        let (left, right) = (observed(left), observed(right));
        let field_bound = *operator == ComparisonOperator::LessEqual;
        fn operand_against_literal<'e>(
            left: &'e SyntaxTerm,
            right: &'e SyntaxTerm,
        ) -> Option<&'e SyntaxTerm> {
            if is_integer_literal(right) {
                Some(left)
            } else if is_integer_literal(left) {
                Some(right)
            } else {
                None
            }
        }
        let read_operand_against_binding = || {
            [(left, right), (right, left)]
                .into_iter()
                .find_map(|(expression, bound)| {
                    if !matches!(
                        bound,
                        SyntaxTerm::Binding(_)
                            | SyntaxTerm::ProgramBinding(_)
                            | SyntaxTerm::ProgramExpression(ProgramExpression::Variable(_))
                            | SyntaxTerm::QualifiedC {
                                lowered: ProgramExpression::Variable(_),
                                ..
                            }
                    ) {
                        return None;
                    }
                    match expression {
                        SyntaxTerm::Index(..)
                        | SyntaxTerm::CUnary {
                            op: CUnaryOp::Load, ..
                        }
                        | SyntaxTerm::ProgramExpression(ProgramExpression::Load(_)) => {
                            Some(expression)
                        }
                        SyntaxTerm::BitwiseNot(operand)
                            if matches!(operand.as_ref(), SyntaxTerm::Index(..)) =>
                        {
                            Some(expression)
                        }
                        SyntaxTerm::BitwiseAnd(left, right)
                        | SyntaxTerm::BitwiseOr(left, right)
                        | SyntaxTerm::BitwiseXor(left, right)
                        | SyntaxTerm::ShiftLeft(left, right)
                        | SyntaxTerm::ShiftRight(left, right)
                            if matches!(
                                operand_against_literal(left, right),
                                Some(SyntaxTerm::Index(..))
                            ) =>
                        {
                            Some(expression)
                        }
                        _ => None,
                    }
                })
        };
        let literal_operand = operand_against_literal(left, right);
        let indexed_cell = |base: &SyntaxTerm, index: &SyntaxTerm| ResourceSubject::SavedMemory {
            base: base.clone(),
            start: index.clone(),
            end: None,
        };
        let second_cell = match (left, right) {
            (SyntaxTerm::Index(..), SyntaxTerm::Index(base, index)) if left != right => {
                Some(indexed_cell(base, index))
            }
            _ => None,
        };
        let Some(expression) = literal_operand
            .or_else(read_operand_against_binding)
            .or_else(|| second_cell.as_ref().map(|_| left))
        else {
            return Ok(None);
        };
        fn expression_memory_read(mut expression: &SyntaxTerm) -> Option<&SyntaxTerm> {
            // Find one candidate read. The checked rewrite must still close the
            // original comparison, including any other terms it depends on.
            loop {
                crate::instrumentation::record_deterministic_work(1);
                expression = match expression {
                    SyntaxTerm::Index(..)
                    | SyntaxTerm::CUnary {
                        op: CUnaryOp::Load, ..
                    }
                    | SyntaxTerm::ProgramExpression(ProgramExpression::Load(_)) => {
                        return Some(expression);
                    }
                    SyntaxTerm::BitwiseNot(operand) => operand,
                    SyntaxTerm::CUnary {
                        operand,
                        op: CUnaryOp::Cast(CastShape { target_type, .. }),
                    } if MachineIntegerType::from_program_type(*target_type).is_some() => operand,
                    SyntaxTerm::BitwiseAnd(left, right)
                    | SyntaxTerm::BitwiseOr(left, right)
                    | SyntaxTerm::BitwiseXor(left, right)
                    | SyntaxTerm::ShiftLeft(left, right)
                    | SyntaxTerm::ShiftRight(left, right) => operand_against_literal(left, right)?,
                    SyntaxTerm::Divide(dividend, divisor)
                    | SyntaxTerm::Remainder(dividend, divisor)
                        if is_integer_literal(divisor) =>
                    {
                        dividend
                    }
                    SyntaxTerm::If {
                        then_branch,
                        else_branch,
                        ..
                    } => operand_against_literal(then_branch, else_branch)?,
                    _ => return None,
                };
            }
        }
        let indexed;
        let read = match expression {
            read @ SyntaxTerm::Field { .. } if field_bound => read,
            SyntaxTerm::BitwiseAnd(read, mask)
                if *operator == ComparisonOperator::Equal
                    && matches!(left, SyntaxTerm::BitwiseAnd(..))
                    && is_integer_literal(mask)
                    && matches!(read.as_ref(), SyntaxTerm::Field { .. }) =>
            {
                read.as_ref()
            }
            SyntaxTerm::If {
                condition,
                then_branch,
                else_branch,
            } if is_integer_literal(then_branch)
                && is_integer_literal(else_branch)
                && let SyntaxProposition::Comparison {
                    left,
                    operator,
                    right,
                } = condition.as_ref()
                && *operator != ComparisonOperator::In =>
            {
                let Some(read) =
                    operand_against_literal(left, right).and_then(expression_memory_read)
                else {
                    return Ok(None);
                };
                read
            }
            _ if (literal_operand.is_none()
                || (outcome && *operator == ComparisonOperator::Equal))
                && let Some(read) = offset_read_as_index(expression) =>
            {
                indexed = read;
                &indexed
            }
            _ if let Some(read) = expression_memory_read(expression) => read,
            _ => return Ok(None),
        };
        let pointed_cell = |base| ResourceSubject::SavedMemory {
            base,
            start: SyntaxTerm::IntegerLiteral("0".into()),
            end: None,
        };
        let cell = match read {
            SyntaxTerm::Index(base, index) => Some(indexed_cell(base, index)),
            SyntaxTerm::CUnary {
                operand,
                op: CUnaryOp::Load,
            } => Some(pointed_cell(operand.as_ref().clone())),
            SyntaxTerm::ProgramExpression(ProgramExpression::Load(pointer)) => Some(pointed_cell(
                SyntaxTerm::ProgramExpression(pointer.as_ref().clone()),
            )),
            _ => None,
        };
        let cell_read = cell.is_some();
        let anchored = outcome && cell_read;
        let view = if field_bound || anchored {
            search_input.premise_fixed_state_view()
        } else {
            search_input.execution_proposition_fixed_state_view()
        };
        let Some(view) = view else {
            return Ok(None);
        };
        let state = view.fixed_state.state;
        let records = view.fixed_state.recorded_states;
        let spell = |resource: &Resource| {
            super::surface_synthesis::synthesize_surface_resource_subject(
                resource,
                view.parameter_binding,
                state,
                &BTreeMap::new(),
            )
        };
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        // Select the type of the read, not the result type of a mask, cast,
        // mathematical observation or other operation enclosing that read.
        let reads = if cell_read {
            crate::kernel::resource_tracker::scalar_cells_read_by(goal)
        } else {
            Vec::new()
        };
        let select = |resource: &Resource| {
            let Resource::Memory(range) = resource else {
                return None;
            };
            let start = range.start_pointer();
            let (address, kind) = reads.iter().find(|(address, _)| address == &start)?;
            let format = read_format(*kind, goal)?;
            Some(CellObservation::integer(address.clone(), format))
        };
        let second_cell = if let Some(cell) = second_cell {
            let Some(kept) =
                attempt::candidate_outcome(CitedResource::capture(search_input, view, cell))?
            else {
                return Ok(None);
            };
            let Some(observation) = select(&kept.kernel) else {
                return Ok(None);
            };
            Some((observation, kept))
        } else {
            None
        };
        let (observation, kept) = if let Some(cell) = cell {
            let Some(kept) =
                attempt::candidate_outcome(CitedResource::capture(search_input, view, cell))?
            else {
                return Ok(None);
            };
            let Some(observation) = select(&kept.kernel) else {
                return Ok(None);
            };
            (observation, kept)
        } else {
            let Some((format, _, [left, right], true)) = search_input
                .goal()
                .and_then(Proposition::machine_comparison_operands)
            else {
                return Ok(None);
            };
            let load_address = |operand: MachineOperandView<'_>,
                                valid_kind: fn(LoadKind) -> bool| {
                let read = comparison_read(operand)?;
                valid_kind(read.kind).then_some(read.address)
            };
            let (address, count, width) = match (field_bound, format) {
                (true, MachineIntegerType::Int32 | MachineIntegerType::UInt32) => (
                    [left, right].into_iter().find_map(|term| {
                        load_address(term, |kind| {
                            matches!(
                                kind,
                                crate::kernel::LoadKind::Int32 | crate::kernel::LoadKind::UInt32
                            )
                        })
                    }),
                    1u32,
                    4,
                ),
                (false, MachineIntegerType::Int64 | MachineIntegerType::UInt64) => (
                    [left, right].into_iter().find_map(|term| {
                        let (_, crate::kernel::MachineBinaryOp::BitwiseAnd, operands) =
                            term.binary()?
                        else {
                            return None;
                        };
                        operands.into_iter().find_map(|operand| {
                            load_address(operand, |kind| kind == LoadKind::Bits64)
                        })
                    }),
                    8u32,
                    1,
                ),
                _ => return Ok(None),
            };
            let Some(address) = address else {
                return Ok(None);
            };
            let kernel = Resource::Memory(crate::kernel::MemoryRange::new_with_element_width(
                address.clone(),
                &crate::kernel::KernelTerm::int32_literal(0),
                &crate::kernel::KernelTerm::int32_literal(count),
                width,
            ));
            let Some(spelling) = spell(&kernel) else {
                return Ok(None);
            };
            (
                CellObservation::integer(address, format),
                CitedResource { kernel, spelling },
            )
        };
        let current = crate::kernel::intern_memory_ref(state.memory());
        let mut endpoint = current.clone();
        let mut prepared = search_input.clone();
        // A single cell read starts at the region whose recorded point the
        // kernel names it at, rather than at the current memory: steps that
        // left it unchanged since, such as the lifetime ends of a function's
        // locals at its exit, need no preservation of their own, and that
        // region may be older than the recent points below.
        let named_region = if cell_read && second_cell.is_none() {
            region_naming_goal_read(search_input, records)
        } else {
            None
        };
        // Follow the writes back from the endpoint: each hop is one lookup of
        // the region whose recorded footprint ends at the endpoint, so the
        // chain is bounded by the tactic's work budget and deadline, not by
        // how many points were recorded since.
        let mut next = match &named_region {
            Some(region) if let Ok(Resource::Footprint(footprint)) = records.footprint(region) => {
                endpoint = crate::kernel::intern_memory_ref(&footprint.after);
                Some(region.clone())
            }
            _ => region_writing_memory_or_latest(records, &endpoint, false),
        };
        'regions: while let Some(region) = next.take() {
            check_verification_deadline()?;
            let Ok(Resource::Footprint(footprint)) = records.footprint(&region) else {
                break;
            };
            if !footprint.complete
                || footprint.members.is_empty()
                || (!cell_read && footprint.members.len() != 1)
                || crate::kernel::intern_memory_ref(&footprint.after) != endpoint
            {
                break;
            }
            let before = crate::kernel::intern_memory_ref(&footprint.before);
            if before == endpoint {
                break;
            }
            let mut preserved = prepared.clone();
            let mut closing = Vec::new();
            // Prepare every read at this boundary before rewriting the comparison.
            let at = |kind| {
                Some(
                    records
                        .get(&ProgramPointRef {
                            region: region.clone(),
                            kind,
                        })?
                        .program_point(),
                )
            };
            let Some(entry) = at(ProgramPointKind::Entry) else {
                break;
            };
            let Some(exit) = at(ProgramPointKind::Exit) else {
                break;
            };
            let here = state.program_point();
            for (observation, kept) in std::iter::once((&observation, &kept))
                .chain(second_cell.iter().map(|(read, kept)| (read, kept)))
            {
                let footprint_separation = kept.separate_from(&region, &footprint);
                let methods: &[FootprintProof<'_>] = if cell_read && footprint.members.len() == 1 {
                    &[FootprintProof::IndexedStore, FootprintProof::Members]
                } else {
                    &[FootprintProof::Members]
                };
                let Some(proof) =
                    attempt::candidate_outcome(Self::try_memory_footprint_separation(
                        &preserved,
                        &footprint_separation,
                        methods,
                    ))?
                    .flatten()
                else {
                    break 'regions;
                };
                let equality = |after: &ProgramPoint| {
                    let kernel = observation.equality_at(after, &entry)?;
                    Some(CitedPremise {
                        spelling: proof.structural_proposition_candidate(&kernel)?,
                        kernel,
                    })
                };
                let Some(claim) = equality(if anchored || endpoint != current {
                    &exit
                } else {
                    &here
                }) else {
                    break 'regions;
                };
                let Some((next, checked)) =
                    attempt::candidate_outcome(proof.driver().have_by_fact(claim))?
                else {
                    break 'regions;
                };
                if next.is_complete() {
                    return Ok(Some(next));
                }
                preserved = next;
                // Only the closing candidate needs a composed equality. The
                // next iteration keeps the checked links even on failure.
                if !anchored {
                    let link = if endpoint == current {
                        (checked, false)
                    } else {
                        let Some(composed) = equality(&here) else {
                            break 'regions;
                        };
                        (composed, true)
                    };
                    closing.push(link);
                }
            }
            let close = || {
                let mut candidate = preserved.clone();
                for (mut link, compose) in closing {
                    if compose {
                        (candidate, link) = candidate.driver().have_by_fact(link)?;
                    }
                    candidate = candidate.driver().apply_cited_rewrite(&link)?;
                }
                if !candidate.focused_discharged() {
                    candidate = candidate.driver().apply_step(ProofStep::CloseByFact)?;
                }
                Ok(candidate)
            };
            if let Some(proof) = attempt::candidate_outcome(close())?
                && proof.is_complete()
            {
                return Ok(Some(proof));
            }
            if !cell_read {
                break;
            }
            prepared = preserved;
            next = records.region_writing_memory(&before).cloned();
            endpoint = before;
        }
        Ok(None)
    }

    /// Transport a read from its stated old value, or prove a pointer
    /// field null by a checked equality to an earlier read of that field.
    pub(in crate::surface::proof) fn try_state_transport_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_state_transport_closure");
        if super::selected_arithmetic::machine_equality_bridge_active() {
            return Ok(None);
        }
        crate::instrumentation::measure_operation(
            "surface",
            "solve closure",
            "solve closure: state transport",
            || {
                crate::kernel::with_closure_failure_memo(|| {
                    crate::surface::proof::ProofSearch::try_state_transport_closure_candidates(
                        search_input,
                        surface_goal,
                    )
                })
            },
        )
    }

    pub(in crate::surface::proof) fn try_state_transport_closure_candidates(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_state_transport_closure_candidates");
        // Introduce the index and its guard before framing this read. Reuse
        // the ordinary indexed equality proof rather than transporting the
        // entire quantified postcondition from function entry.
        if let SyntaxProposition::ForAll { body, .. } = surface_goal
            && let SyntaxProposition::Implies(_, consequent) = body.as_ref()
            && let SyntaxProposition::Comparison {
                left: read @ SyntaxTerm::Index(..),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::Old(entry_read),
            } = consequent.as_ref()
            && read == entry_read.as_ref()
            && (search_input.focused_outcome_data().is_some()
                || search_input
                    .execution_proposition_fixed_state_view()
                    .is_some())
            && let Some((binder, introduced)) = attempt::candidate_outcome(
                search_input
                    .driver()
                    .apply_step(ProofStep::Intro)
                    .and_then(|binder| {
                        binder
                            .driver()
                            .apply_step(ProofStep::Intro)
                            .map(|introduced| (binder, introduced))
                    }),
            )?
        {
            let mut closed = introduced.is_complete().then(|| introduced.clone());
            let goal_spelling = introduced.goal_spelling();
            if closed.is_none()
                && search_input.focused_outcome_data().is_some()
                && let Some(goal) = goal_spelling.as_ref()
                && let Some(source) = old_reflexive_transport_source(goal)
            {
                closed = Self::try_history_indexed_equalities(&introduced, &source, goal)?;
            }
            let goal_spelling = introduced.goal_spelling();
            if closed.is_none()
                && let Some(target) = goal_spelling.as_ref()
            {
                closed = Self::try_indexed_read_preservation(
                    &introduced,
                    target,
                    MAX_TRANSPORT_SOURCE_POINTS,
                    true,
                )?
                .filter(Proof::is_complete);
            }
            if let Some(closed) = closed {
                let closed = binder.finish_generated_intro(&introduced, closed)?;
                return search_input
                    .finish_generated_intro(&binder, closed)
                    .map(Some);
            }
        }
        if search_input.premise_fixed_state_view().is_none() {
            return Ok(None);
        }
        if let Some(kernel) = search_input.goal()
            && old_reflexive_transport_source(surface_goal).is_some()
        {
            match Self::try_fixed_state_fact_transport(
                search_input,
                TransportSource::EarlierRead,
                &CitedPremise {
                    kernel: kernel.clone(),
                    spelling: surface_goal.clone(),
                },
                std::iter::empty(),
            ) {
                Ok(Some(proof)) if proof.is_complete() => return Ok(Some(proof)),
                Ok(_) => {}
                Err(_) => {
                    check_verification_deadline()?;
                }
            }
        }
        let SyntaxProposition::Comparison {
            left: SyntaxTerm::Field { .. },
            operator: ComparisonOperator::Equal,
            right: SyntaxTerm::IntegerLiteral(value),
        } = surface_goal
        else {
            return Ok(None);
        };
        let Some(goal) = search_input.goal().filter(|_| value == "0") else {
            return Ok(None);
        };

        // A null fact about the same field supplies the earlier observation,
        // including its precise version. Unrelated recorded program points
        // cannot supply evidence and do not need to be visited.
        fn null_read(fact: &Proposition) -> Option<(Address, Option<crate::kernel::Pointer>)> {
            if let Some(([left, right], true)) = fact.written_pointer_equality() {
                let read = if right.is_null() {
                    left
                } else if left.is_null() {
                    right
                } else {
                    return None;
                };
                return Some((read.address().clone(), Some(read)));
            }
            let ([left, right], true) = fact.written_address_equality()? else {
                return None;
            };
            let null = Address::null();
            let read = if *right == null {
                left
            } else if *left == null {
                right
            } else {
                return None;
            };
            Some((read.clone(), None))
        }
        let Some((current, pointer)) = null_read(goal) else {
            return Ok(None);
        };
        let Some(cell) = crate::kernel::logical_pointer_read_cell(&current) else {
            return Ok(None);
        };
        for fact in search_input.facts().load_equalities_mentioning(goal) {
            check_verification_deadline()?;
            let Some((earlier, previous)) = null_read(&fact) else {
                continue;
            };
            if current == earlier
                || crate::kernel::logical_pointer_read_cell(&earlier)
                    .is_none_or(|read| read.parts().1 != cell.parts().1)
            {
                continue;
            }
            let equality = match (&pointer, &previous) {
                (Some(left), Some(right)) if left.program_type() == right.program_type() => {
                    StoredConditionTerm::logical_pointer_equal(left, right)
                }
                (None, None) => StoredConditionTerm::written_address_equal(&current, &earlier),
                _ => continue,
            };
            let kernel = Proposition::condition_is(equality, true);
            let Some(spelling) = search_input.structural_proposition_candidate(&kernel) else {
                continue;
            };
            let candidate = || {
                let (proof, link) = search_input
                    .driver()
                    .have_by_fact(CitedPremise { kernel, spelling })?;
                let proof = proof.driver().apply_cited_rewrite(&link)?;
                if proof.focused_discharged() {
                    Ok(proof)
                } else {
                    proof.driver().apply_step(ProofStep::CloseByFact)
                }
            };
            if let Some(proof) = attempt::candidate_outcome(candidate())?
                && proof.is_complete()
            {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    /// A goal that reads one cell at two states, such as
    /// `owner->cell[0] == owner->phase` right after a store wrote the first
    /// side from the second, holds when nothing in between wrote that cell.
    /// That is a frame fact: carry the cell's reflexive equality from a
    /// recorded point to the goal by `transport`, whose checker takes the
    /// frame evidence (an exact `separate`, say) as its listed premises.
    pub(in crate::surface::proof) fn try_cell_frame_transport_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_cell_frame_transport_closure");
        if let Some(source) = old_reflexive_transport_source(surface_goal)
            && let Some(proof) = Self::try_execution_proposition_read_preservation(
                search_input,
                &source,
                surface_goal,
                MAX_TRANSPORT_SOURCE_POINTS,
            )?
            && proof.is_complete()
        {
            return Ok(Some(proof));
        }
        let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [left, right],
            true,
        )) = search_input
            .goal()
            .and_then(Proposition::machine_comparison_operands)
        else {
            return Ok(None);
        };
        let (Some(left), Some(right)) = (comparison_read(left), comparison_read(right)) else {
            return Ok(None);
        };
        if left.address != right.address || left.kind != right.kind || left.point == right.point {
            return Ok(None);
        }
        if !matches!(left.kind, LoadKind::Int32 | LoadKind::UInt32) {
            return Ok(None);
        }
        // A goal re-anchored at its region's ends selects the region whose
        // footprint preserves the cell; the goal as written, which lowers to
        // the same reads, closes by the preserved equality.
        let anchored = region_anchored_transport_goal(search_input, surface_goal, [&left, &right]);
        if let Some(proof) = Self::try_anchored_field_preservation(
            search_input,
            anchored.as_ref().unwrap_or(surface_goal),
            &left.address,
        )? && proof.is_complete()
        {
            return Ok(Some(proof));
        }
        Ok(None)
    }

    /// Close an implication whose algebraic guard is refuted by a checked
    /// rewrite and direct normalization. A miss does not run general solve on
    /// the guard or select the implication's connected fact component.
    pub(in crate::surface::proof) fn try_constructor_guard_refutation(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_constructor_guard_refutation");
        let Some(Proposition::Implies(guard, _)) = search_input.goal() else {
            return Ok(None);
        };
        let comparison = match guard.as_ref() {
            Proposition::Not(body) => body.as_ref(),
            guard => guard,
        };
        if !matches!(
            comparison,
            Proposition::Equal(Term::Algebraic(_), Term::Algebraic(_))
        ) {
            return Ok(None);
        }
        let goal_spelling = search_input.goal_spelling();
        let Some(antecedent) = goal_spelling
            .as_ref()
            .and_then(surface_implication_antecedent)
        else {
            return Ok(None);
        };
        let opposite = match guard.as_ref() {
            Proposition::Not(body) => body.as_ref().clone(),
            guard => Proposition::Not(Box::new(guard.clone())),
        };
        let Some(scope) = attempt::candidate_outcome(
            search_input
                .driver()
                .open_have_kernel(opposite, negate_click_proposition(&antecedent)),
        )?
        else {
            return Ok(None);
        };
        let Some(proved) = (scope).driver().try_direct_model_equality_rewrite_closure() else {
            check_verification_deadline()?;
            return Ok(None);
        };
        let Some((joined, opposite)) = attempt::candidate_outcome(proved.join_cited())? else {
            return Ok(None);
        };
        let Some(introduced) =
            attempt::candidate_outcome(joined.driver().apply_step(ProofStep::Intro))?
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(Self::close_refuted_fact(&introduced, &opposite))?
            .map(|closed| joined.finish_generated_intro(&introduced, closed))
            .transpose()
    }

    // Walk consecutive implication guards without retaining a dispatcher
    // frame for each. Each guard keeps its checked introduction, contradiction
    // probes, and named-premise extraction before the body is simplified.
    #[inline(never)]
    pub(in crate::surface::proof) fn try_implication_solve_closure(
        search_input: &Proof<'a>,
        surface_antecedent: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_implication_solve_closure");
        let mut base = search_input.clone();
        let mut next_spelling = surface_antecedent.clone();
        let mut available_facts = introduced_facts.to_vec();
        let mut openings = Vec::new();
        let mut closed = 'intro: loop {
            let Some(Proposition::Implies(guard, _)) = base.goal() else {
                return Ok(None);
            };
            let antecedent = CitedPremise {
                kernel: guard.as_ref().clone(),
                spelling: next_spelling,
            };
            let Some(mut introduced) =
                attempt::candidate_outcome(base.driver().apply_step(ProofStep::Intro))?
            else {
                return Ok(None);
            };
            // The introduced antecedent itself is the uniquely selected
            // contradiction candidate. This is a constant-size probe:
            // `Contradiction` checks that exact fact and its indexed
            // opposite, without scanning ambient path facts.
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_introduced_antecedent_contradiction(
                    &(introduced),
                    &antecedent,
                )?
            {
                openings.push((base, introduced));
                break closed;
            }
            // A selected execution path can make the antecedent false through a
            // short derivation rather than an already-indexed exact opposite.
            // Prove and retain that opposite first; after `intro`, ordinary
            // contradiction checks the two explicit facts.
            if let Some(scope) = attempt::candidate_outcome(base.driver().open_have_kernel(
                crate::surface::proof::surface_lowering::lowered_negation(
                    antecedent.kernel.clone(),
                ),
                SyntaxProposition::Not(Box::new(antecedent.spelling.clone())),
            ))? && let Some(proved) = (scope).driver().try_solve_closure()?
                && let Some(with_opposite) = attempt::candidate_outcome(proved.join())?
                && let Some(with_antecedent) =
                    attempt::candidate_outcome(with_opposite.driver().apply_step(ProofStep::Intro))?
                && let Some(closed) = attempt::candidate_outcome(Self::close_refuted_fact(
                    &with_antecedent,
                    &antecedent,
                ))?
            {
                openings.push((with_opposite, with_antecedent));
                break closed;
            }
            openings.push((base, introduced.clone()));
            let conjuncts = if matches!(antecedent.spelling, SyntaxProposition::And(..)) {
                let Some(leaves) = antecedent.written_conjuncts() else {
                    return Ok(None);
                };
                leaves
            } else {
                Vec::new()
            };
            for conjunct in &conjuncts {
                let Some(extracted) =
                    attempt::candidate_outcome(Self::publish_selected_fact(&introduced, conjunct))?
                else {
                    return Ok(None);
                };
                introduced = extracted;
                if introduced.is_complete() {
                    break 'intro introduced;
                }
                // Each conjunct is probed as a curried antecedent would be:
                // `a and b implies c` closes where `a implies b implies c`
                // does, when the facts hold a conjunct's exact opposite.
                if let Some(closed) =
                    crate::surface::proof::ProofSearch::try_introduced_antecedent_contradiction(
                        &(introduced),
                        conjunct,
                    )?
                {
                    break 'intro closed;
                }
            }
            available_facts.push(antecedent);
            available_facts.extend(conjuncts.iter().cloned());
            // Introducing this guard can make a previously introduced
            // conditional premise usable. Select its written consequent
            // and let an ordinary checked implication application discharge the
            // guard; do not branch over possible guard values.
            for index in 0..available_facts.len() {
                let mut current = index;
                while let (
                    Proposition::Implies(_, conclusion),
                    SyntaxProposition::Implies(_, spelling),
                ) = (
                    &available_facts[current].kernel,
                    &available_facts[current].spelling,
                ) {
                    let Some(extracted) = attempt::candidate_outcome(Self::publish_selected_fact(
                        &introduced,
                        &CitedPremise {
                            kernel: conclusion.as_ref().clone(),
                            spelling: spelling.as_ref().clone(),
                        },
                    ))?
                    else {
                        break;
                    };
                    introduced = extracted;
                    if introduced.is_complete() {
                        break 'intro introduced;
                    }
                    current = available_facts.len();
                    available_facts.push(CitedPremise {
                        kernel: conclusion.as_ref().clone(),
                        spelling: spelling.as_ref().clone(),
                    });
                }
            }
            let goal_spelling = introduced.goal_spelling();
            if !conjuncts.is_empty()
                && let Some(surface_goal) = goal_spelling.as_ref()
                && let Some(kernel) = introduced.goal()
                && old_reflexive_transport_source(surface_goal).is_some()
            {
                match Self::try_fixed_state_fact_transport(
                    &introduced,
                    TransportSource::EarlierRead,
                    &CitedPremise {
                        kernel: kernel.clone(),
                        spelling: surface_goal.clone(),
                    },
                    conjuncts.iter().cloned(),
                ) {
                    Ok(Some(transported)) if transported.is_complete() => {
                        break transported;
                    }
                    Ok(_) => {}
                    Err(_) => check_verification_deadline()?,
                }
            }
            if let Some(split) = crate::surface::proof::ProofSearch::try_upper_bound_split_closure(
                &(introduced),
                &available_facts,
            )? {
                break split;
            }
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&(introduced))?
            {
                break closed;
            }
            let goal_spelling = introduced.goal_spelling();
            if matches!(introduced.goal(), Some(Proposition::Implies(_, _)))
                && let Some(next) = goal_spelling
                    .as_ref()
                    .and_then(surface_implication_antecedent)
            {
                base = introduced;
                next_spelling = next;
                continue;
            }
            let Some(closed) = Self::try_solve_closure_with_facts(&introduced, &available_facts)?
            else {
                return Ok(None);
            };
            break closed;
        };
        for (parent, introduced) in openings.into_iter().rev() {
            closed = parent.finish_generated_intro(&introduced, closed)?;
        }
        Ok(Some(closed))
    }

    /// Compare the written descriptors with recorded separation facts. Each
    /// proposed equality is applied by ordinary rewrite; there is no call to
    /// solve or transport inside the candidate proof. The tactic work budget
    /// bounds selection, and at most sixteen separation facts are attempted.
    pub(in crate::surface::proof) fn try_resource_descriptor_rewrite_closure(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_resource_descriptor_rewrite_closure");
        let goal_spelling = search_input.goal_spelling();
        let Some(target @ SyntaxProposition::Separate { .. }) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let Some(surfaces) = search_input.context_surface_propositions() else {
            return Ok(None);
        };
        let written_sources = surfaces
            .requirement_kernel_atoms_for_search()
            .filter(|fact| matches!(fact, Proposition::ResourceSeparate { .. }))
            .take(16)
            .map(|fact| {
                surfaces
                    .recorded_requirement_surface(fact)
                    .expect("requirement atoms retain their enclosing source clause")
                    .clone()
            });
        for source in Self::recorded_entry_separation_sources(search_input, target)
            .into_iter()
            .chain(written_sources)
        {
            check_verification_deadline()?;
            let mut source = &source;
            while let SyntaxProposition::At { proposition, .. } = source {
                source = proposition;
            }
            let Some(steps) = resource_descriptor_rewrite_steps(target, source) else {
                continue;
            };
            let mut candidate = Some(search_input.clone());
            for step in steps {
                let Some(proof) = candidate.take() else {
                    break;
                };
                candidate = attempt::candidate_outcome(proof.driver().apply_step(step))?;
            }
            if let Some(proof) = candidate
                && (proof.focused_discharged() || proof.is_complete())
            {
                return Ok(Some(proof));
            }
        }
        Ok(None)
    }

    fn recorded_entry_separation_sources(
        proof: &Proof<'a>,
        target: &SyntaxProposition,
    ) -> Vec<SyntaxProposition> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("recorded_entry_separation_sources");
        use crate::surface::{ContractSegmentSurface, ResourceSubject};
        let Some(view) = proof.premise_fixed_state_view() else {
            return Vec::new();
        };
        let points = view.fixed_state.recorded_states;
        let Some((entry, sources)) = &points.entry_separation_sources else {
            return Vec::new();
        };
        let Some(selector) = points.point_name(*entry) else {
            return Vec::new();
        };
        let Some(mut goal) = proof.goal() else {
            return Vec::new();
        };
        while let Proposition::And(stated, _) = goal {
            goal = stated;
        }
        let (
            SyntaxProposition::Separate { left, right },
            Proposition::ResourceSeparate {
                left: goal_left,
                right: goal_right,
            },
        ) = (target, goal)
        else {
            return Vec::new();
        };
        let anchor = |expression: &SyntaxTerm| match expression {
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(_)) => expression.clone(),
            _ => SyntaxTerm::At {
                selector: selector.clone(),
                expression: Box::new(expression.clone()),
            },
        };
        let source = |resource: &Resource, goal: &Resource, written: &ResourceSubject| {
            if resource == goal {
                return Some(written.clone());
            }
            let Resource::Memory(range) = resource else {
                return None;
            };
            let segment = sources.ranges.get(range)?;
            let ContractSegmentSurface::Range { base, start, end } = &segment.surface else {
                return None;
            };
            Some(ResourceSubject::SavedMemory {
                base: anchor(base),
                start: anchor(start),
                end: Some(anchor(end)),
            })
        };
        sources
            .facts
            .iter()
            .take(16)
            .filter_map(|fact| {
                crate::instrumentation::record_deterministic_work(1);
                let Proposition::ResourceSeparate { left: a, right: b } = fact else {
                    return None;
                };
                Some(SyntaxProposition::Separate {
                    left: source(a, goal_left, left)?,
                    right: source(b, goal_right, right)?,
                })
            })
            .collect()
    }

    /// Search chooses enclosing separated regions; replay cites containment
    /// and the ordinary restriction law. No store invokes this planner.
    pub(in crate::surface::proof) fn try_resource_separation_restriction_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
        indexed_read: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_resource_separation_restriction_closure");
        let SyntaxProposition::Separate { left, right } = surface_goal else {
            return Ok(None);
        };
        let Some(mut kernel_goal) = search_input.goal() else {
            return Ok(None);
        };
        // Resource lowering appends formation conditions to the stated fact.
        // Planning retains and proves the complete Surface goal below.
        while let Proposition::And(stated, _) = kernel_goal {
            kernel_goal = stated;
        }
        let Proposition::ResourceSeparate {
            left: goal_left,
            right: goal_right,
        } = kernel_goal
        else {
            return Ok(None);
        };
        if !matches!(
            (goal_left.as_ref(), goal_right.as_ref()),
            (Resource::Memory(_), Resource::Memory(_))
        ) {
            return Ok(None);
        }
        let Some(view) = search_input.premise_fixed_state_view() else {
            return Ok(None);
        };
        // A covering range can be based on a pointer bound by an enclosing
        // match or a value retained at a recorded program point.
        let _binder_names = search_input.requirement_binder_name_scope();
        let _recorded_points = super::surface_synthesis::SynthesisRecordedPointsScope::enter(
            view.fixed_state.recorded_states,
        );
        let mut candidates = search_input
            .facts()
            .assumptions()
            .resource_separation_candidates(goal_left, goal_right)
            .unwrap_or_default()
            .into_iter()
            .cloned()
            .collect::<Vec<_>>();
        let Resource::Memory(separated) = goal_left.as_ref() else {
            return Ok(None);
        };
        for fact in view.fixed_state.state.resources().facts() {
            // A range in another object holds none of the separated bytes. It may
            // also be a temporary's, which the source gives no name.
            if fact.is_own()
                && matches!(fact.resource(), Resource::Memory(range)
                    if !range.base().is_in_another_block(separated.base()))
            {
                candidates.push(Proposition::ResourceSeparate {
                    left: Box::new(fact.resource().clone()),
                    right: goal_right.clone(),
                });
            }
        }
        let goal_a = CitedResource::new(goal_left, left);
        let goal_b = CitedResource::new(goal_right, right);
        for candidate in candidates {
            check_verification_deadline()?;
            let Proposition::ResourceSeparate { left: a, right: b } = &candidate else {
                continue;
            };
            if !matches!(
                (a.as_ref(), b.as_ref()),
                (Resource::Memory(_), Resource::Memory(_))
            ) {
                continue;
            }
            if a == goal_left && b == goal_right {
                continue;
            }
            // The goal already owns exact spellings for these resources,
            // including reads at its selected historical points. Keep those
            // names instead of reconstructing them from the current state.
            let source = |resource: &Resource| {
                if resource == goal_left.as_ref() {
                    return Ok(left.clone());
                }
                if resource == goal_right.as_ref() {
                    return Ok(right.clone());
                }
                super::surface_synthesis::synthesize_surface_resource_subject(
                    resource,
                    view.parameter_binding,
                    view.fixed_state.state,
                    &BTreeMap::new(),
                )
                .ok_or_else(|| {
                    search_input.step_error("a separation restriction source has no Surface form")
                })
            };
            let a = CitedResource::new(a, &source(a)?);
            let b = CitedResource::new(b, &source(b)?);
            for (a, b) in [(&a, &b), (&b, &a)] {
                let premises = [a.separate(b), a.contains(&goal_a), b.contains(&goal_b)];
                let mut proof = search_input.clone();
                let mut proved = Vec::with_capacity(premises.len());
                for (index, premise) in premises.iter().enumerate() {
                    let Some(scope) = attempt::candidate_outcome(
                        proof
                            .driver()
                            .open_have_kernel(premise.kernel.clone(), premise.spelling.clone()),
                    )?
                    else {
                        break;
                    };
                    // Never recursively search for a larger separation here.
                    let closed = if index == 0 {
                        scope.driver().try_direct_logical_closure()?
                    } else if indexed_read
                        && let Some(step) = Self::indexed_containment_step(&premise.spelling)
                        && let Some(closed) =
                            attempt::candidate_outcome(scope.driver().apply_step_then_close(step))?
                    {
                        Some(closed)
                    } else {
                        scope
                            .driver()
                            .try_solve_closure_with_facts(introduced_facts)?
                    };
                    let Some(closed) = closed else {
                        break;
                    };
                    let (next, checked) = closed.join_cited()?;
                    proof = next;
                    proved.push(checked);
                }
                if proved.len() != premises.len() {
                    continue;
                }
                proof = proof.driver().apply_cited_planned_theorem(
                    TheoremApplication {
                        name: "click::separation::separate_restrict".into(),
                        arguments: vec![
                            a.argument(),
                            b.argument(),
                            goal_a.argument(),
                            goal_b.argument(),
                        ]
                        .into(),
                    },
                    &proved,
                )?;
                if proof.is_complete() || proof.goal() != search_input.goal() {
                    return Ok(Some(proof));
                }
                if let Some(closed) = Self::try_direct_logical_closure(&proof)? {
                    return Ok(Some(closed));
                }
            }
        }
        Ok(None)
    }

    /// Follow assumed `contains` facts from a named resource to what the goal
    /// says it contains, as after a fold said the resource still covers what
    /// it did when it was opened. Expansion writes one `contains_trans` per
    /// link, and replay searches for none.
    fn try_resource_contains_chain_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_resource_contains_chain_closure");
        let SyntaxProposition::Contains { parent, .. } = surface_goal else {
            return Ok(None);
        };
        let Some(mut kernel_goal) = search_input.goal() else {
            return Ok(None);
        };
        while let Proposition::And(stated, _) = kernel_goal {
            kernel_goal = stated;
        }
        let Proposition::ResourceContains {
            parent: goal_parent,
            child: goal_child,
        } = kernel_goal
        else {
            return Ok(None);
        };
        // One range contains another by their bounds, which other steps prove.
        if matches!(goal_parent.as_ref(), Resource::Memory(_)) {
            return Ok(None);
        }
        let Some(chain) = crate::kernel::search::resource_contains_chain(
            search_input.facts().assumptions(),
            goal_parent,
            goal_child,
        ) else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        let root = CitedResource::new(goal_parent, parent);
        let mut reached: Option<CitedResource> = None;
        for fact in &chain {
            let (
                Proposition::ResourceContains { child, .. },
                Some(SyntaxProposition::Contains {
                    parent,
                    child: name,
                }),
            ) = (fact, search_input.unsigned_surface_fact(fact))
            else {
                return Err(search_input
                    .step_error("a containment this goal follows from has no Surface form"));
            };
            let next = CitedResource::new(child, &name);
            if let Some(middle) = &reached {
                let link = CitedPremise {
                    kernel: fact.clone(),
                    spelling: SyntaxProposition::Contains {
                        parent,
                        child: name,
                    },
                };
                proof = proof.driver().apply_cited_planned_theorem(
                    TheoremApplication {
                        name: "click::separation::contains_trans".into(),
                        arguments: vec![root.argument(), middle.argument(), next.argument()].into(),
                    },
                    &[root.contains(middle), link],
                )?;
            }
            reached = Some(next);
        }
        if proof.is_complete() || proof.goal() != search_input.goal() {
            return Ok(Some(proof));
        }
        Self::try_direct_logical_closure(&proof)
    }

    /// Expand separation from a conjunction through the existing library laws.
    /// Only search recurses over the descriptor; replay applies each law once.
    pub(in crate::surface::proof) fn try_resource_star_separation_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_resource_star_separation_closure");
        let SyntaxProposition::Separate { left, right } = surface_goal else {
            return Ok(None);
        };
        let Some(mut kernel) = search_input.goal() else {
            return Ok(None);
        };
        while let Proposition::And(first, _) = kernel {
            kernel = first;
        }
        let Proposition::ResourceSeparate { left: a, right: b } = kernel else {
            return Ok(None);
        };
        let first = CitedResource::new(a, left);
        let second = CitedResource::new(b, right);
        let (star, [a, b], other, reversed) = if let Some(pair) = first.children() {
            (&first, pair, &second, false)
        } else if let Some(pair) = second.children() {
            (&second, pair, &first, true)
        } else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        let mut premises = Vec::new();
        for child in [&a, &b] {
            check_verification_deadline()?;
            let claim = if reversed {
                other.separate(child)
            } else {
                child.separate(other)
            };
            let scope = proof
                .driver()
                .open_have_kernel(claim.kernel, claim.spelling)?;
            let Some(closed) = scope
                .driver()
                .try_solve_closure_with_facts(introduced_facts)?
            else {
                return Ok(None);
            };
            let (next, fact) = closed.join_cited()?;
            proof = next;
            if reversed {
                proof = proof.driver().apply_cited_planned_theorem(
                    TheoremApplication {
                        name: "click::separation::separate_symm".into(),
                        arguments: vec![other.argument(), child.argument()].into(),
                    },
                    &[fact],
                )?;
                premises.push(child.separate(other));
            } else {
                premises.push(fact);
            }
        }
        proof = proof.driver().apply_cited_planned_theorem(
            TheoremApplication {
                name: "click::separation::separate_star".into(),
                arguments: vec![a.argument(), b.argument(), other.argument()].into(),
            },
            &premises,
        )?;
        if reversed {
            proof = proof.driver().apply_cited_planned_theorem(
                TheoremApplication {
                    name: "click::separation::separate_symm".into(),
                    arguments: vec![star.argument(), other.argument()].into(),
                },
                &[star.separate(other)],
            )?;
        }
        if proof.is_complete() || proof.goal() != search_input.goal() {
            Ok(Some(proof))
        } else {
            Self::try_direct_logical_closure(&proof)
        }
    }

    /// Refines the Proof-owned Surface goal through audited scopes and steps.
    /// The caller cannot supply a second description of the judgment: this
    /// syntax is the view paired with the kernel goal in `PropositionObligation`.
    /// Keep branch-local proof/syntax temporaries out of this recursive frame.
    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_solve_closure_with_facts(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_solve_closure_with_facts");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        if search_input.has_conjunctive_goal() {
            return crate::surface::proof::ProofSearch::try_structural_and_solve_closure(
                search_input,
                introduced_facts,
            );
        }
        if matches!(
            goal,
            Proposition::Or(..) | Proposition::SequenceMembership { .. }
        ) {
            return Self::try_structural_or_solve_closure(
                search_input,
                goal,
                surface_goal,
                introduced_facts,
            );
        }
        if matches!(goal, Proposition::Implies(_, _))
            && let Some(surface_antecedent) = surface_implication_antecedent(surface_goal)
        {
            return crate::surface::proof::ProofSearch::try_implication_solve_closure(
                search_input,
                &surface_antecedent,
                introduced_facts,
            );
        }
        if let (SyntaxProposition::Exists { .. }, Proposition::Exists { var, body, .. }) =
            (surface_goal, goal)
            && let Some(closed) =
                crate::surface::proof::ProofSearch::try_constructor_witness_exists_closure(
                    search_input,
                    **var,
                    body,
                    introduced_facts,
                )?
        {
            return Ok(Some(closed));
        }
        match (surface_goal, goal) {
            (SyntaxProposition::Exists { .. }, goal @ Proposition::Exists { .. })
                if quantified_external_range_goal(goal) =>
            {
                crate::surface::proof::ProofSearch::try_structural_exists_solve_closure(
                    search_input,
                    introduced_facts,
                )
            }
            (
                SyntaxProposition::ForAll { .. } | SyntaxProposition::RangeAll { .. },
                Proposition::ForAll { .. },
            ) => crate::surface::proof::ProofSearch::try_structural_forall_solve_closure(
                search_input,
                surface_goal,
                introduced_facts,
            ),
            // A predicate goal can follow from a separate proof of its
            // body. Search guards against revisiting the same definition.
            (SyntaxProposition::PredicateCall { name, .. }, _) => {
                crate::surface::proof::ProofSearch::try_structural_predicate_solve_closure(
                    search_input,
                    name,
                    introduced_facts,
                )
            }
            _ => Ok(None),
        }
    }

    /// `exists v { x == C(.., v, ..) }` where the facts already give `x` a
    /// constructor `C(.., t, ..)` of the same variant: the witness is `t`,
    /// read off that constructor, as a proof would name it with `witness`.
    /// One lookup in the constructor index; the checked `witness` step and
    /// an ordinary closure of the instance decide it.
    #[inline(never)]
    pub(in crate::surface::proof) fn try_constructor_witness_exists_closure(
        search_input: &Proof<'a>,
        var: Variable,
        body: &Proposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_constructor_witness_exists_closure");
        use crate::kernel::{AlgebraicTermNode, AlgebraicValue};
        let Proposition::Equal(Term::Algebraic(left), Term::Algebraic(right)) = body else {
            return Ok(None);
        };
        fn witness_scalar(value: &ProgramValue) -> Option<crate::kernel::MachineOperandView<'_>> {
            if let ProgramValue::Bool(word) = value {
                return Some(word.operand_view());
            }
            let (carrier, word) = value.written_integer_operand()?;
            (carrier.bits() <= 64).then_some(word)
        }
        use crate::surface::proof_diagnostics::render::diagnostic_written_variable;
        let is_bound = |field: &AlgebraicValue| match field {
            AlgebraicValue::Program(value) => {
                witness_scalar(value).and_then(diagnostic_written_variable) == Some(var)
            }
            _ => false,
        };
        // The written pattern and the value it describes, in either order.
        let split = |pattern: &crate::kernel::AlgebraicTerm| match &pattern.node {
            AlgebraicTermNode::Constructor { variant, fields } => fields
                .iter()
                .position(is_bound)
                .map(|index| (variant.clone(), index)),
            _ => None,
        };
        let Some((value, (variant, index))) = split(right.old_form())
            .map(|found| (left, found))
            .or_else(|| split(left.old_form()).map(|found| (right, found)))
        else {
            return Ok(None);
        };
        let Some(known) = search_input
            .facts()
            .assumptions()
            .known_algebraic_constructor(value.old_form())
        else {
            return Ok(None);
        };
        let AlgebraicTermNode::Constructor {
            variant: known_variant,
            fields,
        } = &known.node
        else {
            return Ok(None);
        };
        let Some(AlgebraicValue::Program(field)) =
            fields.get(index).filter(|_| *known_variant == variant)
        else {
            return Ok(None);
        };
        // A constant is written as itself; any other value by the local,
        // parameter or binder that holds it.
        let word = witness_scalar(field);
        let constant = word.is_some_and(crate::kernel::MachineOperandView::is_written_word_literal);
        let variable = word.and_then(diagnostic_written_variable);
        let spelled = if constant {
            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                field.clone(),
            )))
        } else if let ProofContext::Pure(context) = search_input.context.as_ref() {
            // A theorem's values are its parameters and binders, by name.
            let (intro_names, local_names) = search_input.binder_variable_names();
            context
                .theorem_context
                .values
                .iter()
                .find(|(_, value)| *value == field)
                .map(|(name, _)| SurfaceBinder::from(name))
                .or_else(|| {
                    variable.and_then(|variable| {
                        context
                            .source_names
                            .get(&variable)
                            .cloned()
                            .or_else(|| local_names.get(&variable).cloned())
                            .or_else(|| intro_names.get(&variable).cloned())
                    })
                })
                .map(|name| {
                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable((name).into()))
                })
        } else {
            search_input.premise_fixed_state_view().and_then(|view| {
                super::surface_synthesis::synthesize_surface_value(
                    field,
                    view.parameter_binding,
                    view.fixed_state.state,
                )
            })
        };
        let Some(spelled) = spelled else {
            return Ok(None);
        };
        check_verification_deadline()?;
        let witness = ProofWitness::single(spelled);
        let Some(introduced) = attempt::candidate_outcome(
            search_input
                .driver()
                .apply_step(ProofStep::Witness(witness)),
        )?
        else {
            return Ok(None);
        };
        crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
            &(introduced),
            introduced_facts,
        )
    }

    // These helpers preserve the dispatcher's search order and checked steps;
    // their stack storage is needed only for the selected connective.
    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_exists_solve_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_exists_solve_closure");
        let ProofContext::Execution(context) = search_input.context.as_ref() else {
            return Ok(None);
        };
        let mut candidates = Vec::new();
        for argument in context.arguments {
            if argument.machine_word(MachineIntegerType::Int32).is_some() {
                candidates.push(SyntaxTerm::ProgramExpression(argument.clone()));
            }
        }
        // The range-loadability source slice has no witness in its call
        // arguments, so zero is the deterministic fallback.  It is tried
        // after call arguments to keep this operation useful for other
        // source-backed existential requirements without searching ambient
        // facts.
        candidates.push(SyntaxTerm::ProgramExpression(ProgramExpression::value(
            crate::kernel::int32(0),
        )));
        for value in candidates {
            check_verification_deadline()?;
            let witness = ProofWitness::single(value);
            let Some(introduced) = attempt::candidate_outcome(
                search_input
                    .driver()
                    .apply_step(ProofStep::Witness(witness)),
            )?
            else {
                continue;
            };
            if let Some(closed) = crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
                &(introduced),
                introduced_facts,
            )? {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_forall_solve_closure(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_forall_solve_closure");
        if let Some(enumerated) = crate::surface::proof::ProofSearch::try_finite_forall_enumeration(
            search_input,
            surface_goal,
        )? {
            return Ok(Some(enumerated));
        }
        match attempt::candidate_outcome(search_input.driver().apply_step(ProofStep::Intro))? {
            Some(introduced) => crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
                &introduced,
                introduced_facts,
            )?
            .map(|closed| search_input.finish_generated_intro(&introduced, closed))
            .transpose(),
            None => Ok(None),
        }
    }

    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_and_solve_closure(
        search_input: &Proof<'a>,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_and_solve_closure");
        let (split_proof, split, ids) = search_input.split_focused_both()?;
        let marker = split_proof.conjunction_checkpoint(ids)?;
        let Some(left) = crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
            &(split_proof.focus_branch(ids[0])?),
            introduced_facts,
        )?
        else {
            return Ok(None);
        };
        let Some(right) = crate::surface::proof::ProofSearch::try_solve_closure_with_facts(
            &(left.focus_branch(ids[1])?),
            introduced_facts,
        )?
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(right.join_focused_both(&marker, split, ids))
    }

    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_predicate_solve_closure(
        search_input: &Proof<'a>,
        name: &str,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_predicate_solve_closure");
        let Some(_guard) = PredicateSearchGuard::enter(name) else {
            return Ok(None);
        };
        let (Some(goal), Some(spelling)) = (search_input.goal(), search_input.goal_spelling())
        else {
            return Ok(None);
        };
        let source = CitedPremise {
            kernel: goal.clone(),
            spelling,
        };
        let Some((unfolded, exposed)) =
            attempt::candidate_outcome(search_input.driver().apply_cited_reveal(&source))?
        else {
            return Ok(None);
        };
        let prove_body = |proof: &Proof<'a>| {
            let Some(scope) = attempt::candidate_outcome(
                proof
                    .driver()
                    .open_have_kernel(exposed.body.kernel.clone(), exposed.body.spelling.clone()),
            )?
            else {
                return Ok(None);
            };
            let Some(closed) = scope
                .driver()
                .try_solve_closure_with_facts(introduced_facts)?
            else {
                return Ok(None);
            };
            let proof = closed.join()?;
            let Some(applied) =
                attempt::candidate_outcome(proof.driver().apply_cited_fact(&exposed.fold, None))?
            else {
                return Ok(None);
            };
            attempt::candidate_outcome(applied.driver().apply_step(ProofStep::CloseByFact))
        };
        if let Some(closed) = prove_body(&unfolded)? {
            return Ok(Some(closed));
        }
        // A premise at another snapshot is a separate application. Open it
        // explicitly so both its body and its exact source spelling are
        // available to ordinary instantiation and preservation search.
        for source in search_input.facts().mentioning_predicate(&name.to_string()) {
            check_verification_deadline()?;
            let Proposition::Predicate { .. } = source else {
                continue;
            };
            let surface = search_input
                .structural_proposition_candidate(source)
                .ok_or_else(|| {
                    search_input
                        .step_error("selected predicate premise has no structural Surface spelling")
                })?;
            let premise = CitedPremise {
                kernel: source.clone(),
                spelling: surface,
            };
            let Some((opened, _)) =
                attempt::candidate_outcome(unfolded.driver().apply_cited_reveal(&premise))?
            else {
                continue;
            };
            if let Some(closed) = prove_body(&opened)? {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    #[inline(never)]
    pub(in crate::surface::proof) fn try_structural_or_solve_closure(
        search_input: &Proof<'a>,
        goal: &Proposition,
        surface: &SyntaxProposition,
        introduced_facts: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_structural_or_solve_closure");
        // The membership rule exposes a checked disjunction, or a
        // single comparison for a singleton. Keep each arm with its name.
        let membership = crate::kernel::sequence_membership_view(goal);
        let raised;
        let (view, surface) = if let Some(view) = &membership {
            let Some(spelling) = search_input.structural_proposition_candidate(view) else {
                return Ok(None);
            };
            raised = spelling;
            (view, &raised)
        } else {
            (goal, surface)
        };
        let choices = if let Proposition::Or(left, right) = view {
            let Some((l, r)) = surface_logical_children(surface, false) else {
                return Ok(None);
            };
            [Some((left.as_ref(), l)), Some((right.as_ref(), r))]
        } else {
            [Some((view, surface.clone())), None]
        };
        for (kernel, surface) in choices.into_iter().flatten() {
            let selected = (|| {
                let Some(scope) = attempt::candidate_outcome(
                    search_input
                        .driver()
                        .open_have_kernel(kernel.clone(), surface),
                )?
                else {
                    return Ok(None);
                };
                let Some(scope) = (scope)
                    .driver()
                    .try_solve_closure_with_facts(introduced_facts)?
                else {
                    return Ok(None);
                };
                let Some(joined) = attempt::candidate_outcome(scope.join())? else {
                    return Ok(None);
                };
                attempt::candidate_outcome(joined.driver().apply_step(ProofStep::CloseByFact))
            })();
            if let Some(selected) = selected? {
                return Ok(Some(selected));
            }
        }
        Ok(None)
    }

    /// Proves the kernel's deterministic constant-bounded universal table as
    /// checked nested `have` scopes, then closes with the ordinary
    /// `Enumerate` rule. Candidate discovery is output-sensitive in the
    /// explicit instance table; each non-vacuous instance recursively uses
    /// the same retained Proof search and no ambient universal scan.
    pub(in crate::surface::proof) fn try_finite_forall_enumeration(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_finite_forall_enumeration");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        let Some(instances) = crate::kernel::finite_forall_goal_instances(goal, true) else {
            return Ok(None);
        };
        // Local unfolding has already made the quantifier explicit. Use
        // its written binders, including the range syntax for universals.
        let mut binder_names = Vec::new();
        let mut surface_body = surface_goal.clone();
        loop {
            match surface_body {
                SyntaxProposition::ForAll { name, body, .. } => {
                    binder_names.push(name);
                    surface_body = *body;
                }
                SyntaxProposition::RangeAll {
                    start,
                    end,
                    item,
                    body,
                    ..
                } => {
                    binder_names.push(item.clone());
                    let bound = item.reference();
                    surface_body = SyntaxProposition::Implies(
                        Box::new(SyntaxProposition::And(
                            Box::new(SyntaxProposition::Comparison {
                                left: start,
                                operator: ComparisonOperator::LessEqual,
                                right: bound.clone(),
                            }),
                            Box::new(SyntaxProposition::Comparison {
                                left: bound,
                                operator: ComparisonOperator::LessThan,
                                right: end,
                            }),
                        )),
                        body,
                    );
                    break;
                }
                _ => break,
            }
        }
        if binder_names.is_empty() {
            return Ok(None);
        }

        let mut binder_types = Vec::new();
        let mut kernel_body = goal;
        while let Proposition::ForAll { sort, body, .. } = kernel_body {
            let Some(ty) = sort.machine_integer_type() else {
                return Ok(None);
            };
            binder_types.push(ty);
            kernel_body = body;
        }
        let mut proof = search_input.clone();
        for (values, instance) in instances {
            check_verification_deadline()?;
            let Some(instance) = instance else {
                return Ok(None);
            };
            if values.len() != binder_names.len() {
                return Ok(None);
            }
            if matches!(
                normalize_proposition(&instance),
                NormalizedProposition::True
            ) {
                continue;
            }
            if values.len() != binder_types.len() {
                return Ok(None);
            }
            let Some(value_expressions) = values
                .iter()
                .zip(&binder_types)
                .map(|(value, &ty)| {
                    let value =
                        ty.constant_value(crate::kernel::MachineIntegerConstant::from_term_bits(
                            ty,
                            (*value as u128) & ty.mask(),
                        ))?;
                    Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                        value,
                    )))
                })
                .collect::<Option<Vec<_>>>()
            else {
                return Ok(None);
            };
            let substitutions = binder_names
                .iter()
                .cloned()
                .zip(value_expressions)
                .collect::<BTreeMap<_, _>>();
            let Ok(surface_instance) = substitute_click_proposition(&surface_body, &substitutions)
            else {
                return Ok(None);
            };
            // An instance whose guard is constant true is stated as its
            // conclusion: that is the fact a later instance's proof cites, and
            // `enumerate()` reads the table through the same normalization.
            let (instance, surface_instance) = match (instance, surface_instance) {
                (Proposition::Implies(guard, body), SyntaxProposition::Implies(_, conclusion))
                    if matches!(normalize_proposition(&guard), NormalizedProposition::True) =>
                {
                    (*body, *conclusion)
                }
                pair => pair,
            };
            // In a theorem, substitution is the complete interpretation.
            // In an execution state, a concrete index can select a different
            // version point from the quantified read. Check that concrete
            // statement as written, just as the emitted `have` will be.
            let driver = proof.driver();
            let opened = match proof.context.as_ref() {
                ProofContext::Pure(_) => driver.open_have_kernel(instance, surface_instance),
                _ => driver.open_have(surface_instance),
            };
            let Some(scope) = attempt::candidate_outcome(opened)? else {
                return Ok(None);
            };
            let Some(scope) = (scope).driver().try_solve_closure()? else {
                return Ok(None);
            };
            let Some(joined) = attempt::candidate_outcome(scope.join())? else {
                return Ok(None);
            };
            proof = joined;
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::Enumerate))
    }

    /// Closes from the just-introduced antecedent and one exact indexed
    /// opposite. The antecedent fixes the kernel pair; Surface lookup visits
    /// only forms recorded for those two facts, never the ambient set.
    pub(in crate::surface::proof) fn try_introduced_antecedent_contradiction(
        search_input: &Proof<'a>,
        antecedent: &CitedPremise,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_introduced_antecedent_contradiction");
        let opposite = match &antecedent.kernel {
            Proposition::ConditionIs(condition, value) => {
                Proposition::condition_is(condition.clone(), !value)
            }
            Proposition::Not(body) => body.as_ref().clone(),
            proposition => Proposition::Not(Box::new(proposition.clone())),
        };
        // The facts may hold the opposite in another of its spellings,
        // `x > 100` for `x <= 100` false.
        let Some(opposite) = std::iter::once(opposite.clone())
            .chain(crate::kernel::proof::fact_reasoning::condition_polarity_forms(&opposite))
            .find(|form| search_input.facts().contains(form))
        else {
            return Ok(None);
        };
        if let Some(closed) =
            attempt::candidate_outcome(Self::close_refuted_fact(search_input, &antecedent))?
        {
            return Ok(Some(closed));
        }
        let surfaces = match search_input.context.as_ref() {
            ProofContext::Pure(context) => context
                .theorem_context
                .surface_requirements
                .surfaces(&opposite)
                .cloned()
                .collect::<Vec<_>>(),
            ProofContext::FixedState(context) => context
                .surface_propositions
                .surfaces(&opposite)
                .cloned()
                .collect::<Vec<_>>(),
            ProofContext::Execution(_) => search_input
                .outcome_fixed_state_view()
                .into_iter()
                .flat_map(|view| view.surface_propositions.surfaces(&opposite))
                .cloned()
                .collect::<Vec<_>>(),
        };
        for surface in surfaces {
            if let Some(closed) = attempt::candidate_outcome(Self::close_refuted_fact(
                search_input,
                &CitedPremise {
                    kernel: opposite.clone(),
                    spelling: surface,
                },
            ))? {
                return Ok(Some(closed));
            }
        }
        Ok(None)
    }

    /// Retains the kernel decision and every exact checkable surface form
    /// among its context premises. A typed evidence translator selects and
    /// requires its own exact premises from this subset; unrelated transitive
    /// search context need not be Surface-synthesizable. This is a read-only smart
    /// query: only the later `apply_step` calls may advance the proof.
    pub(in crate::surface::proof) fn selected_solve_derivation(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
    ) -> Option<(
        Proposition,
        PropositionDerivation,
        Vec<(Proposition, SyntaxProposition)>,
    )> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("selected_solve_derivation");
        crate::surface::proof::ProofSearch::selected_solve_derivation_with_surfaces(
            search_input,
            exclude_exact_goal,
            &[],
        )
    }

    pub(in crate::surface::proof) fn selected_solve_derivation_with_surfaces(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
        introduced_facts: &[CitedPremise],
    ) -> Option<(
        Proposition,
        PropositionDerivation,
        Vec<(Proposition, SyntaxProposition)>,
    )> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("selected_solve_derivation_with_surfaces");
        let (goal, derivation) =
            crate::surface::proof::ProofSearch::selected_solve_derivation_plan(
                search_input,
                exclude_exact_goal,
            )?;
        let premise_pairs = crate::surface::proof::ProofSearch::resolve_solve_premises(
            search_input,
            &derivation.context_premises(),
            introduced_facts,
        )?;
        Some((goal, derivation, premise_pairs))
    }

    /// The derivation solve selected for the focused goal, before any of its
    /// premises is spelled.
    pub(in crate::surface::proof) fn selected_solve_derivation_plan(
        search_input: &Proof<'a>,
        exclude_exact_goal: bool,
    ) -> Option<(Proposition, PropositionDerivation)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("selected_solve_derivation_plan");
        // An execution goal is either a focused outcome or a frontier one.
        if matches!(search_input.context.as_ref(), ProofContext::Execution(_))
            && search_input.focused_outcome_data().is_none()
        {
            search_input.execution()?;
        }
        let goal = search_input.goal()?.clone();
        let derivation = if exclude_exact_goal {
            crate::kernel::search::ProofSearch::derive_solve_proposition_without_exact_goal(
                search_input.facts().assumptions(),
                &goal,
            )
        } else {
            match plan_solve_certificate(&goal, search_input.facts().assumptions()) {
                Some(SolveEvidence::Derivation(derivation)) => Some(derivation),
                _ => crate::kernel::search::ProofSearch::derive_atomic_proposition(
                    search_input.facts().assumptions(),
                    &goal,
                ),
            }
        };
        let Some(derivation) = derivation else {
            if matches!(goal, Proposition::MemoryLoadable { .. }) {
                attempt::record_search_note(
                    "solve view derivation selection",
                    "no retained-premise derivation was produced for the requested view",
                );
            }
            return None;
        };
        Some((goal, derivation))
    }

    /// Spells each of `premises` in this context's recorded source forms,
    /// leaving out one that has none.
    pub(in crate::surface::proof) fn resolve_solve_premises(
        search_input: &Proof<'a>,
        premises: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Option<Vec<(Proposition, SyntaxProposition)>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("resolve_solve_premises");
        // Broad atomic derivations may retain a whole connected fact
        // component even when no checkable source spelling exists. Do not
        // render an unbounded component speculatively. The recorded-path
        // candidate is tried first, and explicit `using` lists have their
        // own presentation/checking path.
        if premises.len() > MAX_SOLVE_SOURCE_PREMISES {
            if matches!(
                search_input.goal(),
                Some(Proposition::MemoryLoadable { .. })
            ) {
                attempt::record_search_note(
                    "solve view premise raising",
                    format!(
                        "budget exhausted: the selected view derivation contains {} premises; source spelling permits at most {MAX_SOLVE_SOURCE_PREMISES}",
                        premises.len()
                    ),
                );
            }
            return None;
        }
        crate::instrumentation::measure_operation(
            "surface",
            "solve closure",
            "solve closure: premise raising",
            || {
                crate::surface::proof::ProofSearch::resolve_solve_premises_unmeasured(
                    search_input,
                    premises,
                    introduced_facts,
                )
            },
        )
    }

    pub(in crate::surface::proof) fn resolve_solve_premises_unmeasured(
        search_input: &Proof<'a>,
        premises: &[Proposition],
        introduced_facts: &[CitedPremise],
    ) -> Option<Vec<(Proposition, SyntaxProposition)>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("resolve_solve_premises_unmeasured");
        // A judgment at a function outcome or mid-execution reads that point's
        // recorded lowerings; the raiser names each premise from them.
        let surface_facts = search_input.context_surface_propositions()?;
        let resolve_premise = |premise: &Proposition| {
            if crate::instrumentation::deadline_exceeded() {
                return None;
            }
            if let Some(surface) = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                surface_facts,
                premise,
            ) {
                return Some((premise.clone(), surface));
            }
            if let Some(surface) = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                search_input.local_surface_facts(),
                premise,
            ) {
                return Some((premise.clone(), surface));
            }
            if crate::instrumentation::deadline_exceeded() {
                return None;
            }
            if let Some(fact) = introduced_facts.iter().find(|fact| {
                fact.kernel == *premise || condition_polarity_equivalent(&fact.kernel, premise)
            }) {
                return Some((premise.clone(), fact.spelling.clone()));
            }
            condition_polarity_forms(premise)
                .into_iter()
                .find_map(|form| {
                    let surface = crate::surface::proof::ProofSearch::available_surface_fact(
                        search_input,
                        surface_facts,
                        &form,
                    );
                    surface.map(|surface| (form, surface))
                })
                .or_else(|| {
                    // A conjunct of one source fact's lowering — a contract
                    // clause beside its well-formedness conditions, a
                    // comparison beside the range facts its conversion
                    // adds — is spelled by that whole source fact. The
                    // containing kernel is spelled and re-lowered exactly as
                    // any premise is; citing it supplies this conjunct.
                    surface_facts
                        .kernels_containing_conjunct(premise)
                        .chain(
                            search_input
                                .local_surface_facts()
                                .kernels_containing_conjunct(premise),
                        )
                        .find_map(|whole| {
                            if crate::instrumentation::deadline_exceeded() {
                                return None;
                            }
                            crate::surface::proof::ProofSearch::available_surface_fact(
                                search_input,
                                surface_facts,
                                whole,
                            )
                            .or_else(|| {
                                crate::surface::proof::ProofSearch::available_surface_fact(
                                    search_input,
                                    search_input.local_surface_facts(),
                                    whole,
                                )
                            })
                            .map(|surface| (premise.clone(), surface))
                        })
                })
        };
        let premise_pairs = premises
            .iter()
            .filter_map(resolve_premise)
            .collect::<Vec<_>>();
        // Name what has no spelling: a derivation found but not written
        // back is refused for that reason, not for the memory history a
        // supplemental explanation may show. Kernel authority is checked
        // context, never a citable premise, so it owes no spelling.
        let spelled = premise_pairs
            .iter()
            .map(|(premise, _)| premise)
            .collect::<BTreeSet<_>>();
        let unspelled = premises
            .iter()
            .filter(|premise| !premise.is_kernel_authority() && !spelled.contains(premise))
            .collect::<Vec<_>>();
        if !crate::instrumentation::deadline_exceeded() && !unspelled.is_empty() {
            let strategy = if matches!(
                search_input.goal(),
                Some(Proposition::MemoryLoadable { .. })
            ) {
                "solve view premise raising"
            } else {
                "solve premise raising"
            };
            attempt::record_search_premise_note(
                strategy,
                format!(
                    "{} of {} selected derivation premises have checked source spellings; {} were omitted: ",
                    premise_pairs.len(),
                    premise_pairs.len() + unspelled.len(),
                    unspelled.len(),
                ),
                &unspelled,
            );
        }
        (!crate::instrumentation::deadline_exceeded()).then_some(premise_pairs)
    }

    /// Available source facts that keep `pivot + 1` from wrapping: a strict
    /// upper bound on `pivot`, or a nonstrict one by a constant below the
    /// `int32` maximum. Read from `pivot`'s indexed order bounds, at most
    /// [`MAX_INCREMENT_HEADROOM_PREMISES`] of them.
    pub(in crate::surface::proof) fn increment_headroom_premises(
        search_input: &Proof<'a>,
        pivot: MachineOperandView<'_>,
        surface_facts: &SurfacePropositionMap,
    ) -> Vec<CitedPremise> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("increment_headroom_premises");
        let mut premises = Vec::new();
        for (endpoint, other, strict, forward) in search_input
            .facts()
            .assumptions()
            .signed_order_bound_views(pivot)
        {
            if premises.len() == MAX_INCREMENT_HEADROOM_PREMISES {
                break;
            }
            // Only `pivot < other` or `pivot <= other` bounds `pivot` above.
            if !forward {
                continue;
            }
            if !strict
                && !matches!(other.written_literal_bits(), Some((crate::kernel::MachineIntegerType::Int32 | crate::kernel::MachineIntegerType::UInt32, constant)) if (constant_u32(constant) as i32) < i32::MAX)
            {
                continue;
            }
            let fact = Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int32,
                    if strict {
                        CompareRelation::LessThan
                    } else {
                        CompareRelation::LessEqual
                    },
                    [endpoint, other],
                ),
                true,
            );
            if !search_input.facts().contains(&fact) {
                continue;
            }
            if let Some(surface) = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                surface_facts,
                &fact,
            ) {
                premises.push(CitedPremise {
                    kernel: fact,
                    spelling: surface,
                });
            }
        }
        premises
    }

    pub(in crate::surface::proof) fn available_surface_fact(
        search_input: &Proof<'a>,
        surface_facts: &SurfacePropositionMap,
        kernel: &Proposition,
    ) -> Option<SyntaxProposition> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("available_surface_fact");
        // The structural raiser already knows this frame's result pointer.
        // A fact that mentions it has a single, state-aware rendering.
        Self::raise_fact(search_input, surface_facts, kernel)
    }

    pub(in crate::surface::proof) fn proposed_surface_goal(
        search_input: &Proof<'a>,
        surface_facts: &SurfacePropositionMap,
        kernel: &Proposition,
    ) -> Option<SyntaxProposition> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("proposed_surface_goal");
        Self::raise_fact(search_input, surface_facts, kernel)
    }

    /// A fact's Surface spelling, raised recursively by the canonical raiser:
    /// every name comes from a value the proof's states or binders name,
    /// never from a candidate form checked by lowering it again.
    fn raise_fact(
        search_input: &Proof<'a>,
        surface_facts: &SurfacePropositionMap,
        kernel: &Proposition,
    ) -> Option<SyntaxProposition> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("raise_fact");
        if crate::instrumentation::deadline_exceeded() {
            return None;
        }
        let _qualified_sources =
            super::surface_synthesis::QualifiedSynthesisScope::enter(surface_facts);
        search_input.structural_proposition_candidate(kernel)
    }

    /// A cheap indexed rewrite can close a goal without exploring its
    /// connected component. Every longer chain uses the shared search,
    /// also when this entry point is reached after a split or an unfold.
    #[cfg(test)]
    pub(in crate::surface::proof) fn try_goal_equality_rewrite_closure(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_goal_equality_rewrite_closure");
        crate::surface::proof::ProofSearch::try_goal_equality_rewrite_closure_excluding(
            search_input,
            false,
            true,
        )
        .ok()
        .flatten()
    }

    #[cfg(test)]
    pub(in crate::surface::proof) fn try_goal_equality_rewrite_closure_excluding(
        search_input: &Proof<'a>,
        exclude_goal_fact: bool,
        allow_function_unfold: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_goal_equality_rewrite_closure_excluding");
        match crate::surface::proof::ProofSearch::try_indexed_direct_equality_rewrite(
            search_input,
            exclude_goal_fact,
        ) {
            std::ops::ControlFlow::Break(closed) => Ok(closed),
            std::ops::ControlFlow::Continue(()) => {
                let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ConnectedFacts) else {
                    return Ok(None);
                };
                crate::surface::proof::ProofSearch::try_connected_equality_chain_closure(
                    search_input,
                    RewriteClosers::GoalLocal {
                        allow_function_unfold,
                    },
                )
            }
        }
    }

    /// The chain half of [`Self::try_goal_equality_rewrite_closure_excluding`]:
    /// the search over rewrites by the equalities connected to the goal.
    pub(in crate::surface::proof) fn try_connected_goal_equality_chain_closure(
        search_input: &Proof<'a>,
        allow_function_unfold: bool,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_connected_goal_equality_chain_closure");
        let Some(_scope) = SolveFallbackScope::enter(SolveFallback::ConnectedFacts) else {
            return Ok(None);
        };
        crate::surface::proof::ProofSearch::try_connected_equality_chain_closure(
            search_input,
            RewriteClosers::GoalLocal {
                allow_function_unfold,
            },
        )
    }

    /// One indexed rewrite followed by direct closure of an algebraic
    /// comparison, without general solve or connected-premise discovery.
    pub(in crate::surface::proof) fn try_direct_model_equality_rewrite_closure(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_model_equality_rewrite_closure");
        let goal = match search_input.goal()? {
            Proposition::Not(body) => body.as_ref(),
            goal => goal,
        };
        if !matches!(
            goal,
            Proposition::Equal(Term::Algebraic(_), Term::Algebraic(_))
        ) {
            return None;
        }
        crate::surface::proof::ProofSearch::try_indexed_direct_equality_rewrite(search_input, false)
            .break_value()
            .flatten()
    }

    /// Spell a rewrite at the execution frontier that owns its goal. The
    /// last executed statement can name a different loop iteration state;
    /// rewriting must retain the recorded entry name of the selected fact.
    pub(in crate::surface::proof) fn available_rewrite_equality(
        search_input: &Proof<'a>,
        equality: &Proposition,
    ) -> Option<SyntaxProposition> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("available_rewrite_equality");
        crate::surface::proof::ProofSearch::available_surface_fact(
            search_input,
            search_input.context_surface_propositions()?,
            equality,
        )
        .or_else(|| {
            crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                search_input.local_surface_facts(),
                equality,
            )
        })
    }

    /// A derived call equality need not have a recorded source spelling.
    /// Use only an operand already written in this goal, and check the
    /// resulting equality in an ordinary nested proof before citing it.
    pub(in crate::surface::proof) fn try_goal_operand_constant_equality(
        search_input: &Proof<'a>,
        equality: &Proposition,
    ) -> Option<(Proof<'a>, CitedPremise)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_goal_operand_constant_equality");
        let goal_spelling = search_input.goal_spelling();
        let SyntaxProposition::Comparison {
            left: source_left,
            right: source_right,
            ..
        } = goal_spelling.as_ref()?
        else {
            return None;
        };
        let (
            MachineIntegerType::Int32,
            CompareRelation::LessThan
            | CompareRelation::LessEqual
            | CompareRelation::GreaterThan
            | CompareRelation::GreaterEqual,
            [left, right],
            true,
        ) = search_input.goal()?.machine_comparison_operands()?
        else {
            return None;
        };
        let Some((
            MachineIntegerType::Int32 | MachineIntegerType::UInt32,
            CompareRelation::Equal,
            [a, b],
            true,
        )) = equality.machine_comparison_operands()
        else {
            return None;
        };
        for (operand, source) in [(left, source_left), (right, source_right)] {
            let literal = if a.same_predicate_operand(operand) {
                b
            } else if b.same_predicate_operand(operand) {
                a
            } else {
                continue;
            };
            let Some(value) = literal.written_word32() else {
                continue;
            };
            if matches!(
                operand.written_literal_bits(),
                Some((
                    crate::kernel::MachineIntegerType::Int32
                        | crate::kernel::MachineIntegerType::UInt32,
                    _
                ))
            ) {
                continue;
            }
            let surface = SyntaxProposition::Comparison {
                left: source.clone(),
                operator: ComparisonOperator::Equal,
                right: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                    crate::kernel::int32(value),
                )),
            };
            let kernel = Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    [
                        operand,
                        MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(
                            value,
                        )),
                    ],
                ),
                true,
            );
            let scope = search_input
                .driver()
                .open_have_kernel(kernel, surface)
                .ok()?;
            let closed = (scope).driver().try_direct_logical_closure().ok()??;
            return closed.join_cited().ok();
        }
        None
    }

    /// Reuse the proposed rewrite's selected address, but read it at the
    /// original observation site. A store to the alias can give that cell a
    /// different version. The inner rewrite still checks the alias and the
    /// outer rewrite uses the equality returned by the checked join.
    fn try_masked_read_alias(
        proof: &Proof<'a>,
        alias: &CitedPremise,
        rewritten: &Proposition,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_masked_read_alias");
        fn masked(goal: &Proposition) -> Option<(MachineIntegerType, MachineOperandView<'_>)> {
            let (_, _, sides, _) = goal.machine_comparison_operands()?;
            sides.into_iter().find_map(|side| {
                let (format, crate::kernel::MachineBinaryOp::BitwiseAnd, operands) =
                    side.binary()?
                else {
                    return None;
                };
                operands.into_iter().find_map(|value| {
                    (value.written_read_parts().is_some()
                        || value.variable().is_some_and(|v| {
                            crate::kernel::registered_load_read_for_variable(v).is_some()
                        }))
                    .then_some((format, value))
                })
            })
        }
        let (format, original) = masked(proof.goal()?)?;
        let (after_format, replaced) = masked(rewritten)?;
        let old = crate::kernel::scalar_read_observation(original)?;
        let new = comparison_read(replaced)?;
        if format != after_format
            || old.kind != new.kind
            || old.pointer == new.address
            || LoadKind::of_type(format.program_type()) != Some(new.kind)
        {
            return None;
        }
        let site = old.origin.as_ref().unwrap_or(&old.point);
        let selected = crate::kernel::canonical_read_at(site, &new.address, new.kind);
        let replacement =
            crate::kernel::StoredMachineTerm::new(format, selected.integer_operand()?);
        let kernel = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::Equal,
                [original, replacement.operand_view()],
            ),
            true,
        );
        let spelling = proof.structural_proposition_candidate(&kernel)?;
        let mut scope = proof.driver().open_have_kernel(kernel, spelling).ok()?;
        if !scope.is_complete() {
            scope = scope.driver().apply_cited_rewrite(alias).ok()?;
        }
        if !scope.is_complete() {
            scope = scope.driver().apply_step(ProofStep::CloseByFact).ok()?;
        }
        let (proof, equality) = scope.join_cited().ok()?;
        let proof = proof.driver().apply_cited_rewrite(&equality).ok()?;
        if proof.focused_discharged() {
            Some(proof)
        } else {
            proof.driver().apply_step(ProofStep::CloseByFact).ok()
        }
    }

    /// Try one indexed equality and a direct closer. This shortcut never
    /// refines or branches into its own rewrite chain. `Break(None)` stops
    /// when an equivalent scalar goal is refuted or no source candidate can
    /// start a chain. `Continue` leaves the shared search to try.
    pub(in crate::surface::proof) fn try_indexed_direct_equality_rewrite(
        search_input: &Proof<'a>,
        exclude_goal_fact: bool,
    ) -> std::ops::ControlFlow<Option<Proof<'a>>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_indexed_direct_equality_rewrite");
        use std::ops::ControlFlow::{Break, Continue};
        if matches!(
            search_input.goal(),
            Some(Proposition::Implies(..) | Proposition::ForAll { .. })
        ) {
            return Continue(());
        }
        if crate::surface::proof::ProofSearch::scalar_offset_goal_is_refuted(search_input) {
            return Break(if exclude_goal_fact {
                None
            } else {
                crate::surface::proof::ProofSearch::try_direct_logical_closure(search_input)
                    .ok()
                    .flatten()
            });
        }
        let proof = search_input;
        let (Some(goal), Some(_)) = (proof.goal(), search_input.context_surface_propositions())
        else {
            return Continue(());
        };
        let goal = goal.clone();
        let _scope = SolveFallbackScope::enter(SolveFallback::RewrittenGoal);
        let attempted_closures = std::cell::RefCell::new(BTreeSet::new());
        // Pointer equalities between scaled offsets are candidates too:
        // `rewrite` carries one through the address of a load, so a
        // goal over `p->q->x` reaches `r->x` under `p->q == r`.
        // Once both pointers have the same base, only their offsets
        // need rewriting. Selecting on the shared base also nominates
        // every historical pointer fact about that object, even when
        // none mentions an offset operand of this comparison.
        let equality_candidates = match &goal {
            Proposition::ConditionIs(field, value)
                if let Some([left, right]) = field.operand_view().written_address_operands()
                    && left.base == right.base =>
            {
                // External arguments share a block and carry the
                // actual base as an offset prefix: `(base + i) == base`
                // needs facts about `i`, not old reads through `base`.
                let zero = crate::kernel::AddressOffset::constant(0);
                let (left, right) = match (left.offset.view(), right.offset.view()) {
                    (OffsetView::Add(base, index), _) if base == &right.offset => (index, &zero),
                    (_, OffsetView::Add(base, index)) if &left.offset == base => (&zero, index),
                    (
                        OffsetView::Add(left_base, left_index),
                        OffsetView::Add(right_base, right_index),
                    ) if left_base == right_base => (left_index, right_index),
                    _ => (&left.offset, &right.offset),
                };
                proof
                    .facts()
                    .load_equalities_mentioning(&Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::written_offset_equal(left, right),
                        *value,
                    ))
            }
            _ => proof.facts().load_equalities_mentioning(&goal),
        };
        let equalities = equality_candidates
            .into_iter()
            .chain(proof.facts().algebraic_equalities_mentioning(&goal));
        let mut has_source_candidate = false;
        for equality in equalities {
            // A reflexive equality cannot change the checked goal.
            // Avoid reconstructing source spellings for these pointer
            // metadata facts before the rewrite.
            if is_reflexive_pointer_equality(&equality) {
                continue;
            }
            // A registered read definition remains available to the
            // kernel, but cannot supply a source rewrite. Do not search
            // recorded states for a spelling of this metadata.
            if crate::kernel::is_verified_load_variable_defining_fact(&equality) {
                continue;
            }
            let equality_has_literal_endpoint = rewrite_equality_sides(&equality)
                .is_some_and(|(left, right)| is_rewrite_literal(left) || is_rewrite_literal(right))
                || matches!(equality.written_integer_comparison().as_ref(), Some((crate::kernel::IntegerComparisonOperator::Equal, [left, right], true)) if (left.as_constant().is_some()
                            || right.as_constant().is_some()));
            if exclude_goal_fact
                && (equality == goal
                    || swapped_bitvector_equality(&equality).is_some_and(|swapped| swapped == goal))
            {
                continue;
            }
            // A held equality is cited as the fact it is; a goal-operand
            // equality is proved in its own `have` and rewritten as written.
            // Check source availability before walking `goal` so unrecorded
            // store equalities are skipped in O(1) per fact.
            let (equality, surface, candidate_proof, held) =
                match crate::surface::proof::ProofSearch::available_rewrite_equality(
                    proof, &equality,
                ) {
                    Some(surface) => (equality, surface, proof.clone(), true),
                    None => {
                        match crate::surface::proof::ProofSearch::try_goal_operand_constant_equality(
                            proof, &equality,
                        ) {
                            Some((candidate, cited)) => {
                                (cited.kernel, cited.spelling, candidate, false)
                            }
                            None => continue,
                        }
                    }
                };
            let is_pointer_value = matches!(&equality, Proposition::ConditionIs(field, true)
                if field.operand_view().pointer_values().is_some());
            let reverse_kernel = reverse_kernel_equality(equality.clone());
            let proposed =
                |fact| crate::kernel::proof::equality_rewrite::equality_rewrite_result(&goal, fact);
            let forward_result = proposed(&equality);
            let reverse_result = reverse_kernel.as_ref().and_then(proposed);
            if !is_pointer_value && forward_result.is_none() && reverse_result.is_none() {
                continue;
            }
            has_source_candidate = true;
            let proof = &candidate_proof;
            // `available_surface_fact` has already resolved the spelling
            // that still lowers to this fact, anchoring a stale constructor
            // equality at function entry when the written form stopped
            // denoting it, so only the orientation is open here.
            let reverse = reverse_surface_equality(&surface)
                .zip(reverse_kernel)
                .map(|(spelling, kernel)| (spelling, kernel, false, reverse_result));
            for (oriented, oriented_kernel, forward, candidate) in
                std::iter::once((surface, equality.clone(), true, forward_result)).chain(reverse)
            {
                // Automatic refinement reduces symbolic operands to known
                // literals. Expanding a literal into an alias creates
                // irrelevant branches, especially after a folded cast or
                // unsigned-order bias. An explicit `rewrite` still permits
                // that checked direction.
                if equality_has_literal_endpoint {
                    let literal_endpoint = |kernel: &Proposition, source: bool| {
                        rewrite_equality_sides(kernel).is_some_and(|(left, right)| {
                            is_rewrite_literal(if source { left } else { right })
                        }) || matches!(kernel.written_integer_comparison().as_ref(), Some((crate::kernel::IntegerComparisonOperator::Equal, [left, right], true)) if (if source { left } else { right }).as_constant().is_some())
                    };
                    // The cited equality's own endpoint decides, not the
                    // spelling's apparent literal syntax: a spelling may
                    // name a symbolic operand.
                    let source_is_literal = literal_endpoint(&equality, forward);
                    if source_is_literal {
                        continue;
                    }
                }
                // A null-pointer source would not replay (a round-trip gap
                // on the pointer list); see `rewrite_source_is_null_pointer`.
                if crate::kernel::proof::equality_rewrite::rewrite_source_is_null_pointer(
                    &oriented_kernel,
                ) {
                    continue;
                }
                // Each candidate is one checked rewrite and a direct closer.
                // Observe the tactic's deadline and work budget between
                // candidates, including when none can close.
                if crate::instrumentation::deadline_exceeded() {
                    return Continue(());
                }
                let cited = CitedPremise {
                    kernel: oriented_kernel,
                    spelling: oriented,
                };
                if is_pointer_value
                    && let Some(result) = candidate.as_ref()
                    && let Some(closed) = Self::try_masked_read_alias(proof, &cited, result)
                {
                    return Break(Some(closed));
                }
                if held && candidate.is_none() {
                    continue;
                }
                let rewrite = proof.driver().apply_cited_rewrite(&cited);
                let Ok(rewritten) = rewrite else {
                    continue;
                };
                if rewritten.goal() == proof.goal() {
                    continue;
                }
                // Checked rewrites preserve this obligation. Once one
                // reaches a refuted scalar equality, more equivalent
                // rewrites or function expansions cannot help the search.
                if crate::surface::proof::ProofSearch::scalar_offset_goal_is_refuted(&(rewritten)) {
                    if !exclude_goal_fact
                        && let Some(closed) =
                            crate::surface::proof::ProofSearch::try_direct_logical_closure(
                                &(rewritten),
                            )
                            .ok()
                            .flatten()
                    {
                        return Break(Some(closed));
                    }
                    return Break(None);
                }
                let closure_key = rewritten
                    .goal()
                    .and_then(proposition_identity_key)
                    .map(|goal| {
                        (
                            crate::kernel::assumptions::unsalted_assumptions_memo_id(
                                rewritten.facts().assumptions(),
                            ),
                            goal,
                        )
                    });
                let fresh_closure =
                    closure_key.is_none_or(|key| attempted_closures.borrow_mut().insert(key));
                if fresh_closure
                    && let Some(closed) =
                        crate::surface::proof::ProofSearch::try_direct_logical_closure(&(rewritten))
                            .ok()
                            .flatten()
                {
                    return Break(Some(closed));
                }
            }
        }
        if has_source_candidate {
            Continue(())
        } else {
            // No indexed source equality can start a chain at this goal.
            // In particular, internal store records must not trigger a
            // connected-component walk merely because they mention it.
            Break(None)
        }
    }

    pub(in crate::surface::proof) fn try_typed_atomic_solve_from_selected_premises(
        search_input: &Proof<'a>,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_typed_atomic_solve_from_selected_premises");
        let goal = search_input.goal()?.clone();
        if premise_pairs
            .iter()
            .any(|(kernel, _)| selected_premise_contains_goal(kernel, &goal))
        {
            return search_input
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok()
                .filter(Proof::is_complete);
        }
        let restricted = premise_pairs
            .iter()
            .map(|(kernel, _)| kernel.clone())
            .collect::<Vec<_>>();
        match plan_solve_certificate(&goal, &assumptions_from_propositions(&restricted))? {
            SolveEvidence::GoalLocal => {
                crate::surface::proof::ProofSearch::try_local_checked_closure(search_input, None)
                    .ok()
                    .flatten()
                    .filter(Proof::is_complete)
            }
            SolveEvidence::Derivation(derivation) => {
                crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                    search_input,
                    &goal,
                    &derivation,
                    premise_pairs,
                )
            }
        }
    }

    /// Weakens a constant bound. A goal `value >= c` (or `value <= c`)
    /// closes from a stronger context bound `value >= C` with `C >= c`
    /// (`value <= C` with `C <= c`), the shape a loop's negated guard leaves
    /// on its counter. The proof cites only facts it establishes itself, two
    /// nested `have`s closed by the direct logical closer, so the context
    /// bound needs no Surface form; the transitivity theorem then closes
    /// the goal.
    pub(in crate::surface::proof) fn try_selected_constant_bound_weakening(
        search_input: &Proof<'a>,
        goal: &Proposition,
        derivation: &PropositionDerivation,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_constant_bound_weakening");
        let goal_spelling = search_input.goal_spelling();
        let surface_goal = goal_spelling.as_ref()?.clone();
        let (MachineIntegerType::Int32, relation, [goal_value, goal_bound], true) =
            goal.machine_comparison_operands()?
        else {
            return None;
        };
        let lower_bound = match relation {
            CompareRelation::GreaterEqual => true,
            CompareRelation::LessEqual => false,
            _ => return None,
        };
        let goal_bits = goal_bound.written_word32()?;
        let goal_constant = goal_bits as i32;
        let (surface_lower, surface_upper) = surface_nonstrict_parts(&surface_goal)?;
        let (surface_value, surface_goal_constant) = if lower_bound {
            (surface_upper, surface_lower)
        } else {
            (surface_lower, surface_upper)
        };
        let mut candidates = Vec::new();
        for premise in derivation.context_premises().iter() {
            let Some((MachineIntegerType::Int32, relation, [value, bound], polarity)) =
                premise.machine_comparison_operands()
            else {
                continue;
            };
            if !value.same_predicate_operand(goal_value)
                || !matches!(
                    (relation, polarity, lower_bound),
                    (CompareRelation::GreaterEqual, true, true)
                        | (CompareRelation::LessThan, false, true)
                        | (CompareRelation::LessEqual, true, false)
                        | (CompareRelation::GreaterThan, false, false)
                )
            {
                continue;
            }
            let Some(bits) = bound.written_word32() else {
                continue;
            };
            let constant = bits as i32;
            let stronger = if lower_bound {
                constant > goal_constant
            } else {
                constant < goal_constant
            };
            if stronger && !candidates.contains(&constant) {
                candidates.push(constant);
            }
        }
        let operator = if lower_bound {
            ComparisonOperator::GreaterEqual
        } else {
            ComparisonOperator::LessEqual
        };
        for constant in candidates {
            let surface_constant =
                SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(constant as u32)));
            let bound_surface = SyntaxProposition::Comparison {
                left: surface_value.clone(),
                operator,
                right: surface_constant.clone(),
            };
            let link_surface = SyntaxProposition::Comparison {
                left: surface_constant.clone(),
                operator,
                right: surface_goal_constant.clone(),
            };
            let literal = crate::kernel::KernelTerm::int32_literal(constant as u32);
            let literal = MachineOperandView::Shared(&literal);
            let order = |pair| {
                Proposition::condition_is(
                    StoredConditionTerm::written_machine_comparison(
                        MachineIntegerType::Int32,
                        relation,
                        pair,
                    ),
                    true,
                )
            };
            let Ok(scope) = search_input
                .driver()
                .open_have_kernel(order([goal_value, literal]), bound_surface)
            else {
                continue;
            };
            let Some(scope) = scope.driver().try_direct_logical_closure().ok().flatten() else {
                continue;
            };
            let Ok((proof, bound)) = scope.join_cited() else {
                continue;
            };
            let Ok(scope) = proof
                .driver()
                .open_have_kernel(order([literal, goal_bound]), link_surface)
            else {
                continue;
            };
            let Some(scope) = scope.driver().try_direct_logical_closure().ok().flatten() else {
                continue;
            };
            let Ok((proof, link)) = scope.join_cited() else {
                continue;
            };
            let conclusion = CitedPremise {
                kernel: goal.clone(),
                spelling: surface_goal.clone(),
            };
            let Ok((applied, _)) = proof
                .driver()
                .have_by_integer_arithmetic(conclusion, &[bound, link])
            else {
                continue;
            };
            if applied.is_complete() {
                return Some(applied);
            }
            if let Some(closed) =
                crate::surface::proof::ProofSearch::try_direct_logical_closure(&(applied))
                    .ok()
                    .flatten()
            {
                return Some(closed);
            }
        }
        None
    }

    /// Closes an unsigned order goal that is one step of uint32 arithmetic
    /// from an exact fact: a predecessor, a successor under a strict bound,
    /// or the descent of a difference, by the uint32 lemma that states that
    /// wrapping step, or one comparison read the other way round, by Integer
    /// arithmetic.
    ///
    /// The goal's shape names the step and the one premise it needs, which
    /// is looked up exactly, so the work is a fixed number of lookups
    /// whatever the context holds.
    pub(in crate::surface::proof) fn try_unsigned_order_step(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_unsigned_order_step");
        crate::surface::proof::ProofSearch::try_unsigned_order_step_from(
            search_input,
            &|kernel| search_input.unsigned_surface_fact(kernel),
            true,
        )
    }

    /// [`Self::try_unsigned_order_step`] with the premise taken from the
    /// surface premises a tactic lists, and from nowhere else: the step
    /// `arithmetic() using { ... }` promises to use exactly those.
    pub(in crate::surface::proof) fn try_unsigned_order_step_using(
        search_input: &Proof<'a>,
        surface_premises: &[crate::surface::proof::smart_closures::CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_unsigned_order_step_using");
        unsigned_order_parts(search_input.goal()?)?;
        let listed = surface_premises
            .iter()
            .filter(|premise| {
                search_input
                    .facts()
                    .listed_premise_available(&premise.kernel, &[], false)
            })
            .map(|premise| (premise.kernel.clone(), premise.spelling.clone()))
            .collect::<Vec<_>>();
        crate::surface::proof::ProofSearch::try_unsigned_order_step_from(
            search_input,
            &|kernel| {
                listed
                    .iter()
                    .find(|(listed, _)| listed == kernel)
                    .map(|(_, surface)| surface.clone())
            },
            false,
        )
    }

    pub(in crate::surface::proof) fn try_unsigned_order_step_from(
        search_input: &Proof<'a>,
        surface_fact: &dyn Fn(&Proposition) -> Option<SyntaxProposition>,
        reversals: bool,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_unsigned_order_step_from");
        let (order, [left, right]) = unsigned_order_parts(search_input.goal()?)?;
        fn word_binary(
            term: MachineOperandView<'_>,
            expected: MachineBinaryOp,
        ) -> Option<[MachineOperandView<'_>; 2]> {
            let (MachineIntegerType::Int32 | MachineIntegerType::UInt32, op, pair) =
                term.binary()?
            else {
                return None;
            };
            (op == expected).then_some(pair)
        }
        let reverse = |relation| {
            StoredConditionTerm::machine_compare(
                MachineIntegerType::UInt32,
                relation,
                [right, left],
            )
        };
        // The goal from one comparison read the other way round, by
        // Integer arithmetic: the premise's operands, compared the goal's
        // way. `arithmetic() using` reads such a premise itself.
        let reversed_fact = |condition: crate::kernel::StoredConditionTerm,
                             operator: ComparisonOperator| {
            if !reversals {
                return None;
            }
            let kernel = Proposition::condition_is(condition, true);
            let surface = surface_fact(&kernel)?;
            let (lower, upper) = match operator {
                ComparisonOperator::LessThan | ComparisonOperator::GreaterThan => {
                    surface_strict_parts(&surface)?
                }
                _ => surface_nonstrict_parts(&surface)?,
            };
            let (left, right) = match operator {
                ComparisonOperator::LessThan | ComparisonOperator::LessEqual => (lower, upper),
                _ => (upper, lower),
            };
            let conclusion = SyntaxProposition::Comparison {
                left,
                operator,
                right,
            };
            let (applied, _) = search_input
                .driver()
                .have_by_integer_arithmetic(
                    CitedPremise {
                        kernel: search_input.goal()?.clone(),
                        spelling: conclusion,
                    },
                    &[CitedPremise {
                        kernel,
                        spelling: surface,
                    }],
                )
                .ok()?;
            crate::surface::proof::ProofSearch::try_direct_logical_closure(&(applied))
                .ok()
                .flatten()
        };
        match order {
            UnsignedOrder::Less => {
                // `value - 1 <u value` from `0 <u value`.
                // A `uint32` operator is its own node, its constants
                // `uint32` ones; a word operator of the same bits reads alike.
                if let Some([decremented, amount]) = word_binary(left, MachineBinaryOp::Subtract)
                    && decremented.same_predicate_operand(right)
                    && amount.written_word32() == Some(1)
                {
                    if let Some((proof, premise, _, value)) = Self::try_unsigned_strict_fact(
                        search_input,
                        MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(0)),
                        right,
                        surface_fact,
                    ) {
                        return proof.driver().close_with_unsigned_lemma(
                            "click::integer::uint32_sub_one_lt_of_pos",
                            vec![value],
                            premise,
                        );
                    }
                    // The value is a difference `upper - lower`, nonzero
                    // because `lower <u upper`.
                    if let Some([upper, lower]) = word_binary(right, MachineBinaryOp::Subtract)
                        && let Some((proof, premise, lower, upper)) =
                            Self::try_unsigned_strict_fact(search_input, lower, upper, surface_fact)
                    {
                        // Keep this wrapping difference native when expansion
                        // reads it back in Integer specification arithmetic.
                        let difference = SyntaxTerm::CUnary {
                            operand: Box::new(SyntaxTerm::Subtract(
                                Box::new(upper.clone()),
                                Box::new(lower.clone()),
                            )),
                            op: CUnaryOp::Cast(CastShape::new(
                                ProgramType::UInt32,
                                crate::kernel::IntegerCastMode::CConversion,
                            )),
                        };
                        let positive = SyntaxProposition::Comparison {
                            left: SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                crate::kernel::uint32(0),
                            )),
                            operator: ComparisonOperator::LessThan,
                            right: difference.clone(),
                        };
                        let proof = proof
                            .driver()
                            .apply_cited_planned_theorem(
                                TheoremApplication {
                                    name: "click::integer::uint32_sub_pos_of_lt".to_string(),
                                    arguments: vec![lower, upper].into(),
                                },
                                &[premise],
                            )
                            .ok()?;
                        let positive = CitedPremise {
                            kernel: proof.checked_facts().first()?.clone(),
                            spelling: positive,
                        };
                        return proof.driver().close_with_unsigned_lemma(
                            "click::integer::uint32_sub_one_lt_of_pos",
                            vec![difference],
                            positive,
                        );
                    }
                    return None;
                }
                // `(0 - value) + (bound - 1) <u (0 - value) + bound` from
                // `value <u bound`: the affine forms a measure `bound -
                // value` over a constant evaluates to.
                if let (Some([left_base, left_offset]), Some([right_base, right_offset])) = (
                    word_binary(left, MachineBinaryOp::Add),
                    word_binary(right, MachineBinaryOp::Add),
                ) && left_base.same_predicate_operand(right_base)
                    && let Some([negated_zero, value]) =
                        word_binary(left_base, MachineBinaryOp::Subtract)
                    && negated_zero.written_word32() == Some(0)
                    && let (Some(lower), Some(bound)) = (
                        left_offset.word32_constant(),
                        right_offset.word32_constant(),
                    )
                    && bound != 0
                    && lower == bound - 1
                    && let Some((proof, premise, value, bound)) = Self::try_unsigned_strict_fact(
                        search_input,
                        value,
                        right_offset,
                        surface_fact,
                    )
                {
                    return proof.driver().close_with_unsigned_lemma(
                        "click::integer::uint32_difference_decreases_after_increment",
                        vec![value, bound],
                        premise,
                    );
                }
                reversed_fact(
                    reverse(CompareRelation::GreaterThan),
                    ComparisonOperator::LessThan,
                )
            }
            UnsignedOrder::LessEqual => {
                // `value + 1 <=u upper` from `value <u upper`.
                if let Some([value, amount]) = word_binary(left, MachineBinaryOp::Add)
                    && amount.written_word32() == Some(1)
                    && let Some((proof, premise, value, upper)) =
                        Self::try_unsigned_strict_fact(search_input, value, right, surface_fact)
                {
                    return proof.driver().close_with_unsigned_lemma(
                        "click::integer::uint32_add_one_le_of_lt",
                        vec![value, upper],
                        premise,
                    );
                }
                reversed_fact(
                    reverse(CompareRelation::GreaterEqual),
                    ComparisonOperator::LessEqual,
                )
            }
            UnsignedOrder::Greater => reversed_fact(
                reverse(CompareRelation::LessThan),
                ComparisonOperator::GreaterThan,
            ),
            UnsignedOrder::GreaterEqual => reversed_fact(
                reverse(CompareRelation::LessEqual),
                ComparisonOperator::GreaterEqual,
            ),
        }
    }

    pub(in crate::surface::proof) fn try_selected_predecessor_upper_bound(
        search_input: &Proof<'a>,
        goal: &Proposition,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_predecessor_upper_bound");
        if !matches!(search_input.context.as_ref(), ProofContext::FixedState(_)) {
            return None;
        }
        let Some((
            MachineIntegerType::Int32,
            CompareRelation::LessEqual,
            [predecessor, goal_upper],
            true,
        )) = goal.machine_comparison_operands()
        else {
            return None;
        };
        let Some((MachineIntegerType::Int32, MachineBinaryOp::Subtract, [value, amount])) =
            predecessor.binary()
        else {
            return None;
        };
        if amount.written_literal_bits() != Some((MachineIntegerType::Int32, 1)) {
            return None;
        }
        let upper_kernel = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [value, goal_upper],
            ),
            true,
        );
        let (_, upper_surface) = premise_pairs
            .iter()
            .find(|(kernel, _)| kernel == &upper_kernel)?;
        let (surface_value, _) = surface_nonstrict_parts(upper_surface)?;
        let nonnegative_kernel = Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(0)),
                    value,
                ],
            ),
            true,
        );
        let nonnegative_surface = SyntaxProposition::Comparison {
            left: SyntaxTerm::ProgramExpression(ProgramExpression::value(int32(0))),
            operator: ComparisonOperator::LessEqual,
            right: surface_value.clone(),
        };
        for (kernel, surface) in premise_pairs {
            let Some((
                MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                CompareRelation::Equal,
                [left, right],
                true,
            )) = kernel.machine_comparison_operands()
            else {
                continue;
            };
            let selected_constant = if left.same_predicate_operand(value) {
                right
            } else if right.same_predicate_operand(value) {
                left
            } else {
                continue;
            };
            let Some(bits) = selected_constant.written_word32() else {
                continue;
            };
            if (bits as i32) < 0 {
                continue;
            }
            let cited = CitedPremise {
                kernel: kernel.clone(),
                spelling: surface.clone(),
            };
            let reversed = cited.reversed_equality();
            for equality in std::iter::once(&cited).chain(reversed.as_ref()) {
                let scope = search_input
                    .driver()
                    .open_have_kernel(nonnegative_kernel.clone(), nonnegative_surface.clone())
                    .ok()?;
                let Ok(scope) = scope.driver().apply_cited_rewrite(equality) else {
                    continue;
                };
                let Some(scope) = (scope).driver().try_direct_logical_closure().ok().flatten()
                else {
                    continue;
                };
                let (joined, nonnegative) = scope.join_cited().ok()?;
                // `arithmetic() using` the two premises would need the goal's
                // source form, which a fixed-state goal may lack; the
                // certificate it expands to is planned from the premises'
                // kernel forms and spells the goal from their operands.
                let pairs = [
                    (nonnegative.kernel, nonnegative.spelling),
                    (upper_kernel.clone(), upper_surface.clone()),
                ];
                let spelled = spell_signed_goal(goal, &pairs)?;
                let scope = joined
                    .driver()
                    .open_have_kernel(goal.clone(), spelled)
                    .ok()?;
                let listed = pairs.each_ref().map(CitedPremise::from_pair);
                let Some(body) = scope.driver().try_deduce_from(&listed) else {
                    continue;
                };
                let Ok(applied) = body.join() else {
                    continue;
                };
                if applied.is_complete() {
                    return Some(applied);
                }
                if let Some(closed) =
                    crate::surface::proof::ProofSearch::try_direct_logical_closure(&(applied))
                        .ok()
                        .flatten()
                {
                    return Some(closed);
                }
            }
        }
        None
    }

    /// Disjunctive syllogism: the goal is one disjunct of an available
    /// disjunction whose every other disjunct the context refutes exactly,
    /// as `x <= MAX / rhs` is from `rhs == 0 or x <= MAX / rhs` under
    /// `rhs != 0`. The disjunction is eliminated by `cases`, the refuted arms
    /// closing by `contradiction`. Candidates are the context's disjunction
    /// facts, each refutation one exact lookup.
    pub(in crate::surface::proof) fn try_disjunctive_syllogism_closure(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_disjunctive_syllogism_closure");
        let goal = search_input.goal()?.clone();
        if !matches!(goal, Proposition::ConditionIs(_, _)) {
            return None;
        }
        let assumptions = search_input.facts().assumptions();
        let refuted = |disjunct: &Proposition| {
            let negated = match disjunct {
                Proposition::ConditionIs(condition, value) => {
                    Proposition::condition_is(condition.clone(), !value)
                }
                other => Proposition::Not(Box::new(other.clone())),
            };
            assumptions.states_required_goal(&negated)
        };
        let candidates = crate::kernel::search::disjunction_candidates(assumptions)
            .take_while(|_| !crate::instrumentation::deadline_exceeded_with_work(1))
            .filter(|disjunction| {
                if crate::kernel::search::word_order_cases_exclude(&goal, disjunction) {
                    return true;
                }
                let disjuncts = flattened_disjuncts(disjunction);
                disjuncts.iter().any(|disjunct| **disjunct == goal)
                    && disjuncts
                        .iter()
                        .filter(|disjunct| ***disjunct != goal)
                        .all(|disjunct| refuted(disjunct))
            })
            .cloned()
            .collect::<Vec<_>>();
        let surface_facts = match search_input.context.as_ref() {
            ProofContext::Pure(context) => &context.theorem_context.surface_requirements,
            ProofContext::FixedState(context) => context.surface_propositions,
            ProofContext::Execution(_) => match search_input.focused_outcome_data() {
                Some(data) => &data.surface_propositions,
                None => &search_input.execution()?.surface_propositions,
            },
        };
        candidates.into_iter().find_map(|disjunction| {
            let surface = crate::surface::proof::ProofSearch::available_surface_fact(
                search_input,
                surface_facts,
                &disjunction,
            )?;
            crate::surface::proof::ProofSearch::try_selected_disjunction_cases(
                search_input,
                &[(disjunction, surface)],
            )
        })
    }

    /// Refute equality with the excluded literal under a selected word bound.
    /// The hypothetical equality rewrites the opposite bound to a constant.
    fn try_word_order_exclusion_case(
        input: &Proof<'a>,
        assumed: &CitedPremise,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_word_order_exclusion_case");
        use crate::kernel::machine_integer::comparison::comparison_field_view;

        let goal_spelling = input.goal_spelling();
        let goal = goal_spelling
            .as_ref()
            .cloned()
            .or_else(|| input.structural_proposition_candidate(input.goal()?))?;
        let SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::NotEqual,
            right,
        } = surface_comparison_with_anchored_operands(&goal)
        else {
            return None;
        };
        let equality = CitedPremise {
            kernel: crate::surface::proof::surface_lowering::lowered_negation(
                input.goal()?.clone(),
            ),
            spelling: SyntaxProposition::Comparison {
                left,
                operator: ComparisonOperator::Equal,
                right,
            },
        };
        let Proposition::ConditionIs(condition, truth) = &equality.kernel else {
            return None;
        };
        let view = comparison_field_view(condition.producer_view(), *truth)?;
        let rewrite = match view
            .operands
            .map(|operand| operand.operand_view().direct_literal().is_some())
        {
            [false, true] => equality.clone(),
            [true, false] => equality.reversed_equality()?,
            _ => return None,
        };
        let (proof, split, ids) = input
            .split_focused_if_kernel(equality.kernel.clone())
            .ok()?;
        let marker = proof.checkpoint();
        let equal = proof.focus_branch(ids[0]).ok()?;
        let negated = equal
            .driver()
            .open_have_kernel(
                crate::surface::proof::surface_lowering::lowered_negation(assumed.kernel.clone()),
                SyntaxProposition::Not(Box::new(assumed.spelling.clone())),
            )
            .ok()?;
        let rewritten = negated.driver().apply_cited_rewrite(&rewrite).ok()?;
        let refuted = rewritten
            .driver()
            .apply_step(ProofStep::CloseByFact)
            .ok()?
            .join()
            .ok()?;
        let equal_done = Self::close_refuted_fact(&refuted, assumed).ok()?;
        let unequal_done = equal_done
            .focus_branch(ids[1])
            .ok()?
            .driver()
            .apply_step(ProofStep::CloseByFact)
            .ok()?;
        unequal_done
            .join_focused_if(&marker, split, ids, equality.spelling)
            .ok()
    }

    /// Eliminates one disjunction selected by the kernel derivation and
    /// proves both arms on their branch-local `Proof`s. The disjunction is
    /// never reopened once either disjunct is already available, which makes
    /// recursive branch search descend through distinct case assumptions.
    pub(in crate::surface::proof) fn try_selected_disjunction_cases(
        search_input: &Proof<'a>,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_disjunction_cases");
        for (kernel, surface) in premise_pairs {
            let Proposition::Or(left, right) = kernel else {
                continue;
            };
            if search_input.facts().contains(left) || search_input.facts().contains(right) {
                continue;
            }
            let (surface_left, surface_right) = match surface {
                SyntaxProposition::Or(left, right) => {
                    (left.as_ref().clone(), right.as_ref().clone())
                }
                SyntaxProposition::At {
                    selector,
                    proposition,
                } => {
                    let SyntaxProposition::Or(left, right) = proposition.as_ref() else {
                        continue;
                    };
                    (
                        SyntaxProposition::At {
                            selector: selector.clone(),
                            proposition: Box::new(left.as_ref().clone()),
                        },
                        SyntaxProposition::At {
                            selector: selector.clone(),
                            proposition: Box::new(right.as_ref().clone()),
                        },
                    )
                }
                _ => continue,
            };
            // The in-`Proof` split: both case goals coexist in one state,
            // each arm is proven by focusing its recorded id on this one
            // lineage, and the join partitions the retained steps by the
            // per-step goal attribution recorded when they were applied.
            let Ok((split_proof, split, ids)) =
                search_input.split_focused_cases(surface, kernel.clone())
            else {
                continue;
            };
            let marker = split_proof.checkpoint();
            let branch_surfaces = [&surface_left, &surface_right];
            let mut proof = split_proof;
            let mut complete = true;
            for (index, (id, assumed_surface)) in ids.into_iter().zip(branch_surfaces).enumerate() {
                let Ok(focused_branch) = proof.focus_branch(id) else {
                    complete = false;
                    break;
                };
                let assumed = if index == 0 { left } else { right };
                let case = CitedPremise {
                    kernel: assumed.as_ref().clone(),
                    spelling: assumed_surface.clone(),
                };
                let branch = if focused_branch.goal().is_some_and(|goal| {
                    crate::kernel::proof::arithmetic_special::word_order_excludes_literal(
                        goal, assumed,
                    )
                }) {
                    Self::try_word_order_exclusion_case(&focused_branch, &case)
                } else {
                    Self::close_refuted_fact(&focused_branch, &case).ok()
                };
                let selected = branch
                    .or_else(|| {
                        // A case equality can reduce the goal to a constant.
                        // Retain that single rewrite before invoking arithmetic.
                        if !matches!(
                            assumed_surface,
                            SyntaxProposition::Comparison {
                                operator: ComparisonOperator::Equal,
                                ..
                            }
                        ) {
                            return None;
                        }
                        let rewritten = focused_branch.driver().apply_cited_rewrite(&case).ok()?;
                        rewritten.driver().apply_step(ProofStep::CloseByFact).ok()
                    })
                    .or_else(|| {
                        crate::surface::proof::ProofSearch::try_solve_closure(&(focused_branch))
                            .ok()
                            .flatten()
                    })
                    .or_else(|| {
                        let goal_spelling = focused_branch.goal_spelling();
                        let (goal_left, goal_right) =
                            surface_logical_children(goal_spelling.as_ref()?, false)?;
                        let Proposition::Or(left, right) = focused_branch.goal()? else {
                            return None;
                        };
                        let (kernel, surface) = if index == 0 {
                            (left, goal_left)
                        } else {
                            (right, goal_right)
                        };
                        let scope = focused_branch
                            .driver()
                            .open_have_kernel(kernel.as_ref().clone(), surface)
                            .ok()?;
                        let rewritten = scope.driver().apply_cited_rewrite(&case).ok()?;
                        let closed = (rewritten)
                            .driver()
                            .try_direct_logical_closure()
                            .ok()
                            .flatten()?;
                        let joined = closed.join().ok()?;
                        joined.driver().apply_step(ProofStep::CloseByFact).ok()
                    });
                let Some(selected) = selected else {
                    complete = false;
                    break;
                };
                proof = selected;
            }
            if complete
                && let Ok(joined) = proof.join_focused_cases(&marker, split, ids, surface.clone())
            {
                return Some(joined);
            }
        }
        None
    }

    /// Specializes one checkable universal premise selected by the atomic
    /// decision at the current goal. Planning only chooses the explicit
    /// quantified fact, argument, and guards; each selected operation advances
    /// this `Proof` directly.
    pub(in crate::surface::proof) fn try_selected_forall_instantiation(
        search_input: &Proof<'a>,
        goal: &Proposition,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_forall_instantiation");
        let plan = plan_explicit_forall_instantiation(goal, premise_pairs, &[], &|_| false)
            .or_else(|| {
                let extra_arguments = search_input
                    .proposition_obligation()
                    .into_iter()
                    .flat_map(|goal| goal.surface_bindings.iter())
                    .filter_map(|(name, binding)| match binding {
                        SyntaxTerm::ProgramExpression(ProgramExpression::Value(value))
                            if value.int32_word().is_some() =>
                        {
                            Some((
                                crate::kernel::StoredMachineTerm::from_value(
                                    value.value().clone(),
                                )?,
                                SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                    (name.clone()).into(),
                                )),
                            ))
                        }
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                plan_explicit_forall_instantiation(
                    goal,
                    premise_pairs,
                    &extra_arguments,
                    &|conclusion| {
                        crate::kernel::search::ProofSearch::derive_solve_atomic_proposition(
                            &(search_input
                                .facts()
                                .assumptions()
                                .clone()
                                .assume_proposition(conclusion.clone())),
                            goal,
                        )
                        .is_some()
                    },
                )
            })?;
        Self::try_universal_steps_with_arithmetic(search_input, plan)
    }

    /// Prove missing guards inside their own scopes, citing just the
    /// selected facts. The kernel checks the universal and its argument.
    fn try_selected_instance(
        search_input: &Proof<'a>,
        plan: &UniversalInstance,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_instance");
        let mut proof = search_input.clone();
        for guard in &plan.guards {
            let scope = proof
                .driver()
                .open_have_kernel(guard.kernel.clone(), guard.spelling.clone())
                .ok()?;
            proof = scope
                .driver()
                .try_deduce_from(&plan.premises)?
                .join()
                .ok()?;
        }
        proof
            .driver()
            .apply_cited_instance(&plan.quantified, &plan.argument)
            .ok()
    }

    fn try_universal_steps_with_arithmetic(
        search_input: &Proof<'a>,
        plan: UniversalInstance,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_universal_steps_with_arithmetic");
        let proof = Self::try_selected_instance(search_input, &plan)?;
        if proof.focused_discharged() {
            return Some(proof);
        }
        let Some(source) = &plan.transport else {
            return proof.driver().apply_step(ProofStep::CloseByFact).ok();
        };
        Self::try_ordinary_fact_transport(&proof, source, &plan.premises)
            .ok()?
            .filter(Proof::focused_discharged)
    }

    /// Close a selected historical conclusion with checked local proof steps.
    fn try_ordinary_fact_transport(
        search_input: &Proof<'a>,
        selected: &CitedPremise,
        evidence: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_ordinary_fact_transport");
        // This plan is constructed for the focused conclusion, including
        // the actual bindings of any introductions that preceded it.
        let Some(ref target) = search_input.goal_spelling() else {
            return Ok(None);
        };
        let source = &selected.spelling;
        let source_fact = &selected.kernel;
        let source_known = search_input.facts().pure_known_available(source_fact);
        if source_known
            && let Some(proof) = attempt::candidate_outcome(
                search_input.driver().apply_step(ProofStep::CloseByFact),
            )?
        {
            return Ok(Some(proof));
        }
        if let Some(proof) = Self::try_direct_selected_fact_transport(
            search_input,
            source,
            target,
            evidence,
            Some(source_fact),
        )? {
            return Ok(Some(proof));
        }
        if (source_known || old_reflexive_transport_source(target).as_ref() == Some(source))
            && let Some(proof) = Self::try_indexed_read_preservation(
                search_input,
                target,
                MAX_TRANSPORT_SOURCE_POINTS,
                true,
            )?
        {
            return Ok(Some(proof));
        }
        if !source_known {
            return Ok(None);
        }
        let current_source = match source {
            SyntaxProposition::At { proposition, .. } => proposition.as_ref(),
            other => other,
        };
        if let Ok(scope) = search_input.driver().open_have(current_source.clone())
            && let Ok(scope) = scope.driver().apply_step(ProofStep::CloseByFact)
            && let Ok(current) = scope.join()
            && let Some(closed) = Self::try_arithmetic_with_selected_premises(&current)?
        {
            return Ok(Some(closed));
        }
        let Some(pairs) = comparison_preservation_reads(source, target) else {
            return Ok(None);
        };
        let mut proof = search_input.clone();
        let mut equalities = Vec::new();
        for (historical, current) in pairs {
            let equality = SyntaxProposition::Comparison {
                left: current,
                operator: ComparisonOperator::Equal,
                right: historical,
            };
            let scope =
                match attempt::candidate_outcome(proof.driver().open_have(equality.clone()))? {
                    Some(scope) => scope,
                    None => return Ok(None),
                };
            let checked = if let Some(closed) =
                attempt::candidate_outcome(scope.driver().apply_step(ProofStep::CloseByFact))?
            {
                closed
            } else if let Some(closed) =
                scope.driver().try_preserve_selected_fact(&equality, &[])?
            {
                closed
            } else {
                return Ok(None);
            };
            let (next, fact) = checked.join_cited()?;
            proof = next;
            equalities.push(fact);
        }
        for equality in equalities {
            if proof.focused_discharged() {
                return Ok(Some(proof));
            }
            let Some(rewritten) =
                attempt::candidate_outcome(proof.driver().apply_cited_rewrite(&equality))?
            else {
                return Ok(None);
            };
            proof = rewritten;
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Apply the local checked rules for the candidate's named evidence.
    pub(in crate::surface::proof) fn try_direct_selected_fact_transport(
        search_input: &Proof<'a>,
        source: &SyntaxProposition,
        target: &SyntaxProposition,
        cited: &[CitedPremise],
        source_fact: Option<&Proposition>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_direct_selected_fact_transport");
        // A single named footprint whose exit is current can state the
        // equality directly. Older footprints use the ordinary chain below.
        if let Some(Proposition::ResourceSeparate { left, .. }) =
            single_statement_preservation_premise(source, target, cited)
            && let Some(execution) = search_input.execution()
            && let crate::kernel::Resource::Footprint(footprint) = left.as_ref()
            && crate::kernel::MemoryStateIdentity::of(&footprint.after)
                == crate::kernel::MemoryStateIdentity::of(execution.core.state.memory())
            && footprint
                .after_resources
                .shares_storage_with(execution.core.state.resources())
            && let Some(proof) = attempt::candidate_outcome(
                search_input.driver().apply_step(ProofStep::CloseByFact),
            )?
        {
            return Ok(Some(proof));
        }
        // Both transport entry points already focus the requested target.
        // A matching containment citation discharges the restriction directly;
        // the range case uses the same endpoint planner as selected deduction.
        if source != target
            && let (Some(fact), Some(goal)) = (source_fact, search_input.goal())
            && let Some(parent) = viewability_resource(source)
            && let Some(child) = viewability_resource(target)
            && let Some(view) = cited
                .iter()
                .find(|p| p.kernel == *fact && p.spelling == *source)
            && let (
                Proposition::ResourceViewable { memory: left, .. }
                | Proposition::MemoryLoadable { memory: left, .. },
                Proposition::ResourceViewable { memory: right, .. }
                | Proposition::MemoryLoadable { memory: right, .. },
            ) = (fact, goal)
            && left == right
        {
            if let Some(containment) = cited.iter().find(|p| {
                matches!(&p.spelling, SyntaxProposition::Contains { parent: a, child: b }
                    if a == &parent && b == &child)
            }) && let Some(closed) = Self::apply_discovered_theorem(
                search_input,
                restrict_view(parent, child),
                None,
                &[view.clone(), containment.clone()],
            )? {
                return Ok(Some(closed));
            }
            if matches!(fact, Proposition::MemoryLoadable { wide: false, .. })
                && matches!(goal, Proposition::MemoryLoadable { wide: false, .. })
                && let Some(proof) = Self::try_selected_viewability_containment(
                    search_input,
                    std::slice::from_ref(view),
                    ViewPremises::Selected(cited),
                )
            {
                return Ok(Some(proof));
            }
        }
        if let Some(proof) = Self::try_preservation_chain(search_input, source, target, cited)? {
            return Ok(Some(proof));
        }
        let Some(plan) =
            source_fact.and_then(|kernel| preservation_plan(kernel, source, target, cited))
        else {
            return Ok(None);
        };
        attempt::candidate_outcome(Self::try_preservation_plan(search_input, plan))
            .map(Option::flatten)
    }

    /// Follow the selected conjunction in proof order. Every comparison
    /// uses the fact selected at the historical point, and every rewrite
    /// consumes the exact equality the preceding scope just established.
    fn try_preservation_plan(
        input: &Proof<'a>,
        plan: Vec<PreservationPart<'_>>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_preservation_plan");
        let mut proof = input.clone();
        let mut branches = Vec::new();
        for part in plan {
            check_verification_deadline()?;
            crate::instrumentation::record_deterministic_work(1);
            match part {
                PreservationPart::Split => {
                    let (both, split, ids) = proof.split_focused_both()?;
                    branches.push((both.conjunction_checkpoint(ids)?, split, ids));
                    proof = both.focus_branch(ids[0])?;
                }
                PreservationPart::Right => {
                    let Some((_, _, ids)) = branches.last() else {
                        return Ok(None);
                    };
                    proof = proof.focus_branch(ids[1])?;
                }
                PreservationPart::Join => {
                    let Some((marker, split, ids)) = branches.pop() else {
                        return Ok(None);
                    };
                    proof = proof.join_focused_both(&marker, split, ids)?;
                }
                PreservationPart::Leaf(leaf) => {
                    let PreservationLeaf {
                        source,
                        reads,
                        rewrite,
                    } = *leaf;
                    let Some(goal) = proof.goal() else {
                        return Ok(None);
                    };
                    let cells = crate::kernel::resource_tracker::scalar_cells_read_by(goal)
                        .into_iter()
                        .collect::<std::collections::HashMap<_, _>>();
                    (proof, _) = proof.driver().have_by_fact(source)?;
                    let mut equalities = Vec::new();
                    for read in reads {
                        let Some(bridge) = preservation_bridge(&proof, &read, &cells) else {
                            return Ok(None);
                        };
                        let reflexive = SyntaxProposition::Comparison {
                            left: read.historical.clone(),
                            operator: ComparisonOperator::Equal,
                            right: read.historical,
                        };
                        let scope = proof
                            .driver()
                            .open_have_kernel(bridge.kernel, bridge.spelling.clone())?;
                        let Some(done) = Self::try_preservation_chain(
                            scope.body(),
                            &reflexive,
                            &bridge.spelling,
                            read.separations,
                        )?
                        else {
                            return Ok(None);
                        };
                        let (next, fact) = scope.driver().with_checked_body(done).join_cited()?;
                        proof = next;
                        if rewrite {
                            equalities.push(fact);
                        }
                    }
                    for fact in equalities {
                        if proof.focused_discharged() {
                            break;
                        }
                        proof = proof.driver().apply_cited_rewrite(&fact)?;
                    }
                    if !proof.focused_discharged() {
                        proof = proof.driver().apply_step(ProofStep::CloseByFact)?;
                    }
                }
            }
        }
        Ok(branches.is_empty().then_some(proof))
    }

    pub(in crate::surface::proof) fn try_preservation_chain<'p>(
        input: &Proof<'a>,
        source: &SyntaxProposition,
        target: &SyntaxProposition,
        selected: impl IntoIterator<Item = &'p CitedPremise>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_preservation_chain");
        use crate::kernel::proof::preservation::{CellObservation, field_equality};
        let Some((start, read)) = preservation_read(source, target) else {
            return Ok(None);
        };
        let Some(goal) = input.goal() else {
            return Ok(None);
        };
        let field = observation_field(target);
        let mut observation = None;
        let mut includes_start = false;
        let mut proof = input.clone();
        for premise in selected {
            let SyntaxProposition::Separate {
                left: ResourceSubject::Footprint(region),
                ..
            } = &premise.spelling
            else {
                continue;
            };
            if !matches!(region, CodeRegionRef::Region(_) | CodeRegionRef::Path(_)) {
                continue;
            }
            check_verification_deadline()?;
            let Proposition::ResourceSeparate { left, right } = &premise.kernel else {
                return Ok(None);
            };
            let Resource::Footprint(fp) = left.as_ref() else {
                return Ok(None);
            };
            includes_start |= region == &start;
            let link = if let Some(field) = field {
                let Some(kernel) = field_equality(&premise.kernel, field) else {
                    return Ok(None);
                };
                let at = |kind| SyntaxTerm::At {
                    selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                        region: region.clone(),
                        kind,
                    }),
                    expression: Box::new(read.clone()),
                };
                CitedPremise {
                    kernel,
                    spelling: SyntaxProposition::Comparison {
                        left: at(ProgramPointKind::Exit),
                        operator: ComparisonOperator::Equal,
                        right: at(ProgramPointKind::Entry),
                    },
                }
            } else {
                if observation.is_none() {
                    observation = CellObservation::from_equality(goal, Some(right.as_ref()));
                }
                let Some(kernel) = observation
                    .as_ref()
                    .and_then(|cell| cell.equality_at(&fp.after_point, &fp.before_point))
                else {
                    return Ok(None);
                };
                let Some(spelling) = proof.structural_proposition_candidate(&kernel) else {
                    return Ok(None);
                };
                CitedPremise { kernel, spelling }
            };
            let Some((next, _)) = attempt::candidate_outcome(proof.driver().have_by_fact(link))?
            else {
                return Ok(None);
            };
            proof = next;
        }
        if !includes_start {
            return Ok(None);
        }
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Tries available universal facts when the atomic decision cannot name
    /// an instantiated premise. Candidate
    /// discovery is read-only; retain a specialization when the checked
    /// instantiation and subsequent closer prove the goal.
    pub(in crate::surface::proof) fn try_indexed_forall_instantiation(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_indexed_forall_instantiation");
        let goal = search_input.goal()?;
        let read_defined_goal = matches!(goal, Proposition::MemoryReadDefined { .. });
        let execution_view = matches!(search_input.context.as_ref(), ProofContext::Execution(_))
            .then(|| search_input.premise_fixed_state_view())
            .flatten();
        let bound_variable_names = match search_input.proposition_obligation() {
            Some(goal) => goal
                .surface_bindings
                .iter()
                .filter_map(|(name, binding)| match binding {
                    value
                        if let Some(variable) = value
                            .machine_word(MachineIntegerType::Int32)
                            .and_then(|word| word.variable()) =>
                    {
                        Some((*variable, name.clone()))
                    }
                    _ => None,
                })
                .collect::<BTreeMap<_, _>>(),
            _ => BTreeMap::new(),
        };
        let surface_form = |fact: &Proposition| {
            let recorded = match search_input.context.as_ref() {
                ProofContext::Pure(context) => context
                    .theorem_context
                    .surface_requirements
                    .surfaces(fact)
                    .next()
                    .cloned(),
                ProofContext::FixedState(context) => {
                    context.surface_propositions.surfaces(fact).next().cloned()
                }
                ProofContext::Execution(_) => execution_view
                    .as_ref()?
                    .surface_propositions
                    .surfaces(fact)
                    .next()
                    .cloned(),
            };
            let synthesized = match search_input.context.as_ref() {
                ProofContext::Pure(_) => None,
                ProofContext::FixedState(context) => {
                    synthesize_surface_proposition_with_bound_variable_names(
                        fact,
                        context.parameter_binding,
                        context.fixed_state.state,
                        &bound_variable_names,
                    )
                }
                ProofContext::Execution(_) => {
                    let view = execution_view.as_ref()?;
                    synthesize_surface_proposition_with_bound_variable_names(
                        fact,
                        view.parameter_binding,
                        view.fixed_state.state,
                        &bound_variable_names,
                    )
                }
            };
            recorded.or(synthesized)
        };
        let quantified_candidates =
            crate::kernel::search::universal_candidates(search_input.facts())
                .take_while(|_| !crate::instrumentation::deadline_exceeded_with_work(1));
        for quantified in quantified_candidates {
            // Reject shape-incompatible universals before Surface lookup or
            // synthesis. Candidate extraction is structural and bounded by
            // this one indexed fact and the focused branch goal; the expensive
            // form work is reserved for a specialization that can
            // actually mention the goal's concrete argument.
            let candidate_values =
                crate::kernel::forall_guided_instantiation_candidate_values(quantified, goal);
            let Proposition::ForAll { var, body, .. } = &quantified else {
                unreachable!("the universal candidate filter admits only universals")
            };
            if candidate_values.is_empty() {
                continue;
            }
            let recorded_surfaces = match search_input.context.as_ref() {
                ProofContext::Pure(context) => context
                    .theorem_context
                    .surface_requirements
                    .surfaces(quantified)
                    .cloned()
                    .collect::<Vec<_>>(),
                ProofContext::FixedState(context) => context
                    .surface_propositions
                    .surfaces(quantified)
                    .cloned()
                    .collect::<Vec<_>>(),
                ProofContext::Execution(_) => execution_view?
                    .surface_propositions
                    .surfaces(quantified)
                    .cloned()
                    .collect::<Vec<_>>(),
            };
            let predicate_environment = match search_input.context.as_ref() {
                ProofContext::Pure(context) => context.spec_definitions.predicates,
                ProofContext::FixedState(context) => context.spec_definitions.predicates,
                ProofContext::Execution(context) => context.spec_definitions.predicates,
            };
            let mut surfaces = Vec::new();
            for recorded in recorded_surfaces {
                let candidate = match recorded {
                    SyntaxProposition::PredicateCall {
                        ref name,
                        ref arguments,
                    } => predicate_environment.get(name).and_then(|definition| {
                        instantiate_click_predicate_definition(definition, arguments).ok()
                    }),
                    other => Some(other),
                };
                if let Some(candidate) = candidate
                    && !surfaces.contains(&candidate)
                {
                    surfaces.push(candidate);
                }
            }
            let synthesized = {
                // A call's definedness fact names its actual return point.
                // Raise it using that recorded point when the goal is later.
                let read_view = read_defined_goal
                    .then(|| search_input.premise_fixed_state_view())
                    .flatten();
                let _recorded_points = read_view.as_ref().map(|view| {
                    super::surface_synthesis::SynthesisRecordedPointsScope::enter(
                        view.fixed_state.recorded_states,
                    )
                });
                match search_input.context.as_ref() {
                    ProofContext::Pure(_) => None,
                    ProofContext::FixedState(context) => synthesize_surface_proposition(
                        quantified,
                        context.parameter_binding,
                        context.fixed_state.state,
                    ),
                    ProofContext::Execution(_) => {
                        let view = execution_view?;
                        synthesize_surface_proposition(
                            quantified,
                            view.parameter_binding,
                            view.fixed_state.state,
                        )
                    }
                }
            };
            if let Some(synthesized) = synthesized
                && !surfaces.contains(&synthesized)
            {
                surfaces.push(synthesized);
            }
            for surface in surfaces {
                for value in candidate_values.iter() {
                    let word = value.operand_view();
                    let argument = match word.written_literal_bits() {
                        Some((MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits)) => {
                            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                crate::kernel::int32(bits as u32),
                            )))
                        }
                        Some((MachineIntegerType::UInt64, bits)) => {
                            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                ProgramValue::uint64_literal(bits as u64),
                            )))
                        }
                        Some((MachineIntegerType::Int64, bits)) => {
                            Some(SyntaxTerm::ProgramExpression(ProgramExpression::value(
                                ProgramValue::int64_literal(bits as i64),
                            )))
                        }
                        _ if let Some(variable) = word.variable() => {
                            let Some(goal) = search_input.proposition_obligation() else {
                                continue;
                            };
                            goal.surface_bindings.iter().find_map(|(name, binding)| {
                                matches!(
                                    binding,
                                    SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) if matches!(value.value().written_machine(), Some((MachineIntegerType::Int32 | MachineIntegerType::UInt64 | MachineIntegerType::Int64, word)) if word.written_input_view().variable() == Some(variable))
                                )
                                .then(|| {
                                    SyntaxTerm::ProgramExpression(ProgramExpression::Variable(
                                        (name.clone()).into(),
                                    ))
                                })
                            })
                        }
                        _ => None,
                    };
                    let argument = argument.or_else(|| {
                        if !read_defined_goal {
                            return None;
                        }
                        let view = search_input.premise_fixed_state_view()?;
                        super::surface_synthesis::synthesize_surface_machine_operand_expression(
                            word,
                            view.parameter_binding,
                            view.fixed_state.state,
                        )
                    });
                    let Some(argument) = argument else {
                        continue;
                    };
                    let instantiated =
                        crate::kernel::try_instantiate_guided_candidate(body, **var, value)?;
                    let mut guard_facts = Vec::new();
                    let mut current = &instantiated;
                    let mut guards_available = true;
                    while let Proposition::Implies(guard, consequent) = current {
                        for conjunct in atomic_conjuncts(guard) {
                            if matches!(
                                normalize_proposition(conjunct),
                                NormalizedProposition::True
                            ) {
                                continue;
                            }
                            let exact = std::iter::once(conjunct.clone())
                                .chain(condition_polarity_forms(conjunct))
                                .find(|candidate| search_input.facts().contains(candidate));
                            let selected = exact.map(|fact| vec![fact]).or_else(|| {
                                crate::kernel::search::ProofSearch::derive_solve_atomic_proposition(
                                    search_input.facts().assumptions(),
                                    conjunct,
                                )
                                .map(|derivation| derivation.context_premises())
                            });
                            let Some(selected) = selected else {
                                guards_available = false;
                                break;
                            };
                            for actual in selected {
                                let Some(form) = surface_form(&actual) else {
                                    guards_available = false;
                                    break;
                                };
                                if !guard_facts
                                    .iter()
                                    .any(|(candidate, _)| candidate == &actual)
                                {
                                    guard_facts.push((actual, form));
                                }
                            }
                            if !guards_available {
                                break;
                            }
                        }
                        if !guards_available {
                            break;
                        }
                        current = consequent;
                    }
                    if !guards_available {
                        continue;
                    }
                    let Some(plan) = UniversalInstance::plan(
                        quantified,
                        &surface,
                        &argument,
                        &instantiated,
                        guard_facts.iter().map(CitedPremise::from_pair).collect(),
                        current != goal && !read_defined_goal,
                    ) else {
                        continue;
                    };
                    let Some(instantiated_proof) = Self::try_selected_instance(search_input, &plan)
                    else {
                        continue;
                    };
                    let conclusion = current.clone();
                    if &conclusion == goal || read_defined_goal {
                        if let Ok(closed) = instantiated_proof
                            .driver()
                            .apply_step(ProofStep::CloseByFact)
                            && closed.is_complete()
                        {
                            return Some(closed);
                        }
                        continue;
                    }

                    let transport_assumptions = search_input
                        .facts()
                        .assumptions()
                        .clone()
                        .assume_proposition(conclusion.clone());
                    let Some(transport_derivation) =
                        crate::kernel::search::ProofSearch::derive_solve_atomic_proposition(
                            &(transport_assumptions),
                            goal,
                        )
                    else {
                        continue;
                    };
                    let Some(source) = &plan.transport else {
                        continue;
                    };
                    let mut transport_facts = vec![source.clone()];
                    let mut transport_written = true;
                    for premise in transport_derivation.context_premises() {
                        if premise == conclusion {
                            continue;
                        }
                        if matches!(premise, Proposition::ForAll { .. })
                            && quantified_equivalent_available_fact(
                                &premise,
                                std::slice::from_ref(quantified),
                            )
                            .is_some()
                        {
                            // `Instantiate` has already checked this
                            // universal and published its selected conclusion.
                            // Do not feed the quantified source back into the
                            // following transport as an unrelated premise.
                            continue;
                        }
                        let Some(form) = surface_form(&premise) else {
                            transport_written = false;
                            break;
                        };
                        if !transport_facts.iter().any(|fact| fact.kernel == premise) {
                            transport_facts.push(CitedPremise {
                                kernel: premise,
                                spelling: form,
                            });
                        }
                    }
                    if !transport_written {
                        continue;
                    }
                    let target = CitedPremise {
                        kernel: goal.clone(),
                        spelling: search_input.goal_spelling()?,
                    };
                    match Self::try_fact_transport_from_candidates(
                        &instantiated_proof,
                        TransportSource::Selected(source),
                        &target,
                        transport_facts,
                    ) {
                        Ok(Some(transported)) if transported.focused_discharged() => {
                            return Some(transported);
                        }
                        Ok(_) | Err(_) => {}
                    }
                }
            }
        }
        None
    }

    /// Builds the binder-introduction chain from only the universal premises
    /// selected by the atomic decision. The planner never scans the ambient
    /// fact set; every resulting refinement applies directly to this `Proof`.
    pub(in crate::surface::proof) fn try_selected_forall_goal(
        search_input: &Proof<'a>,
        goal: &Proposition,
        surface_goal: &SyntaxProposition,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_forall_goal");
        let (
            Proposition::ForAll {
                sort: Sort::INT32, ..
            },
            SyntaxProposition::ForAll { name, .. },
        ) = (goal, surface_goal)
        else {
            return None;
        };
        let opened = search_input.driver().apply_step(ProofStep::Intro).ok()?;
        let binding = opened
            .proposition_obligation()?
            .surface_bindings
            .get(name)?;
        let witness = *binding
            .machine_word(MachineIntegerType::Int32)?
            .variable()?;
        let argument =
            SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.clone().into()));
        let antecedent = match (opened.goal()?, opened.goal_spelling()?) {
            (Proposition::Implies(guard, _), SyntaxProposition::Implies(spelling, _)) => {
                Some(CitedPremise {
                    kernel: guard.as_ref().clone(),
                    spelling: *spelling,
                })
            }
            _ => None,
        };
        let input = if antecedent.is_some() {
            opened.driver().apply_step(ProofStep::Intro).ok()?
        } else {
            opened.clone()
        };
        let plan = plan_explicit_forall_goal_from_premises(
            input.goal()?,
            witness,
            &argument,
            antecedent.as_ref(),
            premise_pairs,
        )?;
        let mut closed = Self::try_universal_steps_with_arithmetic(&input, plan)?;
        if antecedent.is_some() {
            closed = opened.finish_generated_intro(&input, closed).ok()?;
        }
        search_input.finish_generated_intro(&opened, closed).ok()
    }

    /// Introduce the actual binders and guard once. A reflexive read
    /// selects an observation. Only checked separations can preserve it.
    pub(in crate::surface::proof) fn try_selected_unchanged_load_forall_goal(
        search_input: &Proof<'a>,
        surface_goal: &SyntaxProposition,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_unchanged_load_forall_goal");
        search_input.focused_outcome_data()?;
        let mut cursor = surface_goal;
        let mut proof = search_input.clone();
        let mut openings = Vec::new();
        while let SyntaxProposition::ForAll { body, .. } = cursor {
            let introduced = proof.driver().apply_step(ProofStep::Intro).ok()?;
            openings.push((proof, introduced.clone()));
            proof = introduced;
            cursor = body;
        }
        if openings.is_empty() {
            return None;
        }
        // The guard is read from the goal `intro` left, which names each
        // binder as `intro` bound it; the written goal may name a binder a
        // capture-avoiding substitution freshened, which nothing binds.
        let goal_spelling = proof.goal_spelling();
        let SyntaxProposition::Implies(antecedent, _) = goal_spelling.as_ref()?.clone() else {
            return None;
        };
        let Proposition::Implies(guard, _) = proof.goal()? else {
            return None;
        };
        let guards = CitedPremise {
            kernel: guard.as_ref().clone(),
            spelling: *antecedent,
        }
        .written_conjuncts()?;
        let introduced = proof.driver().apply_step(ProofStep::Intro).ok()?;
        openings.push((proof, introduced.clone()));
        proof = introduced;
        for guard in &guards {
            proof = Self::publish_selected_fact(&proof, guard).ok()?;
        }
        let target = CitedPremise {
            kernel: proof.goal()?.clone(),
            spelling: proof.goal_spelling()?,
        };
        let transported = Self::try_fixed_state_fact_transport(
            &proof,
            TransportSource::EarlierRead,
            &target,
            guards,
        )
        .ok()??;
        let mut closed = if transported.is_complete() {
            transported
        } else {
            Self::try_direct_logical_closure(&transported)
                .ok()
                .flatten()?
        };
        for (parent, introduced) in openings.into_iter().rev() {
            closed = parent.finish_generated_intro(&introduced, closed).ok()?;
        }
        Some(closed)
    }

    pub(in crate::surface::proof) fn try_typed_atomic_solve_closure(
        search_input: &Proof<'a>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_typed_atomic_solve_closure");
        let (goal, derivation, premise_pairs) =
            crate::surface::proof::ProofSearch::selected_solve_derivation(search_input, false)?;
        // Resource unfolding records the body conjunction as one checked
        // fact.  Special derivations cite the exact relation leaf, so expose
        // that leaf through an ordinary checked `have` proof before
        // constructing a certificate.  This keeps certificate premises
        // top-level and preserves the source spelling/state that produced
        // the resource fact.
        match crate::surface::proof::ProofSearch::extract_special_conjunct_premises(
            search_input,
            &derivation,
            &premise_pairs,
        ) {
            Ok(Some(extracted)) if extracted.is_complete() => Some(extracted),
            Ok(Some(extracted)) => {
                crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                    &(extracted),
                    &goal,
                    &derivation,
                    &premise_pairs,
                )
            }
            Ok(None) => crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                search_input,
                &goal,
                &derivation,
                &premise_pairs,
            ),
            Err(()) => crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                search_input,
                &goal,
                &derivation,
                &premise_pairs,
            ),
        }
    }

    pub(in crate::surface::proof) fn extract_special_conjunct_premises(
        search_input: &Proof<'a>,
        derivation: &PropositionDerivation,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Result<Option<Proof<'a>>, ()> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("extract_special_conjunct_premises");
        let exact_sources = premise_pairs
            .iter()
            .map(|(kernel, surface)| (kernel, surface))
            .collect::<BTreeMap<_, _>>();
        let surface_facts = search_input.context_surface_propositions().ok_or(())?;
        let mut proof = search_input.clone();
        let mut extracted = false;
        for premise in derivation.context_premises().iter() {
            check_verification_deadline().map_err(|_| ())?;
            if proof.facts().contains_top_level(premise)
                || !proof.facts().contains_proper_conjunct(premise)
            {
                continue;
            }
            // A spelling inherited from another execution point can denote
            // a different load. Name this checked leaf in the current frame.
            // A conflicting citation cannot stand in for that leaf.
            let source = Self::available_surface_fact(&proof, surface_facts, premise).ok_or(())?;
            if exact_sources
                .get(premise)
                .is_some_and(|selected| **selected != source)
            {
                return Err(());
            }
            let successor = Self::publish_selected_fact(
                &proof,
                &CitedPremise {
                    kernel: premise.clone(),
                    spelling: source,
                },
            )
            .map_err(|_| ())?;
            // The selected fact must be available at the top level for the
            // next step. Polarity and state conversions need their own proof.
            if !successor.is_complete() && !successor.facts().contains_top_level(premise) {
                return Err(());
            }
            // Establishing a premise can also discharge the goal. Its checked
            // completion is sufficient; later premises require an open goal.
            if successor.is_complete() {
                return Ok(Some(successor));
            }
            proof = successor;
            extracted = true;
        }
        Ok(extracted.then_some(proof))
    }

    /// Each citation has already been resolved at the proof site. A
    /// strategy can change the spelling it emits without reading it back.
    pub(in crate::surface::proof) fn try_deduce(
        search_input: &Proof<'a>,
        premises: &[CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_deduce");
        if crate::surface::proof::implicit_solve_scope::checked_only() {
            crate::instrumentation::replay_forbids_discovery("deduce");
            return None;
        }
        // An explicitly cited goal needs no discovery. Check the entire
        // list even when the first citation already supplies the goal.
        let driver = search_input.driver();
        if let Some(goal) = search_input.goal()
            && premises.iter().any(|premise| {
                &premise.kernel == goal
                    || crate::kernel::proof::propositions_are_alpha_equal(&premise.kernel, goal)
            })
            && premises.iter().all(|premise| {
                search_input
                    .facts()
                    .listed_premise_available(&premise.kernel, &[], false)
            })
            && let Ok(closed) = driver.apply_step(ProofStep::CloseByFact)
        {
            return Some(closed);
        }
        if premises.len() <= 4
            && let Some(goal) = search_input.goal()
            && (crate::kernel::proof::fact_reasoning::has_unsigned_operation(goal)
                || premises.iter().any(|p| {
                    crate::kernel::proof::fact_reasoning::has_unsigned_operation(&p.kernel)
                }))
            && let Ok(closed) = driver.apply_cited_uintn(premises)
        {
            return Some(closed);
        }
        // Every strategy below cites those facts spelled from their kernel
        // terms, so none depends on how the author wrote them.
        let cited = search_input.spelled_citations(premises);
        let surfaces = CitedPremise::spellings(&cited);
        // The two bounds identify the predecessor theorem directly. Check
        // that application before trying more general order theorems.
        if cited.len() == 2
            && let Some(goal) = search_input.goal()
            && signed_nonstrict_parts(goal).is_some()
            && let Some(tactics) = plan_explicit_predecessor_upper_bound(
                goal,
                &cited
                    .iter()
                    .map(|premise| (premise.kernel.clone(), premise.spelling.clone()))
                    .collect::<Vec<_>>(),
            )
            && let Ok(Some(closed)) = driver.try_generated_linear_script(&tactics)
            && closed.focused_discharged()
        {
            return Some(closed);
        }
        if let Some(closed) = Self::try_single_theorem_using(search_input, &surfaces, &cited) {
            return Some(closed);
        }
        if let Some(closed) = Self::try_deduce_before_arithmetic(search_input, &cited) {
            return Some(closed);
        }
        // This step records the premises as written and spells them itself.
        search_input
            .driver()
            .apply_cited_arithmetic(premises)
            .ok()
            .filter(|closed| closed.is_complete() || closed.focused_discharged())
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_cited_operation_identities(
                    search_input,
                    &cited,
                )
                .ok()
                .flatten()
            })
    }

    /// Replay one candidate with its selected evidence. A reversed equality
    /// can still close by the indexed fact check after ordinary application.
    fn apply_discovered_theorem(
        search_input: &Proof<'a>,
        application: TheoremApplication,
        adaptation: Option<signed_order::Adaptation>,
        cited: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("apply_discovered_theorem");
        let applied = if let Some(plan) = adaptation {
            let (first, second) = if plan.before {
                (plan.law, application)
            } else {
                (application, plan.law)
            };
            let Some(proof) = attempt::candidate_outcome(
                search_input
                    .driver()
                    .apply_cited_planned_theorem(first, cited),
            )?
            else {
                return Ok(None);
            };
            // A declaration can have several conclusions. Pass the actual
            // signed bounds the first application checked, including any
            // already present in the context. The next law checks the link.
            let mut evidence = cited.to_vec();
            for fact in proof.checked_facts() {
                for bound in atomic_conjuncts(fact) {
                    if signed_nonstrict_parts(bound).is_none() {
                        continue;
                    }
                    let Some(spelling) = proof.structural_proposition_candidate(bound) else {
                        continue;
                    };
                    evidence.push(CitedPremise {
                        kernel: bound.clone(),
                        spelling,
                    });
                }
            }
            proof
                .driver()
                .apply_cited_planned_theorem(second, &evidence)
        } else {
            search_input
                .driver()
                .apply_cited_planned_theorem(application, cited)
        };
        let Some(proof) = attempt::candidate_outcome(applied)? else {
            return Ok(None);
        };
        if proof.is_complete() || proof.focused_discharged() {
            return Ok(Some(proof));
        }
        Ok(
            attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))?
                .filter(|closed| closed.is_complete() || closed.focused_discharged()),
        )
    }

    /// Discover one application, optionally bridged by one fixed order law.
    /// The plan checks only the selected list, including argument guards,
    /// and records a replayable bare application.
    fn try_single_theorem_using(
        search_input: &Proof<'a>,
        surfaces: &[SyntaxProposition],
        cited: &[CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_single_theorem_using");
        use crate::surface::planning::theorems::TheoremConclusionMatch;
        use attempt::SearchFailureKind;
        let mut scope = attempt::search_scope("theorem discovery");
        let mut matched = false;
        let goal_spelling = search_input.goal_spelling();
        let Some(goal) = goal_spelling.as_ref() else {
            attempt::record_theorem_discovery_note(
                SearchFailureKind::Unsupported,
                "no surface goal is available for theorem discovery".into(),
            );
            return None;
        };
        // Kernel laws have no declaration in the conclusion index. Use the
        // same checked application path and only the premises deduce listed.
        if let Some(member) = exact_zero_count_member(goal) {
            matched = true;
            if let Some(closed) = Self::apply_discovered_theorem(
                search_input,
                population_zero_application(member),
                None,
                cited,
            )
            .ok()?
            {
                scope.succeed();
                return Some(closed);
            }
        }
        let (environment, predicates) = match search_input.context.as_ref() {
            ProofContext::Pure(context) => (
                context.theorems.environment,
                context.spec_definitions.predicates,
            ),
            ProofContext::FixedState(context) => (
                context.theorems.environment,
                context.spec_definitions.predicates,
            ),
            ProofContext::Execution(context) => (
                context.theorems.environment,
                context.spec_definitions.predicates,
            ),
        };
        let filter = std::cell::LazyCell::new(|| {
            crate::surface::planning::theorems::PremiseFilter::new(
                predicates,
                cited.iter().map(|fact| &fact.kernel),
            )
        });
        // Match the proposition a name denotes. Keep the original citations
        // for application, including facts captured at earlier program points.
        let premises = surfaces
            .iter()
            .map(|p| search_input.fact_spelling(p))
            .collect::<Vec<_>>();
        // Complete the exact search before adapting any candidate. Only
        // signed order citations or goals justify a second indexed pass.
        let bounds = std::cell::LazyCell::new(|| {
            signed_order::Bounds::new(search_input, cited, &premises, goal)
        });
        for adapting in [false, true] {
            if adapting && !bounds.applicable(matched) {
                break;
            }
            for candidate in environment.conclusion_candidates(goal) {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    attempt::record_theorem_discovery_note(
                        SearchFailureKind::Exhausted,
                        "theorem discovery budget exhausted".into(),
                    );
                    return None;
                }
                if search_input.claim_label().owner() == candidate.name {
                    continue;
                }
                let definition = environment.get(&candidate.name)?;
                // Keep one full rejection for the ordinary instantiated
                // diagnostic. Later incompatible candidates need no matching.
                if matched && filter.excludes(definition) {
                    continue;
                }
                let conclusion = candidate.conclusion(definition);
                let output = adapting.then(|| bounds.output(conclusion)).flatten();
                if adapting && output.is_none() && !bounds.has_inputs() {
                    continue;
                }
                let target = output.as_ref().map_or(goal, |plan| &plan.intermediate);
                for outcome in crate::surface::planning::theorems::theorem_conclusion_matches(
                    definition, conclusion, target, &premises,
                ) {
                    if !adapting {
                        matched = true;
                    }
                    let application = match outcome {
                        TheoremConclusionMatch::Application(application) => application,
                        TheoremConclusionMatch::UndeterminedArgument(name) => {
                            attempt::record_theorem_discovery_note(
                                SearchFailureKind::UndeterminedArgument,
                                format!(
                                    "theorem `{}`: argument `{name}` cannot be inferred from the goal and listed premises; supply it with explicit apply(...)",
                                    candidate.name
                                ),
                            );
                            continue;
                        }
                        TheoremConclusionMatch::Exhausted => {
                            attempt::record_theorem_discovery_note(
                                SearchFailureKind::Exhausted,
                                "theorem discovery budget exhausted".into(),
                            );
                            return None;
                        }
                    };
                    let adaptation = if adapting {
                        let Some(plan) = output
                            .clone()
                            .or_else(|| bounds.input(definition, &application))
                        else {
                            continue;
                        };
                        Some(plan)
                    } else {
                        None
                    };
                    if let Some(closed) =
                        Self::apply_discovered_theorem(search_input, application, adaptation, cited)
                            .ok()?
                    {
                        scope.succeed();
                        return Some(closed);
                    }
                }
            }
        }
        // Index lookup can spend the remaining work even when its bucket is
        // empty. Observe that exhaustion without charging another checkpoint.
        if crate::instrumentation::deadline_exceeded_with_work(0) {
            attempt::record_theorem_discovery_note(
                SearchFailureKind::Exhausted,
                "theorem discovery budget exhausted".into(),
            );
        } else if !matched {
            attempt::record_theorem_discovery_note(
                SearchFailureKind::NoMatch,
                "no available theorem conclusion matched the goal in the supported structural fragment".into(),
            );
        }
        None
    }

    /// Establish the goal's machine-operation identities from only the
    /// listed bounds and type ranges, then retry arithmetic with those
    /// explicit identities. Each bound and identity remains in expansion.
    pub(in crate::surface::proof) fn try_cited_operation_identities(
        search_input: &Proof<'a>,
        cited: &[CitedPremise],
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_cited_operation_identities");
        let Some(goal) = search_input.goal() else {
            return Ok(None);
        };
        if integer_affine_claim(goal).is_none() {
            return Ok(None);
        }
        let premises = cited
            .iter()
            .map(|premise| premise.kernel.clone())
            .collect::<Vec<_>>();
        let identities = operation_identities(machine_observations(goal, &premises));
        if identities.is_empty() {
            return Ok(None);
        }
        let identities = identities.iter().collect::<Vec<_>>();
        let Ok(ProvedIdentities {
            proof, established, ..
        }) = crate::surface::proof::ProofSearch::prove_operation_identities(
            search_input,
            &identities,
            Some(cited),
        )?
        else {
            return Ok(None);
        };
        let mut premises = cited.to_vec();
        premises.extend(
            established
                .into_iter()
                .map(|(kernel, spelling)| CitedPremise { kernel, spelling }),
        );
        Ok(proof
            .driver()
            .apply_cited_arithmetic(&premises)
            .ok()
            .filter(|closed| closed.is_complete() || closed.focused_discharged()))
    }

    /// Name the file-scope object selected by the pointer's defining
    /// store. Replay cites that equality and checks the current permission.
    fn try_linked_pointer_viewability(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_linked_pointer_viewability");
        let Some(Proposition::MemoryLoadable {
            base,
            bytes,
            wide: false,
            ..
        }) = search_input.goal()
        else {
            return Ok(None);
        };
        let goal_spelling = search_input.goal_spelling();
        let Some(SyntaxProposition::Loadable { segment }) = goal_spelling.as_ref() else {
            return Ok(None);
        };
        let ContractSegmentSurface::Range {
            base: written,
            start,
            end,
        } = &segment.surface
        else {
            return Ok(None);
        };
        if segment.state != ContractSegmentState::Current || bytes.as_const().is_none() {
            return Ok(None);
        }
        let stored = crate::kernel::pointer_read_over_immediate_store(base);
        let address = stored.as_ref().unwrap_or(base);
        let AddressBase::StaticObject { binding } = &address.base else {
            return Ok(None);
        };
        if binding.function().is_some() || !matches!(address.offset.view(), OffsetView::Constant(0))
        {
            return Ok(None);
        }

        let observe = |segment| ProofStep::ObserveResource(ResourceClause::ViewMemory(segment));
        let observed =
            attempt::candidate_outcome(search_input.driver().apply_step(observe(segment.clone())))?;
        let proof = if let Some(proof) = observed {
            proof
        } else if stored.is_some() {
            let candidate = (|| {
                let object = ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable(
                    binding.clone().into(),
                )));
                let object_expression = SyntaxTerm::ProgramExpression(object.clone());
                let equality = SyntaxProposition::Comparison {
                    left: written.clone(),
                    operator: ComparisonOperator::Equal,
                    right: object_expression.clone(),
                };
                let equality = CitedPremise {
                    kernel: Proposition::condition_is(
                        StoredConditionTerm::address_equal(base, address),
                        true,
                    ),
                    spelling: equality,
                };
                let (proof, equality) = search_input.driver().have_by_fact(equality)?;
                let rewritten = proof.driver().apply_cited_rewrite(&equality)?;
                if rewritten.focused_discharged() {
                    return Ok(rewritten);
                }
                rewritten.driver().apply_step(observe(ContractSegment {
                    base: object,
                    surface: ContractSegmentSurface::Range {
                        base: object_expression,
                        start: start.clone(),
                        end: end.clone(),
                    },
                    ..segment.clone()
                }))
            })();
            let Some(proof) = attempt::candidate_outcome(candidate)? else {
                return Ok(None);
            };
            proof
        } else {
            return Ok(None);
        };
        if proof.focused_discharged() {
            return Ok(Some(proof));
        }
        attempt::candidate_outcome(proof.driver().apply_step(ProofStep::CloseByFact))
    }

    /// Both forms of solve select the same explicit endpoint proof. Ambient
    /// source enumeration belongs only to the unrestricted smart tactic.
    pub(in crate::surface::proof) fn try_ordinary_viewability_restriction_closure(
        search_input: &Proof<'a>,
        selected: Option<&[CitedPremise]>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_ordinary_viewability_restriction_closure");
        let Some(Proposition::MemoryLoadable { wide, .. }) = search_input.goal() else {
            return None;
        };
        let goal_spelling = search_input.goal_spelling();
        let target = goal_spelling.as_ref()?;
        // Reject other goal shapes before selecting any ambient premises.
        let SyntaxProposition::Loadable {
            segment: target_segment,
        } = target
        else {
            return None;
        };
        let ContractSegmentSurface::Range { .. } = &target_segment.surface else {
            return None;
        };
        // The goal's own range may be held as written; then nothing is
        // narrowed. This asks for that one permission in the current state.
        if target_segment.state == ContractSegmentState::Current {
            let observed = search_input
                .driver()
                .apply_step(ProofStep::ObserveResource(ResourceClause::ViewMemory(
                    target_segment.clone(),
                )))
                .and_then(|proof| {
                    if proof.focused_discharged() {
                        Ok(proof)
                    } else {
                        proof.driver().apply_step(ProofStep::CloseByFact)
                    }
                });
            if let Ok(proof) = observed
                && (proof.is_complete() || proof.focused_discharged())
            {
                return Some(proof);
            }
        }
        let recorded;
        let evidence = match selected {
            Some(selected) => selected,
            None => {
                let maps = [
                    search_input.local_surface_facts(),
                    search_input.context_surface_propositions()?,
                ];
                recorded = maps
                    .into_iter()
                    .flat_map(|map| {
                        map.requirement_kernel_atoms_for_search()
                            .filter(|atom| {
                                matches!(
                                    atom,
                                    Proposition::MemoryLoadable { .. }
                                        | Proposition::ConditionIs(..)
                                )
                            })
                            .map(|atom| {
                                let (spelling, kernel) = map
                                    .recorded_requirement(atom)
                                    .expect("a recorded atom retains its enclosing clause");
                                CitedPremise {
                                    kernel: kernel.clone(),
                                    spelling: spelling.clone(),
                                }
                            })
                    })
                    .collect::<Vec<_>>();
                &recorded
            }
        };
        for recorded_source in evidence {
            let mut source = &recorded_source.spelling;
            while let SyntaxProposition::At { proposition, .. } = source {
                source = proposition;
            }
            let SyntaxProposition::Loadable { segment } = source else {
                continue;
            };
            // A past view suggests a descriptor to try, not evidence that it
            // is still live. The ordinary observation selects an exact held
            // permission in the current state; it never follows history.
            let mut segment = segment.clone();
            segment.state = ContractSegmentState::Current;
            let source = SyntaxProposition::Loadable {
                segment: segment.clone(),
            };
            let prepared = (|| {
                let driver = search_input.driver();
                let scope = if selected.is_some() && recorded_source.spelling == source {
                    // The caller already resolved a current citation. A past
                    // descriptor, in contrast, needs a new current observation.
                    driver.open_have_kernel(recorded_source.kernel.clone(), source)?
                } else {
                    driver.open_have(source)?
                };
                let close =
                    |scope: &ProofScope<'a>| scope.driver().apply_step(ProofStep::CloseByFact);
                let scope = close(&scope).or_else(|_| {
                    let observed = scope.driver().apply_step(ProofStep::ObserveResource(
                        ResourceClause::ViewMemory(segment),
                    ))?;
                    close(&observed)
                })?;
                scope.join_cited()
            })();
            let Ok((prepared, view)) = prepared else {
                continue;
            };
            if prepared.is_complete() || prepared.focused_discharged() {
                return Some(prepared);
            }
            let mut cited = evidence.to_vec();
            cited.push(view.clone());
            let SyntaxProposition::Loadable { segment: parent } = &view.spelling else {
                continue;
            };
            if view.spelling != *target
                && ((has_direct_endpoints(parent) && has_direct_endpoints(target_segment))
                    || (!*wide
                        && matches!(
                            &target_segment.end,
                            ProgramExpression::Add(..) | ProgramExpression::Subtract(..)
                        ))
                    || (*wide && matches!(&target_segment.base, ProgramExpression::Add(..))))
                && let Some(done) = Self::try_selected_viewability_containment(
                    &prepared,
                    std::slice::from_ref(&view),
                    if selected.is_none() {
                        ViewPremises::Recorded(&cited)
                    } else {
                        ViewPremises::Selected(&cited)
                    },
                )
            {
                return Some(done);
            }
        }
        None
    }

    /// Prove one intermediate goal using exactly the selected facts.
    /// The joined scope carries the checked claim for the next application.
    pub(super) fn try_prove_by_theorem(
        scope: ProofScope<'a>,
        law: TheoremApplication,
        selected: &[CitedPremise],
    ) -> Result<Option<(Proof<'a>, CitedPremise)>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_prove_by_theorem");
        let Some(body) = Self::apply_discovered_theorem(scope.body(), law, None, selected)? else {
            return Ok(None);
        };
        attempt::candidate_outcome(scope.driver().with_checked_body(body).join_cited())
    }

    /// Check the proposed bounds in order. Each later arithmetic step may
    /// use the earlier checks, including their original machine observations.
    fn try_view_bounds(
        input: &Proof<'a>,
        premises: ViewPremises<'_>,
        bounds: impl IntoIterator<Item = CitedPremise>,
    ) -> Option<(Proof<'a>, Vec<CitedPremise>)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_view_bounds");
        let mut evidence = match premises {
            ViewPremises::Selected(facts) | ViewPremises::Recorded(facts) => facts.to_vec(),
        };
        let mut proof = input.clone();
        let mut checked = Vec::new();
        for bound in bounds {
            let scope = proof
                .driver()
                .open_have_kernel(bound.kernel, bound.spelling)
                .ok()?;
            let driver = scope.driver();
            let closed = match premises {
                ViewPremises::Recorded(_) => driver
                    .apply_step(ProofStep::CloseByFact)
                    .or_else(|_| driver.apply_cited_arithmetic(&evidence)),
                ViewPremises::Selected(_) => driver.apply_cited_arithmetic(&evidence),
            }
            .ok()?;
            let (next, fact) = closed.join_cited().ok()?;
            proof = next;
            evidence.push(fact.clone());
            checked.push(fact);
        }
        Some((proof, checked))
    }

    /// A subrange ending at a signed sum needs bounds on its mathematical
    /// value and the identity relating that value to the actual machine word.
    fn try_computed_view_bounds(
        input: &Proof<'a>,
        premises: ViewPremises<'_>,
        word: MachineOperandView<'_>,
        written: &SyntaxTerm,
        [low, start, end, high]: [&Operand; 4],
    ) -> Option<(Proof<'a>, Vec<CitedPremise>)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_computed_view_bounds");
        use crate::kernel::MachineBinaryOp::{Add, Subtract};
        use integer_composition::less_equal;
        let (MachineIntegerType::Int32, op @ (Add | Subtract), [a, b]) = word.binary()? else {
            return None;
        };
        let format = MachineIntegerType::Int32;
        let [left, right] = integer_composition::written_arithmetic_operands(written, format, op)?;
        let exact = Operand::observe(a, format, &left)?
            .sum_or_difference(Operand::observe(b, format, &right)?, op == Subtract);
        let [minimum, maximum] = exact.clone().range(format);
        let (proof, checked) = Self::try_view_bounds(
            input,
            premises,
            [
                less_equal(low, start),
                less_equal(start, &exact),
                less_equal(&exact, high),
                minimum,
                maximum,
            ],
        )?;
        let domain = CitedPremise::signed_sum_domain(word, written)?;
        let (proof, domain) = proof.driver().have_by_fact(domain).ok()?;
        let law = TheoremApplication {
            name: if op == Add {
                "click::integer::int32_add_to_integer"
            } else {
                "click::integer::int32_subtract_to_integer"
            }
            .into(),
            arguments: vec![left, right].into(),
        };
        let (mut proof, identity) =
            prove_integer_claim(&proof, end.equal_to(&exact), Some((law, vec![domain]))).ok()?;
        let mut bounds = vec![checked.into_iter().next()?];
        for bound in [less_equal(start, end), less_equal(end, high)] {
            let scope = proof
                .driver()
                .open_have_kernel(bound.kernel, bound.spelling)
                .ok()?;
            let rewritten = scope.driver().apply_cited_rewrite(&identity).ok()?;
            let closed = if rewritten.is_complete() {
                rewritten
            } else {
                rewritten.driver().apply_step(ProofStep::CloseByFact).ok()?
            };
            let (next, fact) = closed.join_cited().ok()?;
            proof = next;
            bounds.push(fact);
        }
        Some((proof, bounds))
    }

    /// Restrict to a tail, rebase the tail and finally restrict its length.
    /// Prove containment along that chain, leaving one view restriction to
    /// the caller. The library checks all three links and both compositions.
    fn try_rebased_view_containment(
        input: &Proof<'a>,
        premises: ViewPremises<'_>,
        goal: &Proposition,
        spelling: &SyntaxProposition,
    ) -> Option<(Proof<'a>, CitedPremise)> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_rebased_view_containment");
        use integer_composition::less_equal;
        let SyntaxProposition::Contains { parent, child } = spelling else {
            return None;
        };
        let (ResourceSubject::Memory(source), ResourceSubject::Memory(target)) = (parent, child)
        else {
            return None;
        };
        let (base, lo, hi) = source.surface_range()?;
        let (pointer, zero, requested) = target.surface_range()?;
        let RebasedView {
            offset,
            remaining,
            tail,
            rebased,
        } = rebased_view(source, target)?;
        let (outer, inner) = containment_ranges(goal)?;
        let Resource::Memory(range) = outer else {
            return None;
        };
        // The child stores the shifted address, not the original offset.
        let index = input.capture_program_argument(&offset).ok()?;
        let (_, word) = index.value().written_machine()?;
        let [suffix, shifted] =
            range.rebased_tail(&crate::kernel::StoredMachineTerm::from_operand(word)?)?;
        let suffix = CitedResource {
            kernel: Resource::Memory(suffix),
            spelling: tail,
        };
        let shifted = CitedResource {
            kernel: Resource::Memory(shifted),
            spelling: rebased,
        };
        let root = CitedResource::new(outer, parent);
        let target = CitedResource::new(inner, child);
        let [low, high] = range_observations(outer, lo, hi)?;
        let [at, _] = range_observations(&suffix.kernel, &offset, hi)?;
        let [origin, length] = range_observations(&shifted.kernel, zero, &remaining)?;
        let [_, count] = range_observations(inner, zero, requested)?;
        let (mut proof, bounds) = Self::try_view_bounds(
            input,
            premises,
            [
                less_equal(&low, &at),
                less_equal(&at, &high),
                less_equal(&high, &high),
                less_equal(&origin, &at),
                less_equal(&origin, &origin),
                less_equal(&origin, &count),
                less_equal(&count, &length),
            ],
        )?;
        let apply = |name: &str, arguments: Vec<&SyntaxTerm>| TheoremApplication {
            name: format!("click::separation::{name}"),
            arguments: separation_index_arguments(arguments.into_iter().cloned().collect()).into(),
        };
        let mut previous: Option<CitedPremise> = None;
        let links = [
            (
                &root,
                &suffix,
                apply("contains_subrange", vec![base, lo, hi, &offset, hi]),
            ),
            (
                &suffix,
                &shifted,
                apply("contains_rebase", vec![base, &offset, hi]),
            ),
            (
                &shifted,
                &target,
                apply(
                    "contains_subrange",
                    vec![pointer, zero, &remaining, zero, requested],
                ),
            ),
        ];
        let mut links = links.into_iter().peekable();
        while let Some((a, b, application)) = links.next() {
            let claim = a.contains(b);
            let scope = proof
                .driver()
                .open_have_kernel(claim.kernel, claim.spelling)
                .ok()?;
            let (current, link) =
                Self::try_prove_by_theorem(scope, application, &bounds).ok()??;
            let (next, fact) = if let Some(prior) = previous {
                let claim = if links.peek().is_none() {
                    CitedPremise {
                        kernel: goal.clone(),
                        spelling: spelling.clone(),
                    }
                } else {
                    root.contains(b)
                };
                let scope = current
                    .driver()
                    .open_have_kernel(claim.kernel, claim.spelling)
                    .ok()?;
                Self::try_prove_by_theorem(
                    scope,
                    TheoremApplication {
                        name: "click::separation::contains_trans".into(),
                        arguments: vec![root.argument(), a.argument(), b.argument()].into(),
                    },
                    &[prior, link],
                )
                .ok()??
            } else {
                (current, link)
            };
            proof = next;
            previous = Some(fact);
        }
        Some((proof, previous?))
    }

    /// Use only selected viewability and condition premises. Prove the
    /// endpoint comparisons separately and apply the range containment law.
    fn try_selected_viewability_containment(
        search_input: &Proof<'a>,
        sources: &[CitedPremise],
        premises: ViewPremises<'_>,
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_viewability_containment");
        let derive = |scope: ProofScope<'a>| {
            let driver = scope.driver();
            let closed = match premises {
                ViewPremises::Selected(selected) => driver.try_deduce_from(selected)?,
                ViewPremises::Recorded(recorded) => driver
                    .apply_step(ProofStep::CloseByFact)
                    .ok()
                    .or_else(|| driver.try_deduce_from(recorded))?,
            };
            closed.join_cited().ok()
        };
        let goal_spelling = search_input.goal_spelling();
        let SyntaxProposition::Loadable {
            segment: target_segment,
        } = goal_spelling.as_ref()?
        else {
            return None;
        };
        let child = ResourceSubject::Memory(target_segment.clone());
        for cited in sources {
            let mut descriptor = &cited.spelling;
            while let SyntaxProposition::At { proposition, .. } = descriptor {
                descriptor = proposition;
            }
            let SyntaxProposition::Loadable {
                segment: source_segment,
            } = descriptor
            else {
                continue;
            };
            if crate::instrumentation::deadline_exceeded_with_work(1) {
                return None;
            }
            // Retain the selected citation. If it names another memory
            // state, first establish the current view across recorded effects.
            let current_source = SyntaxProposition::Loadable {
                segment: source_segment.clone(),
            };
            let prepare_source = || {
                if &cited.spelling == descriptor {
                    return Some((search_input.clone(), cited.clone()));
                }
                let scope = search_input.driver().open_have(current_source).ok()?;
                let goal = scope.goal()?;
                if goal == &cited.kernel {
                    return Some((search_input.clone(), cited.clone()));
                }
                let body = Self::try_local_viewability_preservation(
                    scope.body(),
                    goal,
                    std::slice::from_ref(cited),
                )?;
                scope.driver().with_checked_body(body).join_cited().ok()
            };
            let Some((view_proof, source)) = prepare_source() else {
                continue;
            };
            let parent = ResourceSubject::Memory(source_segment.clone());
            let containment = SyntaxProposition::Contains {
                parent: parent.clone(),
                child: child.clone(),
            };
            let prepared = (|| {
                // A fixed byte span can cross element widths, where the
                // element-range theorem below does not apply.
                let scope = view_proof.driver().open_have(containment.clone()).ok()?;
                let goal = scope.goal()?.clone();
                if normalizes_context_free(&goal)
                    && let Ok(closed) = scope.driver().apply_step(ProofStep::CloseByFact)
                {
                    return closed.join_cited().ok();
                }
                let (base, lo, hi) = source_segment.surface_range()?;
                let (target_base, inner_lo, inner_hi) = target_segment.surface_range()?;
                if source_segment.state != target_segment.state {
                    return None;
                }
                let (parent, child) = containment_ranges(&goal)?;
                let (Resource::Memory(outer), Resource::Memory(inner)) = (parent, child) else {
                    return None;
                };
                if outer.has_wide_bounds()
                    && let Some(done) = Self::try_rebased_view_containment(
                        &view_proof,
                        premises,
                        &goal,
                        &containment,
                    )
                {
                    return Some(done);
                }
                let [low, high] = range_observations(parent, lo, hi)?;
                let point = match contract_expression_as_program_expression(target_base) {
                    // A raised single-cell view uses (q + i)[0..1].
                    // Propose the same element theorem as for &q[i].
                    Some(ProgramExpression::Cast { expression, .. })
                        if target_segment.start == ProgramExpression::value(int32(0))
                            && target_segment.end == ProgramExpression::value(int32(1)) =>
                    {
                        match *expression {
                            ProgramExpression::Add(pointer, index) => Some((
                                SyntaxTerm::ProgramExpression(*pointer),
                                SyntaxTerm::ProgramExpression(*index),
                            )),
                            _ => None,
                        }
                    }
                    Some(ProgramExpression::AddressOf(element))
                        if target_segment.start == ProgramExpression::value(int32(0))
                            && target_segment.end == ProgramExpression::value(int32(1)) =>
                    {
                        match *element {
                            ProgramExpression::Index(pointer, index) => Some((
                                SyntaxTerm::ProgramExpression(*pointer),
                                SyntaxTerm::ProgramExpression(*index),
                            )),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                let mut computed = None;
                let (target_base, law, arguments, comparisons) =
                    if let Some((pointer, index)) = &point {
                        // The single-cell descriptor only retains the offset address,
                        // so this decomposition needs the original index operand.
                        let value = view_proof.capture_program_argument(index).ok()?;
                        let (format, word) = value.value().written_machine()?;
                        let at = Operand::observe(word, format, index)?;
                        (
                            pointer,
                            "click::separation::contains_element",
                            vec![base, lo, hi, index],
                            vec![
                                integer_composition::less_equal(&low, &at),
                                integer_composition::relation(&at, Op::LessThan, &high),
                            ],
                        )
                    } else {
                        let [start, end] = range_observations(child, inner_lo, inner_hi)?;
                        if base == target_base
                            && matches!(
                                &target_segment.end,
                                ProgramExpression::Add(..) | ProgramExpression::Subtract(..)
                            )
                        {
                            computed = Self::try_computed_view_bounds(
                                &view_proof,
                                premises,
                                inner.stored_bounds()[1].operand_view(),
                                inner_hi,
                                [&low, &start, &end, &high],
                            );
                        }
                        (
                            target_base,
                            "click::separation::contains_subrange",
                            vec![base, lo, hi, inner_lo, inner_hi],
                            vec![
                                integer_composition::less_equal(&low, &start),
                                integer_composition::less_equal(&start, &end),
                                integer_composition::less_equal(&end, &high),
                            ],
                        )
                    };
                let mut current = view_proof;
                let alias = if base != target_base {
                    let equality = SyntaxProposition::Comparison {
                        left: target_base.clone(),
                        operator: ComparisonOperator::Equal,
                        right: base.clone(),
                    };
                    let address = if point.is_some() {
                        current
                            .capture_program_argument(target_base)
                            .ok()?
                            .value()
                            .pointer()?
                            .address()
                            .clone()
                    } else {
                        inner.base().clone()
                    };
                    let kernel = Proposition::condition_is(
                        StoredConditionTerm::address_equal(&address, outer.base()),
                        true,
                    );
                    let scope = current.driver().open_have_kernel(kernel, equality).ok()?;
                    let (next, fact) = derive(scope)?;
                    current = next;
                    Some(fact)
                } else {
                    None
                };
                let mut bounds = Vec::new();
                if let Some((next, checked)) = computed {
                    current = next;
                    bounds = checked;
                } else {
                    for bound in comparisons {
                        let scope = current
                            .driver()
                            .open_have_kernel(bound.kernel, bound.spelling)
                            .ok()?;
                        let (next, fact) = derive(scope)?;
                        current = next;
                        bounds.push(fact);
                    }
                }
                // The intervening equality and bounds extend the same state.
                let mut scope = current
                    .driver()
                    .open_have_kernel(goal, containment.clone())
                    .ok()?;
                if let Some(alias) = alias {
                    scope = scope.driver().apply_cited_rewrite(&alias).ok()?;
                }
                Self::try_prove_by_theorem(
                    scope,
                    TheoremApplication {
                        name: law.into(),
                        arguments: separation_index_arguments(
                            arguments.into_iter().cloned().collect(),
                        )
                        .into(),
                    },
                    &bounds,
                )
                .ok()?
            })();
            let Some((prepared, containment)) = prepared else {
                continue;
            };
            if let Ok(Some(closed)) = Self::apply_discovered_theorem(
                &prepared,
                restrict_view(parent, child.clone()),
                None,
                &[source, containment],
            ) {
                return Some(closed);
            }
        }
        None
    }

    /// Joins two selected adjacent views on one base into the goal's range:
    /// `viewable_star` names both, `contains_joined_ranges` covers the goal,
    /// and `viewable_restrict` narrows to it. Only the derivation's selected
    /// premises are paired; no ambient view is enumerated.
    fn try_joined_viewability_ranges(
        search_input: &Proof<'a>,
        selected: &[CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_joined_viewability_ranges");
        let goal_spelling = search_input.goal_spelling();
        let SyntaxProposition::Loadable {
            segment: target_segment,
        } = goal_spelling.as_ref()?
        else {
            return None;
        };
        let (base, lo, hi) = target_segment.surface_range()?;
        let ranges = selected
            .iter()
            .filter_map(|source| match &source.spelling {
                SyntaxProposition::Loadable { segment }
                    if segment.state == target_segment.state =>
                {
                    let (source_base, start, end) = segment.surface_range()?;
                    (source_base == base).then_some((source, segment, start, end))
                }
                _ => None,
            })
            .collect::<Vec<_>>();
        // A written endpoint is an untyped literal where a raised one is a
        // typed constant; the same value is the same endpoint.
        let constant = |term: &SyntaxTerm| match term {
            SyntaxTerm::IntegerLiteral(text) => text.parse::<i128>().ok(),
            SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) => {
                value.machine_literal()?.to_i128()
            }
            _ => None,
        };
        let same = |left: &SyntaxTerm, right: &SyntaxTerm| {
            left == right || constant(left).is_some_and(|value| constant(right) == Some(value))
        };
        for &(left_source, left, left_start, mid) in &ranges {
            if !same(left_start, lo) {
                continue;
            }
            for &(right_source, right, right_start, right_end) in &ranges {
                if crate::instrumentation::deadline_exceeded_with_work(1) {
                    return None;
                }
                if !same(right_start, mid) || !same(right_end, hi) {
                    continue;
                }
                let left = ResourceSubject::Memory(left.clone());
                let right = ResourceSubject::Memory(right.clone());
                let joined = ResourceSubject::Star(Box::new(left.clone()), Box::new(right.clone()));
                let child = ResourceSubject::Memory(target_segment.clone());
                let joined_view = SyntaxProposition::ResourceViewable {
                    resource: joined.clone(),
                };
                let containment = SyntaxProposition::Contains {
                    parent: joined.clone(),
                    child: child.clone(),
                };
                let resource = |resource: ResourceSubject| SyntaxTerm::Resource(Box::new(resource));
                let joined_proof = (|| {
                    let Proposition::MemoryLoadable { memory, point, .. } = search_input.goal()?
                    else {
                        return None;
                    };
                    // Resolve all three range descriptors together. Reuse the parent
                    // star for the view and the stored indices for its two bounds.
                    let scope = search_input.driver().open_have(containment.clone()).ok()?;
                    let goal = scope.goal()?.clone();
                    let (parent, target) = containment_ranges(&goal)?;
                    let Resource::Star(pair) = parent else {
                        return None;
                    };
                    let [low, high] = range_observations(target, lo, hi)?;
                    let [_, middle] = range_observations(&pair.0, left_start, mid)?;
                    let kernel = Proposition::ResourceViewable {
                        memory: memory.clone(),
                        point: point.clone(),
                        resource: Box::new(parent.clone()),
                    };
                    let scope = search_input
                        .driver()
                        .open_have_kernel(kernel, joined_view)
                        .ok()?;
                    let (mut current, joined_view) = Self::try_prove_by_theorem(
                        scope,
                        TheoremApplication {
                            name: "click::separation::viewable_star".into(),
                            arguments: vec![resource(left), resource(right)].into(),
                        },
                        &[left_source.clone(), right_source.clone()],
                    )
                    .ok()??;
                    let mut bounds = Vec::new();
                    for (start, end) in [(&low, &middle), (&middle, &high)] {
                        let bound = integer_composition::less_equal(start, end);
                        let scope = current
                            .driver()
                            .open_have_kernel(bound.kernel, bound.spelling)
                            .ok()?;
                        let (next, fact) = scope
                            .driver()
                            .try_deduce_from(selected)?
                            .join_cited()
                            .ok()?;
                        current = next;
                        bounds.push(fact);
                    }
                    let scope = current.driver().open_have_kernel(goal, containment).ok()?;
                    let (current, containment) = Self::try_prove_by_theorem(
                        scope,
                        TheoremApplication {
                            name: "click::separation::contains_joined_ranges".into(),
                            arguments: separation_index_arguments(vec![
                                base.clone(),
                                lo.clone(),
                                mid.clone(),
                                hi.clone(),
                            ])
                            .into(),
                        },
                        &bounds,
                    )
                    .ok()??;
                    Self::apply_discovered_theorem(
                        &current,
                        restrict_view(joined, child),
                        None,
                        &[joined_view, containment],
                    )
                    .ok()?
                })();
                if let Some(closed) = joined_proof.filter(|proof| proof.focused_discharged()) {
                    return Some(closed);
                }
            }
        }
        None
    }

    pub(in crate::surface::proof) fn try_deduce_before_arithmetic(
        search_input: &Proof<'a>,
        cited: &[CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_deduce_before_arithmetic");
        // Try the cited pointer rewrite before preparing other strategies.
        // Reuse the already lowered citations instead of evaluating the
        // pointer expressions again against the whole execution state.
        if cited.iter().any(|fact| {
            matches!(&fact.kernel,
                Proposition::ConditionIs(condition, true) if condition.is_pointer_equality())
        }) && cited.iter().all(|fact| {
            search_input
                .facts()
                .listed_premise_available(&fact.kernel, &[], false)
        }) && let Ok(Some(closed)) = Self::try_pointer_equality_rewrite_using(
            search_input,
            Some(cited),
            &cited.iter().map(|f| f.kernel.clone()).collect::<Vec<_>>(),
        ) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_pointer_translation_using(search_input, cited) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_footprint_observation(search_input, Some(cited)) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_widened_unsigned_sum_using(search_input, cited) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_address_words_using(search_input, cited) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_quotient_shift_using(search_input, Some(cited)) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_conditional_bridge_using(search_input, cited) {
            return Some(closed);
        }
        if let Ok(Some(closed)) = Self::try_machine_bridge_using(search_input, cited) {
            return Some(closed);
        }
        if let Some(proof) =
            Self::try_ordinary_viewability_restriction_closure(search_input, Some(cited))
        {
            return Some(proof);
        }
        let selected = cited;
        if let Some(proof) = Self::try_selected_viewability_containment(
            search_input,
            selected,
            ViewPremises::Selected(selected),
        ) {
            return Some(proof);
        }
        // An overflow guard can raise as a conjunction of exact bounds.
        // Keep it intact for the selected domain theorem in either spelling.
        let arithmetic_guard = search_input.goal().is_some_and(scalar_arithmetic_guard);
        let goal_spelling = search_input.goal_spelling();
        if search_input.has_conjunctive_goal()
            && !matches!(goal_spelling.as_ref(), Some(SyntaxProposition::And(..)))
            && !arithmetic_guard
        {
            let split = (|| {
                let (proof, split, ids) = search_input.split_focused_both().ok()?;
                let marker = proof.conjunction_checkpoint(ids).ok()?;
                let left = crate::surface::proof::ProofSearch::try_deduce(
                    &(proof.focus_branch(ids[0]).ok()?),
                    selected,
                )?;
                let right = crate::surface::proof::ProofSearch::try_deduce(
                    &(left.focus_branch(ids[1]).ok()?),
                    selected,
                )?;
                right.join_focused_both(&marker, split, ids).ok()
            })();
            if split.is_some() {
                return split;
            }
        }
        // A conjunction is proved one conjunct at a time, each as a checked
        // `have` from the same listed premises, and then closed from the
        // conjuncts it added.
        let goal_spelling = search_input.goal_spelling();
        if let (Some(Proposition::And(a, b)), Some(SyntaxProposition::And(left, right))) =
            (search_input.goal(), goal_spelling.as_ref())
            && !arithmetic_guard
        {
            let mut proof = search_input.clone();
            for (kernel, conjunct) in [(a, left), (b, right)] {
                let scope = proof
                    .driver()
                    .open_have_kernel(kernel.as_ref().clone(), conjunct.as_ref().clone())
                    .ok()?;
                proof = (scope).driver().try_deduce_from(selected)?.join().ok()?;
            }
            return proof
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok()
                .filter(Proof::is_complete);
        }
        // A named restricted premise may be a leaf of one exact available
        // conjunction (commonly after `unfold(predicate)`). Materialize that
        // leaf through an explicit `have`/`close()` proof before
        // asking the restricted planner to use it. The returned descendant
        // therefore owns both the semantic fact and the Surface evidence;
        // expansion does not need to reconstruct and check a certificate to
        // justify the premise later.
        let mut proof = search_input.clone();
        // The scoped citation already contains the resolved proposition.
        // Materialization adds facts, without changing the binding environment.
        let citations = cited;
        for premise in citations {
            let kernel = premise.kernel.clone();
            proof = proof.materialize_selected_resource_separation(&kernel)?;
            if !proof.facts().contains_top_level(&kernel)
                && !normalizes_context_free(&kernel)
                && proof.facts().contains_proper_conjunct(&kernel)
            {
                proof = Self::publish_selected_fact(&proof, premise).ok()?;
                if proof.is_complete() {
                    return Some(proof);
                }
            }
        }
        let goal = proof.goal()?;
        if (matches!(goal, Proposition::ConditionIs(field, _) if field.operand_view().float_predicate().is_some())
            || crate::kernel::proof::fact_reasoning::is_quotient_remainder_order(goal))
            && Self::known_bridge_using(&proof, cited).ok() == Some(true)
        {
            return proof
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok()
                .filter(Proof::is_complete);
        }
        let premise_pairs = citations
            .iter()
            .map(|premise| {
                let surface = &premise.spelling;
                let kernel = premise.kernel.clone();
                // A listed premise that lowers to a context-free truth needs
                // no ambient fact authority. Retaining it lets the restricted
                // derivation erase reflexive field equalities after the
                // outcome state has evaluated their loads. Resource
                // separation may instead be supplied by the compact
                // composition authority, so use the same checked availability
                // query without publishing unrelated member pairs.
                (proof.facts().available_across_effects(&kernel, &[])
                    || normalizes_context_free(&kernel))
                .then_some((kernel, surface.clone()))
            })
            .collect::<Option<Vec<_>>>()?;
        if crate::surface::planning::solve::computes_with_known(goal) {
            return proof
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok()
                .filter(|closed| closed.is_complete() || closed.focused_discharged());
        }
        if let Ok(Some(closed)) = Self::try_interval_exclusion_using(&proof, &premise_pairs) {
            return Some(closed);
        }
        // A listed equality under a definedness guard the list does not
        // state: prove the guard from the other listed premises, extract the
        // consequent, and continue from the list with the consequent in the
        // implication's place.
        if let Some(closed) =
            crate::surface::proof::ProofSearch::try_restricted_guarded_consequent(&proof, citations)
        {
            return Some(closed);
        }
        // A listed implication and its listed antecedent justify extracting
        // the consequent. Keep this route explicitly tied to `using`, rather
        // than allowing an unrelated ambient implication to discharge it.
        for implication in citations {
            let Proposition::Implies(antecedent, consequent) = &implication.kernel else {
                continue;
            };
            if consequent.as_ref() != goal {
                continue;
            }
            let Some(selected) = citations
                .iter()
                .find(|fact| &fact.kernel == antecedent.as_ref())
            else {
                continue;
            };
            if let Ok(applied) = proof
                .driver()
                .apply_cited_fact(implication, Some(std::slice::from_ref(selected)))
            {
                if applied.is_complete() {
                    return Some(applied);
                }
                if let Ok(closed) = applied.driver().apply_step(ProofStep::CloseByFact)
                    && closed.is_complete()
                {
                    return Some(closed);
                }
            }
        }
        let restricted = premise_pairs
            .iter()
            .map(|(kernel, _)| kernel.clone())
            .collect::<Vec<_>>();
        // Signed-order and definedness rules have checked named theorem
        // certificates. Try those before allocating speculative normalization
        // contexts, including for predecessor and negated-bound rules without
        // an explicit `+ 1`.
        let signed_order = signed_nonstrict_parts(goal)
            .or_else(|| signed_strict_parts(goal))
            .is_some();
        let try_typed_derivation = || {
            let SolveEvidence::Derivation(derivation) =
                plan_solve_certificate(goal, &assumptions_from_propositions(&restricted))?
            else {
                return None;
            };
            crate::surface::proof::ProofSearch::check_typed_atomic_solve_candidate(
                &(proof),
                goal,
                &derivation,
                &premise_pairs,
            )
        };
        let arithmetic_domain = signed_definedness_operands(goal).is_some()
            || crate::kernel::machine_integer::definedness::ordinary_arithmetic_guard_view(goal)
                .is_some();
        let typed_first = signed_order || arithmetic_domain;
        if let Some(tactics) = plan_explicit_predecessor_upper_bound(goal, &premise_pairs)
            .or_else(|| plan_explicit_le_and_not_lt_implies_eq(goal, &premise_pairs))
            && matches!(tactics.first(), Some(ProofTactic::PlannedStep(_)))
            && let Ok(Some(closed)) = proof.driver().try_generated_linear_script(&tactics)
            && closed.focused_discharged()
        {
            return Some(closed);
        }
        // An exact domain theorem already supplies a checked certificate.
        // Avoid reconstructing its two bounds with general interval proofs.
        if arithmetic_domain && let Some(closed) = try_typed_derivation() {
            return Some(closed);
        }
        // Try interval proofs early for scalar word observations. Retained
        // reads and history use their own checked proofs.
        let goal_spelling = proof.goal_spelling();
        let scalar_observation = goal_spelling
            .as_ref()
            .is_some_and(|surface| !signed_intervals::has_retained_read_source(surface))
            && !cited
                .iter()
                .any(|premise| signed_intervals::has_retained_read_source(&premise.spelling))
            && crate::kernel::proof::integer_arithmetic::integer_affine_machine_values(goal)
                .iter()
                .any(|value| value.ty().bits() == 32);
        let interval_first = typed_first || scalar_observation;
        if arithmetic_domain
            && let Ok(Some(closed)) =
                Self::try_restricted_signed_definedness_closure(&proof, &premise_pairs)
        {
            return Some(closed);
        }
        // A selected alias or index equality can expose the actual
        // cited read. Retain those substitutions and the exact closing fact.
        let goal_spelling = proof.goal_spelling();
        if let Some(
            surface @ SyntaxProposition::Comparison {
                operator: ComparisonOperator::Equal,
                ..
            },
        ) = goal_spelling.as_ref()
            && signed_intervals::has_retained_read_source(surface)
            && let Ok(Some(closed)) = Self::try_premise_equality_chain_closure(
                &proof,
                &premise_pairs,
                RewriteClosers::ExactListed(&premise_pairs),
            )
        {
            return Some(closed);
        }
        if crate::kernel::proof::arithmetic_special::checks_signed_addition_bounds(
            goal,
            &restricted,
        ) && let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact)
        {
            return Some(closed);
        }
        if interval_first && let Ok(Some(closed)) = Self::try_signed_interval_using(&proof, cited) {
            return Some(closed);
        }
        if typed_first
            && !arithmetic_domain
            && let Some(closed) = try_typed_derivation()
        {
            return Some(closed);
        }
        if crate::kernel::proof::arithmetic_special::checks_selected_float_bounds(goal, &restricted)
        {
            if let [(source, surface)] = premise_pairs.as_slice()
                && let Ok(Some(closed)) = Self::try_float_bound_link(&proof, source, goal, surface)
            {
                return Some(closed);
            }
            if let Ok(Some(closed)) =
                Self::try_selected_float_interval(&proof, goal, &restricted, citations)
            {
                return Some(closed);
            }
            if crate::kernel::proof::arithmetic_special::float_finite_interval(goal).is_some()
                && let Ok(Some(closed)) = Self::try_float_finite_interval(&proof, goal, citations)
            {
                return Some(closed);
            }
        }
        if crate::kernel::proof::arithmetic_special::checks_signed_product_guards(goal, &restricted)
            && let Ok(closed) = proof.driver().apply_step(ProofStep::CloseByFact)
        {
            return Some(closed);
        }
        // With no cited conditions the local Integer laws still apply,
        // including distribution of a product over sums.
        let unconditional = cited.is_empty() && goal.written_integer_comparison().is_some();
        if unconditional
            || crate::kernel::proof::fact_reasoning::is_single_normalization_condition(goal)
            || !crate::kernel::proof::term_rewrite::TermRewrite::conditional_guards(goal).is_empty()
        {
            let conditions = premise_pairs
                .iter()
                .filter(|&(kernel, _surface)| !condition_polarity_forms(kernel).is_empty())
                .map(|(_kernel, surface)| surface.clone())
                .collect::<Vec<_>>();
            let condition_kernels = premise_pairs
                .iter()
                .filter(|(kernel, _)| !condition_polarity_forms(kernel).is_empty())
                .map(|(kernel, _)| kernel.clone())
                .collect::<Vec<_>>();
            // Use the selected-context reduction only to choose a checked strategy.
            if unconditional
                || !conditions.is_empty()
                    && crate::kernel::proof::fact_reasoning::normalize_using_conditions(
                        goal,
                        &condition_kernels,
                        &crate::kernel::proof::PureFactStore::from_ordered(&restricted),
                    )
                    .is_ok()
            {
                // Only a successful selected discovery hint gives an Integer
                // observation this extra typed route. A failed goal must keep
                // its original bounded search and diagnostic behavior.
                if !unconditional
                    && !interval_first
                    && let Ok(Some(closed)) = Self::try_signed_interval_using(&proof, cited)
                {
                    return Some(closed);
                }
                let conditions = premise_pairs
                    .iter()
                    .filter(|&(kernel, _surface)| !condition_polarity_forms(kernel).is_empty())
                    .map(|(kernel, surface)| CitedPremise {
                        kernel: kernel.clone(),
                        spelling: surface.clone(),
                    })
                    .collect::<Vec<_>>();
                if let Ok(Some(closed)) = Self::try_local_checked_closure(&proof, Some(conditions))
                    && closed.is_complete()
                {
                    return Some(closed);
                }
            }
        }
        if let Ok(Some(closed)) = Self::try_integer_composition_using(&proof, cited) {
            return Some(closed);
        }
        // A definedness goal is left to the typed candidates and the
        // `int32_defined` / `int64_defined` closer below, so an
        // operand-specific theorem application keeps its priority.
        let goal_spelling = proof.goal_spelling();
        if let Some(surface_goal) = goal_spelling.as_ref()
            && !arithmetic_domain
            && let Some(plan) = plan_arithmetic(ArithmeticEngine::Special, goal, &restricted)
                .and_then(ArithmeticPlan::special)
        {
            let certificate = special_plan_to_surface(&plan, &premise_pairs, surface_goal);
            let signed_width = certificate.nodes.iter().find_map(|n| {
                if let SpecialArithmeticNode::SignedDefined { width, .. } = n {
                    Some(*width)
                } else {
                    None
                }
            });
            if let Some(width) = signed_width {
                if let Ok(Some(closed)) =
                    Self::try_signed_definedness_bounds(&proof, width, citations.to_vec())
                {
                    return Some(closed);
                }
            } else {
                if let Ok(Some(closed)) = Self::apply_specialized_composition(&proof, &certificate)
                    && closed.is_complete()
                {
                    return Some(closed);
                }
            }
        }
        // The selected context has not changed, so the ordinary derivation
        // slot need not repeat the early attempt.
        let typed = if typed_first {
            None
        } else {
            try_typed_derivation()
        };
        typed
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_premise_equality_chain_closure(
                    &(proof),
                    &premise_pairs,
                    RewriteClosers::Listed(&premise_pairs),
                )
                .ok()
                .flatten()
            })
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_outcome_anchored_order_transitivity(
                    &(proof),
                    &premise_pairs,
                )
            })
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_outcome_anchored_increment_order(
                    &(proof),
                    &premise_pairs,
                )
            })
            // An exact selected premise or context-free normalization may
            // close directly. An arbitrary ambient `close()` must remain
            // invisible through this explicitly restricted boundary.
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_typed_atomic_solve_from_selected_premises(
                    &(proof),
                    &premise_pairs,
                )
            })
            // An `int32` or `int64` definedness goal: the listed premises that
            // bound an operand by a constant, checked by the `int32_defined` /
            // `int64_defined` rule. It runs after the operand-specific `int32`
            // theorem applications above, which keep their checked form.
            .or_else(|| {
                crate::surface::proof::ProofSearch::try_restricted_signed_definedness_closure(
                    &(proof),
                    &premise_pairs,
                )
                .ok()
                .flatten()
            })
    }

    pub(in crate::surface::proof) fn try_selected_pointer_inequality_rewrite(
        search_input: &Proof<'a>,
        goal: &Proposition,
        premises: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_selected_pointer_inequality_rewrite");
        if !matches!(&goal, condition_source_0 @ Proposition::ConditionIs(_, false) if condition_source_0.written_address_equality().is_some())
        {
            return None;
        }
        for (kernel, source) in premises {
            if !matches!(&kernel, condition_source_0 @ Proposition::ConditionIs(_, true) if condition_source_0.written_address_equality().is_some())
            {
                continue;
            }
            // Dropping a point selector can change the equality. Keep
            // the selected reads in both orientations.
            let cited = CitedPremise {
                kernel: kernel.clone(),
                spelling: source.clone(),
            };
            let reversed = cited.reversed_equality();
            for oriented in std::iter::once(&cited).chain(reversed.as_ref()) {
                let Ok(rewritten) = search_input.driver().apply_cited_rewrite(oriented) else {
                    continue;
                };
                if let Ok(Some(closed)) = Self::try_direct_logical_closure(&rewritten) {
                    return Some(closed);
                }
            }
        }
        None
    }

    fn try_local_viewability_preservation(
        search_input: &Proof<'a>,
        goal: &Proposition,
        selected: &[CitedPremise],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_local_viewability_preservation");
        let Proposition::MemoryLoadable {
            memory,
            base,
            bytes,
            wide,
            ..
        } = goal
        else {
            return None;
        };
        let goal_spelling = search_input.goal_spelling();
        let surface_goal @ SyntaxProposition::Loadable { segment } = goal_spelling.as_ref()? else {
            return None;
        };
        if segment.state != ContractSegmentState::Current {
            return None;
        }
        let view = search_input.premise_fixed_state_view()?;
        let records = view.fixed_state.recorded_states;
        let mut next_memory = crate::kernel::intern_memory_ref(memory);
        let mut regions = Vec::new();
        for (selector, _) in records.recent(24) {
            let ProgramPointSelector::ProgramPoint(ProgramPointRef {
                region: region @ CodeRegionRef::Region(_),
                kind: ProgramPointKind::Exit,
            }) = selector
            else {
                continue;
            };
            let Ok(Resource::Footprint(footprint)) = records.footprint(region) else {
                continue;
            };
            let before = crate::kernel::intern_memory_ref(&footprint.before);
            let reaches_next = crate::kernel::intern_memory_ref(&footprint.after) == next_memory
                || (regions.is_empty()
                    && footprint.viewability_survives_return_cleanup(memory, base));
            if !footprint.preserves_separate_viewability || before == next_memory || !reaches_next {
                continue;
            }
            regions.push((region.clone(), footprint.clone()));
            let entry = Proposition::memory_loadable(
                &footprint.before,
                footprint.before_point.path_link().clone(),
                base.clone(),
                bytes.clone(),
                *wide,
            );
            if !selected.iter().any(|fact| fact.kernel == entry) {
                next_memory = before;
                continue;
            }

            // The selected view holds at the oldest endpoint. Replay one
            // explicitly separated transition at a time towards the goal.
            let mut current = search_input.clone();
            // The view records a byte span. Its separate resource also
            // needs the source element type and the retained endpoints.
            // Project those once at the current point for the entire path.
            let kept = CitedResource::capture(
                search_input,
                view,
                ResourceSubject::Memory(segment.clone()),
            )
            .ok()?;
            for (index, (region, effect)) in regions.iter().enumerate().rev() {
                let separation = kept.separate_from(region, effect);
                (current, _) = current.driver().have_by_fact(separation).ok()?;
                if index == 0 {
                    return current.driver().apply_step(ProofStep::CloseByFact).ok();
                }
                let at_exit = CitedPremise {
                    kernel: Proposition::memory_loadable(
                        &effect.after,
                        effect.after_point.path_link().clone(),
                        base.clone(),
                        bytes.clone(),
                        *wide,
                    ),
                    spelling: SyntaxProposition::At {
                        selector: ProgramPointSelector::ProgramPoint(ProgramPointRef {
                            region: region.clone(),
                            kind: ProgramPointKind::Exit,
                        }),
                        proposition: Box::new(surface_goal.clone()),
                    },
                };
                (current, _) = current.driver().have_by_fact(at_exit).ok()?;
            }
        }
        None
    }

    pub(in crate::surface::proof) fn check_typed_atomic_solve_candidate(
        search_input: &Proof<'a>,
        goal: &Proposition,
        derivation: &PropositionDerivation,
        premise_pairs: &[(Proposition, SyntaxProposition)],
    ) -> Option<Proof<'a>> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("check_typed_atomic_solve_candidate");
        // Fixed-state obligations can lack a source presentation. Retain a
        // spelled have first; its ordinary child proof has a source goal and
        // follows the same selected-premise path as an authored proof. Skip
        // this detour when the derivation already recorded a direct single-
        // theorem definedness rule, which replays without a surface goal.
        let has_direct_definedness_theorem = derivation
            .int32_increment_below_max_is_defined_premise()
            .is_some()
            || derivation
                .int32_one_plus_below_max_is_defined_premise()
                .is_some()
            || derivation
                .int32_nonnegative_add_within_max_premises()
                .is_some();
        let goal_spelling = search_input.goal_spelling();
        if goal_spelling.as_ref().is_none()
            && !has_direct_definedness_theorem
            && crate::kernel::proof::arithmetic_special::signed_definedness_query(goal).is_some()
            && let Some(spelled) = spell_signed_goal(goal, premise_pairs)
        {
            let scope = search_input
                .driver()
                .open_have_kernel(goal.clone(), spelled)
                .ok()?;
            // Opening a have no longer guarantees a spellable goal. Without
            // one, deduce would select this same detour indefinitely.
            scope.body().goal_spelling()?;
            let selected = premise_pairs
                .iter()
                .map(CitedPremise::from_pair)
                .collect::<Vec<_>>();
            let closed = scope.driver().try_deduce_from(&selected)?;
            return closed
                .join()
                .ok()?
                .driver()
                .apply_step(ProofStep::CloseByFact)
                .ok();
        }
        // A direct loadability derivation already selected its source range.
        // Expand that selection through ordinary observation, preservation,
        // or containment.
        if matches!(goal, Proposition::MemoryLoadable { .. }) {
            let sources = premise_pairs
                .iter()
                .map(CitedPremise::from_pair)
                .collect::<Vec<_>>();
            if let Some(proof) =
                Self::try_ordinary_viewability_restriction_closure(search_input, Some(&sources))
                    .or_else(|| {
                        Self::try_local_viewability_preservation(search_input, goal, &sources)
                    })
                    .or_else(|| {
                        Self::try_selected_viewability_containment(
                            search_input,
                            &sources,
                            ViewPremises::Selected(&sources),
                        )
                    })
                    .or_else(|| Self::try_joined_viewability_ranges(search_input, &sources))
            {
                return Some(proof);
            }
        }
        let tactics = recorded_signed_order_pairs(derivation, premise_pairs)
            .and_then(|ordered| plan_recorded_signed_order_path(goal, &ordered))
            .or_else(|| {
                let ordered = recorded_wide_order_pairs(derivation, premise_pairs)?;
                plan_recorded_wide_order_path(&ordered)
            })
            .or_else(|| plan_recorded_bitvector_equality_path(goal, derivation, premise_pairs))
            .or_else(|| {
                if !derivation.is_int32_pinned_constant_equality() {
                    return None;
                }
                let kernels = premise_pairs
                    .iter()
                    .map(|(premise, _)| premise.clone())
                    .collect::<Vec<_>>();
                plan_arithmetic(ArithmeticEngine::SignedInt32, goal, &kernels)
                    .and_then(ArithmeticPlan::signed_int32)?;
                Some(vec![ProofTactic::ArithmeticUsing(
                    premise_pairs.iter().map(|(_, p)| p.clone()).collect(),
                )])
            })
            .or_else(|| plan_recorded_pointer_alignment(goal, derivation, premise_pairs))
            .or_else(|| plan_recorded_pointer_word(goal, derivation, premise_pairs))
            .or_else(|| {
                let recorded =
                    recorded_load_address_congruence_path_pairs(derivation, premise_pairs)?;
                plan_recorded_load_address_congruence(goal, derivation, &recorded)
            })
            .or_else(|| plan_pointer_advanced_load_equality(goal, premise_pairs))
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation.int32_increment_upper_bound_step()?.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_upper_bound(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_increment_constant_upper_bound_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_constant_upper_bound(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_increment_strictly_increases_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_strictly_increases(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_one_plus_strictly_increases_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_one_plus_strictly_increases(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation.int32_increment_below_max_is_defined_premise()?],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_below_max_is_defined(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation.int32_one_plus_below_max_is_defined_premise()?],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_one_plus_below_max_is_defined(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_nonnegative_add_within_max_premises()?;
                let recorded = recorded_premise_pairs([first, second], premise_pairs, false)?;
                // Applying the theorem publishes its conclusion. Keep the
                // checked closer that uses that fact to discharge the goal.
                plan_explicit_nonnegative_add_within_max_is_defined(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) =
                    derivation.int32_nonnegative_subtract_within_value_premises()?;
                let recorded = recorded_premise_pairs([first, second], premise_pairs, false)?;
                plan_explicit_nonnegative_subtract_within_value_is_defined(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_increment_lower_bound_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_lower_bound(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) =
                    derivation.int32_increment_greater_equal_lower_bound_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_lower_bound(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) =
                    derivation.int32_increment_strict_greater_lower_bound_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_strict_greater_lower_bound(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) =
                    derivation.int32_increment_strict_greater_from_strict_lower_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_strict_greater_from_strict_lower(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_increment_preserves_order_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_increment_preserves_order(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_positive_predecessor_is_nonnegative_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_positive_predecessor_is_nonnegative(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_positive_predecessor_strictly_decreases_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_positive_predecessor_strictly_decreases(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) =
                    derivation.int32_nonnegative_predecessor_upper_bound_steps()?;
                let recorded = recorded_premise_pairs(
                    [first.premise(), second.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_predecessor_upper_bound(goal, &recorded)
            })
            .or_else(|| {
                let recorded =
                    recorded_int32_equal_one_predecessor_is_zero_pairs(derivation, premise_pairs)?;
                plan_recorded_int32_equal_one_predecessor_is_zero(goal, derivation, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_int32_equal_one_predecessor_is_nonnegative_pairs(
                    derivation,
                    premise_pairs,
                )
                .or_else(|| {
                    recorded_int32_equal_one_predecessor_strictly_decreases_pairs(
                        derivation,
                        premise_pairs,
                    )
                })?;
                plan_recorded_int32_equal_one_predecessor(goal, derivation, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_int32_one_le_predecessor_is_nonnegative_pairs(
                    derivation,
                    premise_pairs,
                )
                .or_else(|| {
                    recorded_int32_one_le_predecessor_strictly_decreases_pairs(
                        derivation,
                        premise_pairs,
                    )
                })?;
                plan_explicit_one_le_predecessor(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_le_and_not_lt_implies_equality_premises()?;
                let recorded = recorded_premise_pairs([first, second], premise_pairs, true)?;
                plan_explicit_le_and_not_lt_implies_eq(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_ge_and_not_gt_implies_equality_premises()?;
                let recorded = recorded_premise_pairs([first, second], premise_pairs, true)?;
                plan_explicit_ge_and_not_gt_implies_eq(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation.int32_positive_is_nonnegative_step()?.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_positive_is_nonnegative(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation.int32_successor_le_implies_lt_step()?.premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_successor_le_implies_lt(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_constant_lower_bound_weakening_step()?
                        .premise()],
                    premise_pairs,
                    false,
                )?;
                plan_explicit_le_transitive_constant_lower(goal, &recorded)
            })
            .or_else(|| {
                let recorded = recorded_premise_pairs(
                    [derivation
                        .int32_negated_strict_successor_bound_step()?
                        .premise()],
                    premise_pairs,
                    true,
                )?;
                plan_explicit_negated_strict_successor_bound(goal, &recorded)
            })
            .or_else(|| {
                let (first, second) = derivation.int32_le_and_neq_implies_strict_premises()?;
                let recorded = recorded_premise_pairs([first, second], premise_pairs, true)?;
                plan_explicit_le_and_neq_implies_lt(goal, &recorded)
            })
            .or_else(|| {
                let kernels = premise_pairs
                    .iter()
                    .map(|(premise, _)| premise.clone())
                    .collect::<Vec<_>>();
                crate::surface::checking::arithmetic_plans(goal, &kernels, true).next()?;
                Some(vec![ProofTactic::ArithmeticUsing(
                    premise_pairs.iter().map(|(_, p)| p.clone()).collect(),
                )])
            });
        let Some(tactics) = tactics else {
            if matches!(goal, Proposition::MemoryLoadable { .. }) {
                attempt::record_search_note(
                    "solve view certificate planning",
                    "no source certificate plan was produced from the resolved derivation premises",
                );
            }
            return None;
        };
        // An arithmetic tail is a recipe for ordinary composition, not a retained proof step.
        if let Some(ProofTactic::ArithmeticUsing(listed)) = tactics.last() {
            let base = if tactics.len() == 1 {
                search_input.clone()
            } else {
                search_input
                    .driver()
                    .try_generated_linear_script(&tactics[..tactics.len() - 1])
                    .ok()??
            };
            let pairs = listed
                .iter()
                .map(|surface| {
                    premise_pairs
                        .iter()
                        .find(|(_, written)| written == surface)
                        .cloned()
                })
                .collect::<Option<Vec<_>>>()?;
            let goal_spelling = base.goal_spelling();
            let Some(surface_goal) = goal_spelling.as_ref() else {
                let current = base.goal()?;
                let spelled = spell_signed_goal(current, &pairs)?;
                let scope = base
                    .driver()
                    .open_have_kernel(current.clone(), spelled)
                    .ok()?;
                scope.body().goal_spelling()?;
                let selected = pairs
                    .iter()
                    .map(CitedPremise::from_pair)
                    .collect::<Vec<_>>();
                let closed = scope.driver().try_deduce_from(&selected)?;
                return closed
                    .join()
                    .ok()?
                    .driver()
                    .apply_step(ProofStep::CloseByFact)
                    .ok();
            };
            let kernels = pairs.iter().map(|(p, _)| p.clone()).collect::<Vec<_>>();
            for plan in crate::surface::checking::arithmetic_plans(goal, &kernels, true) {
                let candidate = match plan {
                    ArithmeticPlan::IntegerAffine(plan) => {
                        Self::apply_integer_composition(&base, &plan, &pairs, surface_goal, &[])
                            .ok()
                            .flatten()
                    }
                    ArithmeticPlan::SignedInt32(plan) => {
                        Self::apply_signed_interval_composition(&base, &plan, &pairs, surface_goal)
                            .ok()
                            .flatten()
                    }
                    ArithmeticPlan::Special(plan) => {
                        let plan = special_plan_to_surface(&plan, &pairs, surface_goal);
                        Self::apply_specialized_composition(&base, &plan)
                            .ok()
                            .flatten()
                    }
                };
                if candidate.is_some() {
                    return candidate;
                }
            }
            return None;
        }
        // The planner selects only Surface-expressible explicit operations.
        // Apply those through the same recursive Proof driver used by
        // authoritative source scripts; the plan is evidence input, not an
        // independently interpreted semantic certificate.
        let checked = search_input.driver().try_generated_linear_script(&tactics);
        if matches!(goal, Proposition::MemoryLoadable { .. })
            && let Err(error) = &checked
        {
            attempt::record_search_note("solve view certificate checking", error.raw_summary());
        }
        let proof = attempt::candidate_outcome(checked)
            .ok()
            .flatten()
            .flatten()?;
        proof.focused_discharged().then_some(proof)
    }

    /// Applies one statement step, retaining one newly proved non-load
    /// requirement when the checked step reports it as unavailable.  The
    /// requirement is lowered again at this exact frontier and compared by
    /// the shared alpha-aware identity before any proof operation is accepted.
    /// A failed retry returns the original structured error, allowing the
    /// normal smart caller to preserve its diagnostic and planner behavior.
    pub(in crate::surface::proof) fn try_statement_step_with_retries(
        search_input: &Proof<'a>,
        step: ProofStep,
        retried_requirements: &mut std::collections::BTreeSet<PropositionIdentityKey>,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_statement_step_with_retries");
        // Smart execution exposes supported missing source-backed
        // prerequisites before contextual compatibility reasoning can
        // discharge them invisibly. The retained proof retries the same
        // ordinary checked step after publishing its `have`.
        // Use the same checked-step entry point as written `step()` so
        // smart execution retains its fact deltas in the opt-in trace too.
        let initial = search_input.driver().apply_step(step.clone());
        let stepped = crate::surface::proof::ProofSearch::retry_statement_after_refusal(
            search_input,
            step.clone(),
            retried_requirements,
            initial,
        )?;
        crate::surface::proof::ProofSearch::retry_statement_keeping_store_cells(
            search_input,
            step,
            stepped,
        )
    }

    /// A store into an array forgets each cached cell of that array unless a
    /// fact states that the two element indices differ: the store-time check
    /// reads that exact fact and derives nothing. When the statement just run
    /// forgot such a cell, prove the index disequality at the statement's
    /// pre-state by selected-premise arithmetic or the disequality bridge
    /// (`try_index_disequality_closure`), retain it as a `have`, and run the same
    /// statement again, which now keeps the cell. The certificate records the
    /// `have` before the step, so expansion writes it and the expanded proof
    /// searches nothing. A disequality `close()` cannot prove leaves the
    /// statement as it first ran; the later read reports the store.
    pub(in crate::surface::proof) fn retry_statement_keeping_store_cells(
        search_input: &Proof<'a>,
        step: ProofStep,
        stepped: Proof<'a>,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retry_statement_keeping_store_cells");
        let (Some(before), Some(after)) = (search_input.execution(), stepped.execution()) else {
            return Ok(stepped);
        };
        let candidates = crate::kernel::search::store_separation::cells_forgotten_beside_stores(
            before.core.state.memory(),
            after.core.state.memory(),
            MAX_STORE_SEPARATIONS_PER_STATEMENT,
        );
        if candidates.is_empty() {
            return Ok(stepped);
        }
        let mut proof = search_input.clone();
        let mut proved = 0usize;
        // The spelled disequalities the closure did not prove, kept for the
        // report of a later read of the dropped cell. Recorded on this miss
        // path only, from what the search already constructed.
        let mut misses = Vec::new();
        for candidate in &candidates {
            // The disequality is spelled by construction from its two index
            // words, `((m - 1) as int32) != 0`, and stated for the kernel
            // comparison the store reads; the requirement's round trip
            // checks its lowering. A word with no spelling skips the
            // candidate.
            let Some(surface) = search_input.store_index_disequality_surface(candidate) else {
                continue;
            };
            let requirement = UnresolvedRequirement {
                proposition: candidate.indices_differ.clone(),
                context: None,
                introductions: Default::default(),
                call_site: None,
                assertion_condition: None,
                theorem_source: None,
                statement_safety: false,
                surface: Some(crate::surface::RequirementSurface::ToLower(surface)),
            };
            let Some(Some(spelling)) =
                attempt::candidate_outcome(proof.requirement_surface(&requirement, &step))?
            else {
                continue;
            };
            let fact = spelling.surface.clone();
            let Some(have) =
                attempt::candidate_outcome(proof.driver().open_have(spelling.surface))?
            else {
                continue;
            };
            let joined = match have.driver().try_index_disequality_closure()? {
                Some(closed) => attempt::candidate_outcome(closed.join())?,
                None => None,
            };
            let Some(joined) = joined else {
                misses.push((candidate, fact));
                continue;
            };
            proof = joined;
            proved += 1;
        }
        let kept = if proved == 0 {
            stepped
        } else {
            // The statement runs again with proved facts only; it can keep
            // more cells than its first run, never fewer.
            attempt::candidate_outcome(proof.driver().apply_step(step))?.unwrap_or(stepped)
        };
        record_store_separation_misses(search_input, kept, misses)
    }

    /// `close()`'s automatic opening (design/proof-reuse.md R4): a C operation
    /// refused because the resource it reads or writes lies inside a folded
    /// resource is retried once that resource is unfolded, one layer per
    /// refused access. The certificate records each `unfold`, so expansion
    /// writes it out. A refusal the opening does not resolve is reported as
    /// the original refusal.
    pub(in crate::surface::proof) fn retry_statement_after_solve_open(
        search_input: &Proof<'a>,
        step: ProofStep,
        retried_requirements: &mut std::collections::BTreeSet<PropositionIdentityKey>,
        error: ClickError,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retry_statement_after_solve_open");
        let mut proof = search_input.clone();
        let mut refusal = error.clone();
        for _ in 0..MAX_AUTO_OPENINGS_PER_STATEMENT {
            let Some(missing) = refusal.missing_resource() else {
                break;
            };
            let Some(opened) = Self::try_open_for_missing_resource(&proof, missing)? else {
                break;
            };
            proof = opened;
            match proof.driver().apply_step(step.clone()) {
                Ok(stepped) => return Ok(stepped),
                Err(next) if next.missing_resource().is_some() => refusal = next,
                Err(next) => {
                    return crate::surface::proof::ProofSearch::retry_statement_after_refusal(
                        &(proof),
                        step,
                        retried_requirements,
                        Err(next),
                    )
                    .map_err(|_| error);
                }
            }
        }
        Err(error)
    }

    pub(in crate::surface::proof) fn retry_statement_after_refusal(
        search_input: &Proof<'a>,
        step: ProofStep,
        retried_requirements: &mut std::collections::BTreeSet<PropositionIdentityKey>,
        initial: Result<Proof<'a>, ClickError>,
    ) -> Result<Proof<'a>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("retry_statement_after_refusal");
        match initial {
            Ok(proof) => Ok(proof),
            Err(error) if error.missing_resource().is_some() => {
                crate::surface::proof::ProofSearch::retry_statement_after_solve_open(
                    search_input,
                    step,
                    retried_requirements,
                    error,
                )
            }
            Err(error) => {
                let Some(mut requirement) = error.unresolved_requirement().cloned() else {
                    return Err(error);
                };
                // A float predicate has no key. Its one attempt ends below: a
                // second requirement without a key is not retried.
                let fresh = match proposition_identity_key(&requirement.proposition) {
                    Some(identity) => retried_requirements.insert(identity),
                    None => requirement.statement_safety,
                };
                if !fresh {
                    return Err(error);
                }
                let mut proof = search_input.clone();
                let mut error = error;
                loop {
                    let Some(spelling) = proof.requirement_surface(&requirement, &step)? else {
                        check_verification_deadline()?;
                        return Err(if requirement.statement_safety {
                            error.with_safety_preparation_error(
                                "Click could not raise the generated statement safety obligation",
                            )
                        } else {
                            error
                        });
                    };
                    let have = match proof.driver().open_have(spelling.surface) {
                        Ok(have) => have,
                        Err(cause)
                            if cause.kind() != crate::surface::ClickErrorKind::Proof
                                || crate::instrumentation::exceeded_verification_limit_context(
                                )
                                .is_some() =>
                        {
                            return Err(cause);
                        }
                        Err(cause) => {
                            check_verification_deadline()?;
                            return Err(if requirement.statement_safety {
                                error.with_safety_preparation_error(&format!("Click could not open the generated statement safety obligation: {}", cause.raw_summary()))
                            } else {
                                error
                            });
                        }
                    };
                    let closed = have.driver().try_solve_closure()?;
                    let Some(closed) = closed else {
                        return Err(error.with_proof_refusal(
                            crate::surface::ProofRefusal::ImplicitStatementSearch,
                        ));
                    };
                    // `join` publishes the checked proposition into the exact
                    // enclosing frontier.  Reapply the original step value so a
                    // future StepContract follows precisely the same contract
                    // selection and certificate lineage as the refused step.
                    proof = closed.join()?;
                    match proof.driver().apply_step(step.clone()) {
                        Ok(next) => return Ok(next),
                        Err(next_error) => {
                            let Some(next_requirement) =
                                next_error.unresolved_requirement().cloned()
                            else {
                                return Err(next_error);
                            };
                            let Some(next_identity) =
                                proposition_identity_key(&next_requirement.proposition)
                            else {
                                return Err(next_error);
                            };
                            if !retried_requirements.insert(next_identity) {
                                return Err(next_error);
                            }
                            requirement = next_requirement;
                            error = next_error;
                            // The next loop iteration uses the newly returned
                            // requirement, but still the same exact step.
                            continue;
                        }
                    }
                }
            }
        }
    }

    /// Tries one bare `step()` in the whole proof context. There is no premise
    /// selection: the checked step either advances the frontier or reports why
    /// the statement cannot run here. An undecided C `if` is left to the
    /// structural branch driver.
    #[cfg(test)]
    pub(in crate::surface::proof) fn try_statement_step(
        search_input: &Proof<'a>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_statement_step");
        crate::surface::proof::ProofSearch::try_statement_step_with_apply(search_input, |proof| {
            proof.driver().apply_step(ProofStep::Step)
        })
    }

    pub(in crate::surface::proof) fn try_smart_statement_step(
        search_input: &Proof<'a>,
        step: ProofStep,
        retried_requirements: &mut std::collections::BTreeSet<PropositionIdentityKey>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_smart_statement_step");
        crate::surface::proof::ProofSearch::try_statement_step_with_apply(search_input, |proof| {
            crate::surface::proof::ProofSearch::try_statement_step_with_retries(
                proof,
                step.clone(),
                retried_requirements,
            )
        })
    }

    pub(in crate::surface::proof) fn try_statement_step_with_apply(
        search_input: &Proof<'a>,
        mut apply: impl FnMut(&Proof<'a>) -> Result<Proof<'a>, ClickError>,
    ) -> Result<Option<Proof<'a>>, ClickError> {
        #[cfg(test)]
        crate::kernel::search::record_discovery("try_statement_step_with_apply");
        let ProofContext::Execution(context) = search_input.context.as_ref() else {
            return Ok(None);
        };
        let Some(execution) = search_input.execution() else {
            return Err(search_input.step_error("execution-frontier proof lost its semantic state"));
        };
        // Structural frontiers belong to the branch and loop operations.
        let (_, _, statement, _) = next_top_level_statement_from_frontier_position(
            execution.view(),
            &execution.core.state,
            context.function,
            context.arguments,
            context.claim_label.printed(),
            context.tactic_index,
            "smart step selection",
        )?;
        if matches!(
            statement,
            ProgramStatement::If { .. } | ProgramStatement::Switch { .. }
        ) {
            // A C `if` the context decides is one step into that arm; one it
            // cannot decide is a fork for the driver's branch handling. A
            // symbolic switch likewise belongs to the bounded planner, which
            // materializes its case split before applying one switch theorem
            // per path.
            return match apply(search_input) {
                Ok(proof) => Ok(Some(proof)),
                Err(error) => {
                    if source_backed_refusal(&error, execution.core.state.memory())? {
                        Err(error)
                    } else {
                        check_verification_deadline()?;
                        Ok(None)
                    }
                }
            };
        }
        // A caught throwing call is a proof-object split frontier, not a
        // linear step failure. Let the focused execution driver publish the
        // returned/threw siblings so the eventual certificate is explicit.
        if search_input.is_at_call_outcomes_frontier()? {
            return Ok(None);
        }
        // The statement runs in the whole proof context; nothing can supply
        // more than the step already sees, so its failure is the answer,
        // with the step's diagnostic. The exception is a statement whose
        // successors are path cases: a case split on their facts supplies
        // each case's facts, and that split belongs to the planner.
        match apply(search_input) {
            Ok(proof) => Ok(Some(proof)),
            Err(error) if error.is_path_case_split() || error.requires_call_outcomes() => {
                check_verification_deadline()?;
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }
}

/// Retains each store-search miss on the statement's successor, so a
/// refusal that later reads the dropped cell can name the statement and
/// the fact that keeps it. Presentation only: the checked state and its
/// certificate are unchanged.
fn record_store_separation_misses<'a>(
    search_input: &Proof<'a>,
    stepped: Proof<'a>,
    misses: Vec<(
        &crate::kernel::search::store_separation::ForgottenStoreCell,
        SyntaxProposition,
    )>,
) -> Result<Proof<'a>, ClickError> {
    if misses.is_empty() {
        return Ok(stepped);
    }
    let Some(region) = search_input.current_statement_index()? else {
        return Ok(stepped);
    };
    let statement = crate::surface::diagnostics::describe_statement_region(region);
    let cells = match search_input.execution() {
        Some(before) => misses
            .iter()
            .map(|(candidate, _)| {
                crate::surface::diagnostics::describe_source_cell_at_state(
                    &candidate.cell,
                    &before.core.state,
                )
            })
            .collect(),
        None => vec![None; misses.len()],
    };
    let fallback = stepped.clone();
    Ok(stepped
        .edit_execution_presentation(|presentation| {
            for ((candidate, fact), cell_text) in misses.into_iter().zip(cells) {
                if presentation.store_separation_misses.len()
                    >= MAX_RECORDED_STORE_SEPARATION_MISSES
                {
                    break;
                }
                presentation.store_separation_misses.push(
                    crate::surface::proof::proof_object::StoreSeparationMiss {
                        statement: statement.clone(),
                        cell: candidate.cell.clone(),
                        cell_text,
                        store: candidate.store.clone(),
                        fact,
                        indices_differ: candidate.indices_differ.clone(),
                    },
                );
            }
        })
        .map_or(fallback, |(proof, ())| proof))
}

/// `variable <relation> pivot` at `int32`, as specification lowering builds
/// that written comparison.
fn upper_bound_split_fact(
    variable: Variable,
    pivot: &crate::kernel::SharedMachineIntegerTerm,
    relation: crate::kernel::CompareRelation,
    truth: bool,
) -> Proposition {
    Proposition::condition_is(
        crate::kernel::machine_integer::comparison::logical_condition_for_operand_views(
            MachineIntegerType::Int32,
            relation,
            [
                MachineOperandView::Shared(&crate::kernel::KernelTerm::variable(
                    crate::kernel::KernelType::Program(ProgramType::Int32),
                    variable,
                )),
                pivot.operand_view(),
            ],
        ),
        truth,
    )
}

/// Whether `proposition` states that one function application holds:
/// `f(..)`, `at(p, f(..))`, or either `== true`.
fn is_bare_application(proposition: &SyntaxProposition) -> bool {
    fn unanchored(mut term: &SyntaxTerm) -> &SyntaxTerm {
        while let SyntaxTerm::At { expression, .. } = term {
            term = expression;
        }
        term
    }
    fn application(term: &SyntaxTerm) -> bool {
        matches!(unanchored(term), SyntaxTerm::Call { .. })
    }
    fn truth(term: &SyntaxTerm) -> bool {
        let SyntaxTerm::ProgramExpression(ProgramExpression::Value(value)) = unanchored(term)
        else {
            return false;
        };
        match value.value() {
            crate::kernel::ExecutionValue::Native(ProgramValue::Bool(word)) => {
                word.bool_constant_value() == Some(true)
            }
            crate::kernel::ExecutionValue::Shared(term) => {
                matches!(
                    term.node(),
                    crate::kernel::KernelTermNode::BoolLiteral(true)
                )
            }
            _ => false,
        }
    }
    match proposition {
        SyntaxProposition::At { proposition, .. } => is_bare_application(proposition),
        SyntaxProposition::Value(term) => application(term),
        SyntaxProposition::Comparison {
            left,
            operator: ComparisonOperator::Equal,
            right,
        } => (application(left) && truth(right)) || (truth(left) && application(right)),
        _ => false,
    }
}

/// Whether `name` is a struct's value type in the proof's own program.
fn is_struct_value_type(search_input: &Proof<'_>, name: &str) -> bool {
    let functions = match search_input.context.as_ref() {
        ProofContext::Pure(context) => context.spec_definitions.functions,
        ProofContext::FixedState(context) => context.spec_definitions.functions,
        ProofContext::Execution(context) => context.spec_definitions.functions,
    };
    functions
        .algebraic_type_definitions
        .get(name)
        .is_some_and(|definition| definition.struct_value().is_some())
}

/// The fold over `s..n` for each Integer fold over `s..n + 1` in `goal`'s
/// comparisons and arithmetic, the argument of its append law.
fn appended_range_fold_predecessors(goal: &SyntaxProposition, found: &mut Vec<SyntaxTerm>) {
    fn term(value: &SyntaxTerm, found: &mut Vec<SyntaxTerm>) {
        match value {
            SyntaxTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            } => {
                // A computed machine endpoint is raised at the index's
                // type, `(n + 1) as int32`; its `n` already is.
                let successor = match end.as_ref() {
                    SyntaxTerm::CUnary {
                        op: crate::surface::CUnaryOp::Cast(_),
                        operand,
                    } => operand.as_ref(),
                    end => end,
                };
                if let SyntaxTerm::Add(predecessor, one) = successor
                    && matches!(
                        crate::surface::proof::surface_synthesis::unsuffixed_int32_literal(one)
                            .as_ref()
                            .unwrap_or(one),
                        SyntaxTerm::IntegerLiteral(text) if text == "1"
                    )
                {
                    found.push(SyntaxTerm::RangeFold {
                        start: start.clone(),
                        end: predecessor.clone(),
                        initial: initial.clone(),
                        accumulator: accumulator.clone(),
                        item: item.clone(),
                        body: body.clone(),
                    });
                }
            }
            SyntaxTerm::MachineContext(_, inner)
            | SyntaxTerm::IntegerContext(inner)
            | SyntaxTerm::Negate(inner) => term(inner, found),
            SyntaxTerm::Add(left, right)
            | SyntaxTerm::Subtract(left, right)
            | SyntaxTerm::Multiply(left, right) => {
                term(left, found);
                term(right, found);
            }
            _ => {}
        }
    }
    match goal {
        SyntaxProposition::Comparison { left, right, .. } => {
            term(left, found);
            term(right, found);
        }
        SyntaxProposition::And(left, right) => {
            appended_range_fold_predecessors(left, found);
            appended_range_fold_predecessors(right, found);
        }
        _ => {}
    }
}
