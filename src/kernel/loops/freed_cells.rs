//! Pointer cells a loop pass may leave freed.
//!
//! A loop forgets the memory its passes write, so a cell read after the loop,
//! or in the next pass, is an unknown value read at the loop's own step. A
//! pass that ends with the cell holding a pointer into a freed allocation must
//! not make that value usable. The cells are found from what the pass wrote
//! and freed, and filed under the loop's step, which each such read names.

use super::calls_that_free::{CallsThatFree, GivenBlock};
use super::*;
use crate::persistent::PersistentMap;
use std::sync::Arc;

pub(super) const POINTER: i64 = crate::kernel::C_POINTER_BYTE_WIDTH as i64;

/// A pointer cell some pass left freed, as the code after the loop can name
/// it. An address that depends on the pass has no name there.
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel) enum LeftCell {
    /// A cell in a block known where the loop was entered.
    At {
        /// What of its address was known there.
        root: Address,
        /// The bytes from there to the cell, when bounds are known.
        span: Option<(i64, i64)>,
        /// The owned range the cell was in, which is apart from any other.
        within: Option<MemoryRange>,
    },
    /// `offset` bytes from a place that depends on the pass.
    Member { offset: i64 },
    /// Anywhere but in a named object.
    Anywhere,
    /// Any cell at all.
    Any,
}

/// The cells a set names one by one. Every use of a pointer that a loop's
/// memory held compares its cell with each, so a longer set is [`LeftCell::Any`].
const MOST_CELLS: usize = 64;

/// The equalities looked through for the cells that hold one freed pointer.
const MOST_ALIASES: usize = 64;

fn element_is_no_pointer(range: &MemoryRange) -> bool {
    i64::from(range.element_width()) < POINTER
}

/// The pointers in the largest object whose copy is looked through.
const MOST_COPIED: i64 = 1024;

fn displaced(pointer: &Address, bytes: i64) -> Address {
    pointer.with_offset(AddressOffset::add(
        pointer.offset.clone(),
        AddressOffset::constant(bytes),
    ))
}

pub(super) fn bounded(cells: BTreeSet<LeftCell>) -> BTreeSet<LeftCell> {
    if cells.len() > MOST_CELLS {
        BTreeSet::from([LeftCell::Any])
    } else {
        cells
    }
}

/// The parts `offset` adds up, but for its constants: places and indexes.
fn summands(offset: &AddressOffset) -> (Vec<&AddressOffset>, Vec<&AddressOffset>) {
    let (mut places, mut indexes) = (Vec::new(), Vec::new());
    let mut open = vec![offset];
    while let Some(part) = open.pop() {
        crate::instrumentation::record_deterministic_work(1);
        match part.view() {
            OffsetView::Add(left, right) => open.extend([left, right]),
            OffsetView::Constant(_) => {}
            OffsetView::Variable(_) => places.push(part),
            _ => indexes.push(part),
        }
    }
    places.sort();
    indexes.sort();
    (places, indexes)
}

fn constant_part(address: &Address) -> i64 {
    crate::kernel::primitives::offset_stem_and_constant(&address.offset).1
}

fn is_named(cell: &Address) -> bool {
    cell.base.is_local_block() || cell.base.is_global_block()
}

/// Whether `range` holds the pointer cell at `cell`.
fn holds(cell: &Address, range: &MemoryRange, assumptions: &PureFactContext) -> bool {
    assumptions.pointer_access_in_held_range(cell, POINTER as u32, range)
}

/// The range of `constant` and `parts` added up, from the ranges the facts give the indexes.
fn bytes_from(
    constant: i64,
    parts: &[&AddressOffset],
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    parts
        .iter()
        .try_fold((constant, constant), |(low, high), part| {
            let (first, second) = match part.view() {
                OffsetView::Int32Scaled { index, byte_width } => {
                    let (first, second) = index_range(index.operand_view(), assumptions)?;
                    (
                        first.checked_mul(byte_width)?,
                        second.checked_mul(byte_width)?,
                    )
                }
                _ => assumptions.indexed_byte_displacement(part)?,
            };
            Some((
                low.checked_add(first.min(second))?,
                high.checked_add(first.max(second))?,
            ))
        })
}

/// The range of an index. That of a sum or a difference such as `1 - k` is
/// found from its parts.
fn index_range(
    index: crate::kernel::MachineOperandView<'_>,
    assumptions: &PureFactContext,
) -> Option<(i64, i64)> {
    use crate::kernel::assumptions::SignedConstantResolution;
    crate::instrumentation::record_deterministic_work(1);
    if let Some((_, SignedConstantResolution::Known(value))) = assumptions
        .equality_graph
        .scalar_normalization_class_view(index)
    {
        return Some((value, value));
    }
    if let Some(range) = assumptions.indexed_constant_interval_view(index, false) {
        return Some(range);
    }
    let (MachineIntegerType::Int32, op, [left, right]) = index.binary()? else {
        return None;
    };
    let left = index_range(left, assumptions)?;
    let right = index_range(right, assumptions)?;
    let (low, high) = match op {
        MachineBinaryOp::Add => (left.0 + right.0, left.1 + right.1),
        MachineBinaryOp::Subtract => (left.0 - right.1, left.1 - right.0),
        _ => return None,
    };
    // Outside an `int` the machine value is another one.
    (low >= i64::from(i32::MIN) && high <= i64::from(i32::MAX)).then_some((low, high))
}

/// Whether two pointers lie apart at `left` and `right` from one place, the
/// first `by` bytes further, because their indexes are one term plus different
/// constants, as in `a[k]` and `a[k + 1]`. It holds even where an index wraps.
fn shifted_element_apart(left: &AddressOffset, right: &AddressOffset, by: i64) -> bool {
    use crate::kernel::MachineOperandView;
    let shift = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
        let ((left, more), (right, less)) = (index_and_constant(left), index_and_constant(right));
        // An unsigned index is kept as the signed word of the same bits.
        let same_variable = left
            .variable()
            .is_some_and(|variable| right.variable() == Some(variable));
        (same_variable || left.root() == right.root()).then(|| more.wrapping_sub(less))
    };
    match (left.view(), right.view()) {
        (
            OffsetView::Int32Scaled { index, byte_width },
            OffsetView::Int32Scaled {
                index: other,
                byte_width: width,
            },
        ) if byte_width == width => {
            // The indexes differ by some number that is not 0.
            shift(index.operand_view(), other.operand_view()).is_some_and(|by| by as u32 != 0)
                && width.saturating_abs().saturating_sub(by.saturating_abs()) >= POINTER
        }
        (
            OffsetView::Int64Scaled {
                index,
                byte_width,
                unsigned,
            },
            OffsetView::Int64Scaled {
                index: other,
                byte_width: width,
                unsigned: sign,
            },
        ) if (byte_width, unsigned) == (width, sign) => {
            shift(index.operand_view(), other.operand_view()).is_some_and(|shift| {
                let apart = shift.wrapping_mul(width).wrapping_add(by);
                apart.unsigned_abs() >= POINTER as u64
            })
        }
        _ => false,
    }
}

/// `index` without the literals it adds or subtracts, and their sum.
fn index_and_constant(
    mut index: crate::kernel::MachineOperandView<'_>,
) -> (crate::kernel::MachineOperandView<'_>, i64) {
    let mut sum = 0i64;
    while let Some((format, op, [left, right])) = index.binary() {
        crate::instrumentation::record_deterministic_work(1);
        let literal = |term: crate::kernel::MachineOperandView<'_>| {
            let (_, bits) = term.written_literal_bits()?;
            match format.bits() {
                32 => Some(i64::from(bits as u32 as i32)),
                64 => Some(bits as u64 as i64),
                _ => None,
            }
        };
        (index, sum) = match (op, literal(left), literal(right)) {
            (MachineBinaryOp::Add, _, Some(by)) => (left, sum.wrapping_add(by)),
            (MachineBinaryOp::Add, Some(by), _) => (right, sum.wrapping_add(by)),
            (MachineBinaryOp::Subtract, _, Some(by)) => (left, sum.wrapping_sub(by)),
            _ => break,
        };
    }
    (index, sum)
}

impl LeftCell {
    fn of(
        cell: &Address,
        entry: &EnteredAt,
        created: &BTreeSet<AddressBase>,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let is_new = created.contains(&cell.base);
        if is_new && cell.base.is_local_block() {
            return None;
        }
        let (places, indexes) = summands(&cell.offset);
        if is_new
            || !entry.knows_base(&cell.base)
            || !places.iter().all(|place| entry.knows_offset(place))
        {
            return Some(if indexes.is_empty() {
                Self::Member {
                    offset: constant_part(cell),
                }
            } else {
                Self::Anywhere
            });
        }
        let (known, passing): (Vec<_>, Vec<_>) = indexes
            .into_iter()
            .partition(|index| entry.knows_offset(index));
        let sum = |parts: &[&AddressOffset], constant| {
            parts
                .iter()
                .fold(AddressOffset::constant(constant), |sum, part| {
                    AddressOffset::add(sum, (*part).clone())
                })
        };
        let root = sum(&[places, known].concat(), 0);
        let by = sum(&passing, constant_part(cell));
        Some(Self::At {
            root: Address::new(cell.base.clone(), root),
            span: assumptions.indexed_byte_displacement(&by),
            within: state
                .resources()
                .owned_range_holding(cell, assumptions, |cell, range| {
                    holds(cell, range, assumptions)
                })
                .cloned(),
        })
    }

    /// The cells this stands for one by one, or `None` when they are too many
    /// or not known.
    fn each(&self) -> Option<Vec<Address>> {
        let Self::At {
            root,
            span: Some((low, high)),
            ..
        } = self
        else {
            return None;
        };
        let count = high.checked_sub(*low)?.div_euclid(POINTER);
        // Pointer cells are aligned, so they lie whole pointers apart.
        if low != high && (count >= 16 || low.rem_euclid(POINTER) != 0) {
            return None;
        }
        Some(
            (0..=count)
                .map(|at| displaced(root, low + at * POINTER))
                .collect(),
        )
    }

    /// The same cells as an enclosing loop names them.
    fn in_enclosing(
        &self,
        entry: &EnteredAt,
        created: &BTreeSet<AddressBase>,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let Self::At { root, .. } = self else {
            return Some(self.clone());
        };
        Some(match Self::of(root, entry, created, state, assumptions)? {
            Self::At { root, within, .. } => Self::At {
                root,
                span: None,
                within,
            },
            // The place in the element is not known either.
            _ => Self::Anywhere,
        })
    }

    /// Whether the pointer read from `cell` may be the one left here.
    fn may_be(
        &self,
        cell: &Address,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> bool {
        match self {
            Self::At { root, span, within } => {
                let apart_by_offset = || {
                    let (from, to) = match cell.offset_from_base(root) {
                        Some(by) => assumptions.indexed_byte_displacement(&by)?,
                        None => {
                            let by = root.offset_from_base(cell)?;
                            let (low, high) = assumptions.indexed_byte_displacement(&by)?;
                            (high.checked_neg()?, low.checked_neg()?)
                        }
                    };
                    let (low, high) = (*span)?;
                    Some(from >= high.saturating_add(POINTER) || to <= low.saturating_sub(POINTER))
                };
                // The facts place each: `a[k]` and `a[1 - k]` where `k` is 0.
                let apart_by_place = || {
                    let mut indexes = summands(&cell.offset).1;
                    let mut own = summands(&root.offset).1;
                    own.retain(|part| {
                        let shared = indexes.iter().position(|other| other == part);
                        shared.map(|shared| indexes.remove(shared)).is_none()
                    });
                    if let ([index], [own]) = (&*indexes, &*own)
                        && let Some((low, high)) = *span
                        && low == high
                        && shifted_element_apart(
                            index,
                            own,
                            constant_part(cell) - constant_part(root) - low,
                        )
                    {
                        return Some(true);
                    }
                    let (from, to) = bytes_from(constant_part(cell), &indexes, assumptions)?;
                    let (start, end) = bytes_from(constant_part(root), &own, assumptions)?;
                    let (low, high) = (*span)?;
                    Some(
                        from >= end.checked_add(high)?.checked_add(POINTER)?
                            || to <= start.checked_add(low)?.checked_sub(POINTER)?,
                    )
                };
                // Different elements, such as `a[j]` and `a[k]` with `j != k`.
                let apart_by_index = || {
                    span.is_some_and(|(low, high)| low == high) && {
                        let left = displaced(root, span.map_or(0, |(low, _)| low));
                        crate::kernel::reasoning::pointers_directly_distinct_for_store(
                            &left,
                            cell,
                            assumptions,
                        ) && crate::kernel::reasoning::access_byte_overlap(
                            &left,
                            POINTER as u32,
                            cell,
                            POINTER as u32,
                            assumptions,
                        ) == crate::kernel::reasoning::AccessByteOverlap::Separate
                    }
                };
                // Two owned ranges are apart, however they are spelled.
                let apart_by_owner = || {
                    within.as_ref().is_some_and(|range| {
                        state
                            .resources()
                            .proves_owned_range_separate_from_pointer_shallow(
                                range,
                                cell,
                                assumptions,
                                |cell, range| holds(cell, range, assumptions),
                            )
                    })
                };
                root.base == cell.base
                    && summands(&root.offset).0 == summands(&cell.offset).0
                    && apart_by_offset() != Some(true)
                    && apart_by_place() != Some(true)
                    && !apart_by_index()
                    && !apart_by_owner()
            }
            // No pass reaches a named object through a place of its own.
            Self::Member { offset } => {
                !is_named(cell)
                    && (!summands(&cell.offset).1.is_empty()
                        || (constant_part(cell) - offset).abs() < POINTER)
            }
            Self::Anywhere => !is_named(cell),
            Self::Any => true,
        }
    }

    /// Whether every cell `other` stands for is one that `self` does.
    fn covers(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Any, _) => true,
            (_, Self::Any) => false,
            (
                Self::At { root, span, .. },
                Self::At {
                    root: other,
                    span: inner,
                    ..
                },
            ) => {
                root == other
                    && span.is_none_or(|(low, high)| {
                        inner.is_some_and(|(from, to)| low <= from && to <= high)
                    })
            }
            (Self::Member { offset }, Self::At { root, span, .. }) => {
                !is_named(root)
                    && summands(&root.offset).1.is_empty()
                    && *span == Some((*offset, *offset))
            }
            (Self::Member { .. }, _) => self == other,
            (Self::Anywhere, Self::At { root, .. }) => !is_named(root),
            (Self::Anywhere, _) => true,
            (Self::At { .. }, _) => false,
        }
    }
}

/// Where a loop was entered: what tells a place known then, the same in every
/// pass, from one that depends on the pass.
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct EnteredAt {
    depth: u32,
    first_variable: u64,
}

impl EnteredAt {
    pub(super) fn new(entry: &ExecutionState, budget: &ExecutionBudget) -> Self {
        Self {
            depth: entry.program_point().depth().unwrap_or(0),
            first_variable: ExecutionBudget::KERNEL_VARIABLE_BASE + budget.next_kernel_variable(),
        }
    }

    fn knows_variable(&self, variable: Variable) -> bool {
        !(self.first_variable..ExecutionBudget::KERNEL_VARIABLE_CEILING).contains(&variable.0)
            && !crate::kernel::eval::LOAD_VARIABLE_RANGE.contains(&variable.0)
    }

    fn knows_base(&self, base: &AddressBase) -> bool {
        match base {
            AddressBase::Load(load) => {
                load.point().depth().is_none_or(|depth| depth <= self.depth)
                    && self.knows_base(&load.cell().base)
                    && self.knows_offset(&load.cell().offset)
            }
            AddressBase::Symbolic(variable) | AddressBase::ExternalObject(variable) => {
                self.knows_variable(*variable)
            }
            AddressBase::SliceData(_) | AddressBase::PureFunctionApplication(_) => false,
            _ => true,
        }
    }

    fn knows_offset(&self, offset: &AddressOffset) -> bool {
        let (places, indexes) = summands(offset);
        let mut variables = BTreeSet::new();
        for index in indexes {
            crate::kernel::reasoning::collect_pointer_offset_bitvector_variables(
                index,
                &mut variables,
            );
        }
        places.iter().all(|place| {
            matches!(place.view(), OffsetView::Variable(variable) if self.knows_variable(variable))
        }) && variables.iter().all(|variable| self.knows_variable(*variable))
    }
}

/// What a loop's step did to the pointers in the cells it forgot.
#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct CellsAcrossLoop {
    /// Where the loop was entered, when a pointer could be stale there.
    pub(in crate::kernel) entry: Option<ProgramPoint>,
    pub(in crate::kernel) left: Arc<BTreeSet<LeftCell>>,
    /// The cells that every pass that frees a block also wrote: what one holds
    /// after the loop is not what it held at the entry once a block is freed.
    pub(super) rewritten: Arc<BTreeSet<Address>>,
    /// While a pass runs: what it is held to.
    pub(super) expected: Option<Arc<ExpectedCells>>,
}

impl CellsAcrossLoop {
    pub(in crate::kernel) fn either(&self, other: &Arc<Self>) -> Arc<Self> {
        Arc::new(Self {
            entry: self.entry.clone().or_else(|| other.entry.clone()),
            left: Arc::new(bounded(self.left.union(&other.left).cloned().collect())),
            rewritten: Arc::new(
                self.rewritten
                    .intersection(&other.rewritten)
                    .cloned()
                    .collect(),
            ),
            expected: self.expected.clone().or_else(|| other.expected.clone()),
        })
    }
}

/// The value a read of the pointer cell `cell` has at `point`.
pub(in crate::kernel) fn pointer_held_at(point: &ProgramPoint, cell: &Address) -> Option<Address> {
    if let Some(value) = point.seen_memory().memory().known_value(cell) {
        return match value {
            ProgramValue::Pointer(pointer) => Some(pointer.address().clone()),
            _ => None,
        };
    }
    let version = point
        .place_read_version(cell, ProgramType::Void.ptr())
        .unwrap_or_else(|| point.pointer_read_point(cell));
    Some(crate::kernel::Load::at(version, cell).address())
}

/// What a region did to pointer cells.
#[derive(Default)]
struct Touched {
    /// The cells written, or freed through.
    cells: BTreeSet<Address>,
    /// The cells a call may have written, where its contract bounds them.
    by_calls: BTreeSet<Address>,
    /// The cells its own loops left freed that cannot be named one by one.
    inner: BTreeSet<LeftCell>,
    created: BTreeSet<AddressBase>,
}

/// The pointer cells written, or freed through, from `since` to `state`.
fn touched_cells(
    since: &ExecutionState,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<Touched> {
    let recorded = crate::kernel::RecordedWrites::between(since.path_link(), state.path_link())?;
    let mut cells = BTreeSet::new();
    let mut inner = BTreeSet::new();
    for (pointer, extent) in &recorded.accesses {
        // A copy of an object writes each of its pointers.
        let count = extent.bytes().map_or(0, |bytes| i64::from(bytes) / POINTER);
        if count > MOST_COPIED {
            inner.insert(LeftCell::Any);
            continue;
        }
        cells.extend((0..count).map(|at| displaced(pointer, at * POINTER)));
    }
    let mut by_calls = BTreeSet::new();
    let mut listed = true;
    for (range, _) in &recorded.ranges {
        let count = range
            .constant_byte_count()
            .map(|bytes| i64::from(bytes) / POINTER);
        // A clause such as `ensures a[k] == p` names one of many cells by an
        // index, so listing them all does not find it.
        listed &= count.is_some_and(|count| count <= 1) || element_is_no_pointer(range);
        if let Some(count) = count.filter(|count| *count <= MOST_COPIED) {
            let first = range.start_pointer();
            by_calls.extend((0..count).map(|at| displaced(&first, at * POINTER)));
        }
    }
    if !listed {
        for (freed, _) in &recorded.ended {
            match assumptions.few_pointer_aliases(freed.base(), MOST_ALIASES) {
                Some(equal) => by_calls.extend(
                    equal
                        .iter()
                        .filter_map(|equal| Some(equal.as_loaded_value()?.defining_address)),
                ),
                None => {
                    inner.insert(LeftCell::Any);
                }
            }
        }
    }
    for (_, _, across) in since
        .cells_across_loops
        .changed_entries(&state.cells_across_loops)
    {
        for left in across.iter().flat_map(|across| across.left.iter()) {
            crate::instrumentation::record_deterministic_work(1);
            match left.each() {
                Some(named) => cells.extend(named),
                None => {
                    inner.insert(left.clone());
                }
            }
        }
    }
    for (range, _) in &recorded.ended {
        if let Some(read) = range.base().as_loaded_value() {
            cells.insert(read.defining_address);
        }
    }
    Some(Touched {
        cells,
        by_calls,
        inner,
        created: recorded.created,
    })
}

pub(super) fn holds_freed(
    state: &ExecutionState,
    cell: &Address,
    assumptions: &PureFactContext,
) -> bool {
    crate::instrumentation::record_deterministic_work(1);
    // The marks of `LocalsLeftFreed` stand for a local that holds a pointer.
    if let AddressBase::AutomaticLocal { binding, .. } = &cell.base {
        let name = BindingName::Local(binding.clone());
        let holds_pointer = state
            .locals
            .get(&name)
            .is_some_and(|value| value.pointer().is_some());
        // The block may be the same local's in another call.
        if holds_pointer
            && let Some(ProgramValue::Pointer(own)) =
                crate::kernel::eval::recorded_local_address(state, &name)
            && own.address().base == cell.base
        {
            return false;
        }
    }
    // A cell in a freed block is read no more.
    !state
        .memory()
        .lies_in_freed_block(cell, POINTER, assumptions)
        && pointer_held_at(&state.program_point(), cell).is_some_and(|held| {
            crate::kernel::eval::freed_address_use(state, held, assumptions).is_some()
        })
}

/// The cells a pass from `head` to `state` leaves freed.
pub(super) fn cells_left_freed(
    head: &LoopHead,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> BTreeSet<LeftCell> {
    let assumptions = &assumptions.clone();
    if state.has_no_stale_pointers() {
        return BTreeSet::new();
    }
    let Some(touched) = touched_cells(&head.body, state, assumptions) else {
        return BTreeSet::from([LeftCell::Any]);
    };
    let entry = &head.entered_at;
    let written = touched
        .cells
        .union(&touched.by_calls)
        .filter(|cell| holds_freed(state, cell, assumptions))
        .filter_map(|cell| LeftCell::of(cell, entry, &touched.created, state, assumptions));
    let inner = touched
        .inner
        .iter()
        .filter_map(|left| left.in_enclosing(entry, &touched.created, state, assumptions));
    bounded(written.chain(inner).collect())
}

/// The cells a pass from `head` to `state` wrote that are the same in every
/// pass, if it freed a block. `None` when it freed none.
pub(super) fn cells_rewritten(
    head: &LoopHead,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<BTreeSet<Address>> {
    if state.memory().heap_has_no_stale_pointers() {
        return None;
    }
    let entry = &head.entered_at;
    let mut cells =
        touched_cells(&head.body, state, assumptions).map_or_else(BTreeSet::new, |it| it.cells);
    cells.retain(|cell| entry.knows_base(&cell.base) && entry.knows_offset(&cell.offset));
    Some(cells)
}

/// File at `joined` the cells that some exit it stands for holds freed.
/// `named` are those the exits hold different values in, with the name the
/// joined state gives each.
pub(super) fn note_joined_cells(
    head: &LoopHead,
    exits: &[&ExecutionState],
    joined: &mut ExecutionState,
    named: &[(Address, ProgramValue)],
    contexts: &[Option<PureFactContext>],
    assumptions: &PureFactContext,
) {
    let assumptions = &assumptions.clone();
    if exits.iter().all(|exit| exit.has_no_stale_pointers()) {
        return;
    }
    let mut cells = BTreeSet::new();
    let mut by_calls = BTreeSet::new();
    let mut inner = BTreeSet::new();
    let mut created = BTreeSet::new();
    let mut unknown = false;
    for (exit, context) in exits.iter().zip(contexts) {
        match touched_cells(&head.body, exit, context.as_ref().unwrap_or(assumptions)) {
            Some(touched) => {
                cells.extend(touched.cells);
                by_calls.extend(touched.by_calls);
                inner.extend(touched.inner);
                created.extend(touched.created);
            }
            None => unknown |= !exit.has_no_stale_pointers(),
        }
    }
    let some_exit_holds_freed = |cell: &Address| {
        exits
            .iter()
            .zip(contexts)
            .any(|(exit, context)| holds_freed(exit, cell, context.as_ref().unwrap_or(assumptions)))
    };
    for (cell, value) in named {
        if let ProgramValue::Pointer(pointer) = value
            && some_exit_holds_freed(cell)
        {
            joined
                .maybe_freed
                .insert(pointer.address().base.clone(), super::FreedMark::Freed);
        }
    }
    let entry = &head.entered_at;
    let mut left = cells
        .union(&by_calls)
        .filter(|cell| some_exit_holds_freed(cell))
        .filter_map(|cell| LeftCell::of(cell, entry, &created, joined, assumptions))
        .chain(
            inner
                .iter()
                .filter_map(|left| left.in_enclosing(entry, &created, joined, assumptions)),
        )
        .collect::<BTreeSet<_>>();
    if unknown {
        left.insert(LeftCell::Any);
    }
    let left = bounded(left);
    if let Some(id) = joined.program_point().id() {
        // A cell no exit wrote is still what the loop's head has in it.
        cells.retain(|cell| entry.knows_base(&cell.base) && entry.knows_offset(&cell.offset));
        let across = CellsAcrossLoop {
            entry: Some(head.top.program_point()),
            left: left.into(),
            rewritten: cells.into(),
            expected: None,
        };
        joined.cells_across_loops.insert(id, across.into());
    }
}

/// What a pass is held to while it runs, since it runs before any pass has
/// ended: the cells named by addresses that are the same in every pass and
/// that it may read are checked at its end, and a read of any other cell is
/// refused at once when the cell may be one that a pass is expected to leave
/// freed. A pass that leaves an unexpected cell freed is refused.
#[derive(Clone, Debug, Default)]
pub(in crate::kernel) struct ExpectedCells {
    read: BTreeSet<Address>,
    left: BTreeSet<LeftCell>,
    /// Whether the body, or a call by its contract, frees anything.
    pub(super) frees: bool,
}

/// What a pass has written on the way to a statement of the body.
#[derive(Clone, Default)]
struct Written {
    /// The cells every path here stores to.
    cells: PersistentMap<ProgramExpression, ()>,
    /// A call may have written any cell. A read after one is judged where it
    /// happens, by the value it finds.
    by_call: bool,
    /// The cells some path here leaves with a pointer the body may free.
    stale: PersistentMap<ProgramExpression, ()>,
}

impl Written {
    fn holds(&self, cell: &ProgramExpression) -> bool {
        self.by_call || self.cells.contains_key(cell)
    }

    /// Record that `cell` now holds a pointer, one the body may free or not.
    fn store(&mut self, cell: ProgramExpression, freed: bool) {
        if freed {
            self.stale.insert(cell.clone(), ());
        } else {
            self.stale.remove(&cell);
        }
        self.cells.insert(cell, ());
    }

    fn may_be_stale_as_in(&mut self, other: &Self) {
        let own = self.stale.clone();
        for (cell, _, on_other) in own.changed_entries(&other.stale) {
            if on_other.is_some() {
                self.stale.insert(cell.clone(), ());
            }
        }
    }

    /// What holds whichever of the two paths ran.
    fn on_both(mut self, other: &Self) -> Self {
        let own = self.cells.clone();
        for (cell, _, on_other) in own.changed_entries(&other.cells) {
            if on_other.is_none() {
                self.cells.remove(cell);
            }
        }
        self.may_be_stale_as_in(other);
        self.by_call &= other.by_call;
        self
    }
}

/// What a body frees, by the locals that hold it.
#[derive(Default)]
struct FreedValues<'a> {
    /// The locals it frees, and those it gives a pointer read from memory or
    /// computed.
    locals: BTreeSet<&'a BindingName>,
    loaded: BTreeSet<&'a BindingName>,
    /// Each local with the one it is assigned.
    same: Vec<(&'a BindingName, &'a BindingName)>,
    /// Whether it frees a pointer that is not a local's value.
    others: bool,
    /// The values it stores in cells.
    stored: Vec<&'a ProgramExpression>,
    /// Whether a cell may hold a pointer the body frees at some time, so that
    /// one copied from another cell may be such a pointer.
    copies: bool,
}

/// The local that `value` is, casts aside.
fn as_local(value: &ProgramExpression) -> Option<&BindingName> {
    match under_casts(value) {
        ProgramExpression::Variable(BindingName::Named(_)) => None,
        ProgramExpression::Variable(name) => Some(name),
        _ => None,
    }
}

impl<'a> FreedValues<'a> {
    fn assign(&mut self, name: &'a BindingName, value: &'a ProgramExpression) {
        if let Some(other) = as_local(value) {
            self.same.push((name, other));
        } else if !is_constant(value) {
            self.loaded.insert(name);
        }
    }

    /// Add every local whose value may be freed under another name. A cell
    /// may hold a freed pointer already when the loop is entered.
    fn close(mut self, freed_before: bool) -> Self {
        if self.others {
            self.locals.append(&mut self.loaded);
        }
        let mut same = BTreeMap::<_, Vec<_>>::new();
        for (left, right) in &self.same {
            same.entry(*left).or_default().push(*right);
            same.entry(*right).or_default().push(*left);
        }
        let mut open = self.locals.iter().copied().collect::<Vec<_>>();
        while let Some(name) = open.pop() {
            crate::instrumentation::record_deterministic_work(1);
            for other in same.remove(name).into_iter().flatten() {
                if self.locals.insert(other) {
                    open.push(other);
                }
            }
        }
        self.copies = freed_before
            || self.others
            || self.stored.iter().any(|value| {
                as_local(value).map_or(!is_constant(value) && !is_read(value), |name| {
                    self.locals.contains(name)
                })
            });
        self
    }

    /// Whether the body may free `value`.
    fn may_free(&self, value: &ProgramExpression) -> bool {
        match as_local(value) {
            Some(name) => self.locals.contains(name),
            None if is_constant(value) => false,
            None => self.copies || !is_read(value),
        }
    }
}

fn under_casts(mut value: &ProgramExpression) -> &ProgramExpression {
    while let ProgramExpression::Cast { expression, .. } = value {
        value = expression;
    }
    value
}

/// Whether `value` is a constant, which is no block's address.
fn is_constant(value: &ProgramExpression) -> bool {
    matches!(under_casts(value), ProgramExpression::Value(_))
}

/// Whether `value` is what another cell holds.
fn is_read(value: &ProgramExpression) -> bool {
    matches!(
        under_casts(value),
        ProgramExpression::TypedLoad { .. } | ProgramExpression::Variable(BindingName::Named(_))
    )
}

/// The pointer cells written in a loop's body, as the source spells them.
#[derive(Default)]
struct WrittenCells<'a> {
    /// The addresses it may read before writing them.
    read: Vec<&'a ProgramExpression>,
    /// The addresses it stores to, or reads a pointer it frees from.
    left: Vec<&'a ProgramExpression>,
    /// The file-scope pointers it may read before writing them, and those it
    /// assigns or frees: the source names their cells directly.
    named_read: BTreeSet<BindingName>,
    named: BTreeSet<BindingName>,
    /// The objects it copies to.
    copied: Vec<(&'a ProgramExpression, &'a crate::kernel::AggregateLayout)>,
    /// Whether the body, or a call by its contract, frees anything.
    frees: bool,
    calls: bool,
    /// The cells a call may leave freed in the objects it is given: the
    /// argument that reaches the object, when it is one, and the place in the
    /// object. `None` is a cell not known at all.
    inside: Vec<Option<(Option<&'a ProgramExpression>, i64)>>,
    /// The cells a call may put a pointer in that the body may free: the
    /// argument that reaches the object and the place in it. `None` is a cell
    /// not known at all.
    given: Vec<Option<(&'a ProgramExpression, i64)>>,
    /// The address each local was last assigned a pointer from.
    from: BTreeMap<&'a BindingName, &'a ProgramExpression>,
    /// What the body frees: gathered by one walk, and used by the next.
    freed: FreedValues<'a>,
    known: Option<FreedValues<'a>>,
    /// The cells that are given a pointer the body may free, at any time.
    ever_stale: BTreeSet<ProgramExpression>,
    /// The same in the order they are met.
    met_stale: Vec<ProgramExpression>,
    /// What the paths that end the pass have written by then.
    ended: Option<Written>,
    /// The statements met that leave the one around them.
    jumps: usize,
    /// Whether one of them may end the pass from anywhere.
    any_end: bool,
}

/// The blocks the calls of a body free and the cells they write: for a name, its dispatch and the
/// pointer it goes through, one list for each contract the call answers to.
type FreedByCall<'r> =
    &'r mut dyn FnMut(
        &str,
        crate::kernel::CallDispatch,
        Option<&crate::kernel::Callee>,
    ) -> Vec<(Arc<[GivenBlock]>, Arc<super::calls_that_free::StoredCells>)>;

impl<'a> WrittenCells<'a> {
    /// What `body` writes and frees.
    fn of(body: &'a ProgramStatement, freed_before: bool, called: FreedByCall<'_>) -> Self {
        let mut first = Self::default();
        first.walk(body, &mut Some(Written::default()), called);
        if !first.frees && !first.calls {
            return first;
        }
        let mut written = Self {
            known: Some(first.freed.close(freed_before)),
            ..Self::default()
        };
        let mut last = Some(Written::default());
        written.walk(body, &mut last, called);
        if let Some(last) = last {
            written.end(last);
        }
        written.ever_stale = std::mem::take(&mut written.met_stale).into_iter().collect();
        written
    }

    /// Whether every pass ends with a pointer in `cell` that the body does not
    /// free, given that the address is the same throughout the pass or not.
    fn leaves_usable(&self, cell: &ProgramExpression, same: bool) -> bool {
        !self.ever_stale.contains(cell)
            || same
                && !self.any_end
                && self
                    .ended
                    .as_ref()
                    .is_none_or(|ended| !ended.stale.contains_key(cell))
    }

    /// Whether every pass ends after it stored such a pointer in `cell`.
    fn stores_usable(&self, cell: &ProgramExpression) -> bool {
        !self.any_end
            && self.ended.as_ref().is_some_and(|ended| {
                ended.cells.contains_key(cell) && !ended.stale.contains_key(cell)
            })
    }

    fn end(&mut self, written: Written) {
        self.ended = Some(match self.ended.take() {
            Some(ended) => ended.on_both(&written),
            None => written,
        });
    }

    fn store(&mut self, cell: ProgramExpression, value: &'a ProgramExpression, at: &mut Written) {
        self.freed.stored.push(value);
        let freed = self
            .known
            .as_ref()
            .is_none_or(|known| known.may_free(value));
        if freed {
            self.met_stale.push(cell.clone());
        }
        at.store(cell, freed);
    }

    fn leave(&mut self, cell: ProgramExpression, at: &mut Written) {
        self.met_stale.push(cell.clone());
        at.stale.insert(cell, ());
    }

    /// A call whose contract consumes the allocation of a block frees it, for
    /// all its caller knows: it leaves the cell the argument was read from.
    fn call(&mut self, freed: &[GivenBlock], arguments: &'a [ProgramExpression], at: &mut Written) {
        for block in freed {
            crate::instrumentation::record_deterministic_work(1);
            self.frees = true;
            match *block {
                GivenBlock::Argument(index) => {
                    if let Some(argument) = arguments.get(index) {
                        self.free(argument, at);
                    }
                }
                GivenBlock::Inside { argument, offset } => {
                    let argument = argument.and_then(|index| arguments.get(index));
                    self.freed.others = true;
                    self.inside.push(Some((argument, offset)));
                }
                GivenBlock::Unknown => {
                    self.freed.others = true;
                    self.inside.push(None);
                }
            }
        }
    }

    /// A call may put any pointer it is given in the cells it may write. Those
    /// in the object that pointer is to are not cells it is kept in.
    fn call_stores(
        &mut self,
        stored: &super::calls_that_free::StoredCells,
        arguments: &'a [ProgramExpression],
    ) {
        if stored.named.is_empty() && stored.unnamed.is_empty() {
            return;
        }
        let given = || {
            let pointers = stored.pointers.iter();
            pointers.filter_map(|index| Some((*index, arguments.get(*index)?)))
        };
        self.freed.stored.extend(given().map(|(_, value)| value));
        let Some(known) = &self.known else {
            return;
        };
        let freed = given().filter(|(_, value)| known.may_free(value));
        let freed = freed.map(|(index, _)| index).collect::<Vec<_>>();
        let keeps = |cell: Option<usize>| freed.iter().any(|index| Some(*index) != cell);
        for (argument, offset) in &stored.named {
            crate::instrumentation::record_deterministic_work(1);
            // The cells of an object the body frees go with it.
            if keeps(Some(*argument))
                && let Some(object) = arguments.get(*argument)
                && as_local(object).is_none_or(|name| !known.locals.contains(name))
            {
                self.given.push(Some((object, *offset)));
            }
        }
        if stored.unnamed.iter().any(|argument| keeps(*argument)) {
            self.given.push(None);
        }
    }

    /// What frees `freed`: the cell it is read from, or the cell its local
    /// was.
    fn free(&mut self, freed: &'a ProgramExpression, at: &mut Written) {
        match under_casts(freed) {
            ProgramExpression::TypedLoad { pointer, .. } => {
                self.freed.others = true;
                self.left.push(pointer);
                self.leave((**pointer).clone(), at);
            }
            ProgramExpression::Variable(name) => {
                self.freed.locals.insert(name);
                if matches!(name, BindingName::Named(_)) {
                    self.freed.others = true;
                    self.named.insert(name.clone());
                    self.leave(ProgramExpression::Variable(name.clone()), at);
                }
                if let Some(pointer) = self.from.get(name).copied() {
                    self.left.push(pointer);
                    self.leave(pointer.clone(), at);
                }
            }
            _ => self.freed.others = true,
        }
    }

    fn assign(&mut self, name: &'a BindingName, value: &'a ProgramExpression) {
        self.freed.assign(name, value);
        match value {
            ProgramExpression::TypedLoad { pointer, .. } => {
                self.from.insert(name, pointer);
            }
            _ => {
                self.from.remove(name);
            }
        }
    }

    fn expression(&mut self, expression: &'a ProgramExpression, written: &Written) {
        // The first walk only finds what the body frees.
        if self.known.is_none() {
            return;
        }
        let mut parts = vec![expression];
        while let Some(part) = parts.pop() {
            crate::instrumentation::record_deterministic_work(1);
            crate::kernel::program_expression::for_each_child(part, |child| parts.push(child));
            match part {
                ProgramExpression::TypedLoad {
                    pointer,
                    value_type,
                    ..
                } if value_type.is_pointer() && !written.holds(pointer) => {
                    self.read.push(pointer);
                }
                ProgramExpression::Variable(name @ BindingName::Named(_))
                    if !written.holds(part) =>
                {
                    self.named_read.insert(name.clone());
                }
                _ => {}
            }
        }
    }

    fn walk(
        &mut self,
        statement: &'a ProgramStatement,
        written: &mut Option<Written>,
        called: FreedByCall<'_>,
    ) {
        crate::instrumentation::record_deterministic_work(1);
        let Some(before) = written else {
            return;
        };
        visit_direct_expressions(statement, IndirectCallees::Include, &mut |expression| {
            self.expression(expression, before)
        });
        match statement {
            ProgramStatement::TypedStore {
                pointer,
                value_type,
                value,
                ..
            } if value_type.is_pointer() => {
                self.left.push(pointer);
                self.store(pointer.clone(), value, before);
            }
            ProgramStatement::CopyAggregate { target, layout, .. } => {
                self.copied.push((target, layout));
            }
            ProgramStatement::HeapFree { pointer } => {
                self.frees = true;
                self.free(pointer, before);
            }
            ProgramStatement::Assign {
                name, expression, ..
            } => {
                if matches!(name, BindingName::Named(_)) {
                    self.named.insert(name.clone());
                    let cell = ProgramExpression::Variable(name.clone());
                    self.store(cell, expression, before);
                } else {
                    self.assign(name, expression);
                }
            }
            ProgramStatement::Declare {
                name,
                initializer: Some(expression),
                ..
            } => self.assign(name, expression),
            ProgramStatement::Call {
                function_name,
                arguments,
                dispatch,
                callee,
                ..
            }
            | ProgramStatement::CallResult {
                function_name,
                arguments,
                dispatch,
                callee,
                ..
            } => {
                self.calls = true;
                for (freed, stored) in called(function_name, *dispatch, callee.as_ref()) {
                    self.call(&freed, arguments, before);
                    self.call_stores(&stored, arguments);
                }
                before.by_call = true;
            }
            ProgramStatement::CallConstruct { .. } => {
                self.calls = true;
                before.by_call = true;
            }
            ProgramStatement::Seq(items) => {
                for item in items.iter() {
                    self.walk(item, written, called);
                }
            }
            ProgramStatement::If {
                then_branch,
                else_branch,
                ..
            } => {
                let mut otherwise = Some(before.clone());
                self.walk(then_branch, written, called);
                self.walk(else_branch, &mut otherwise, called);
                *written = match (written.take(), otherwise) {
                    (Some(left), Some(right)) => Some(left.on_both(&right)),
                    (one, other) => one.or(other),
                };
            }
            ProgramStatement::Continue => {
                self.jumps += 1;
                self.end(before.clone());
                *written = None;
            }
            ProgramStatement::Goto { .. } => {
                self.jumps += 1;
                self.any_end = true;
                *written = None;
            }
            ProgramStatement::Break
            | ProgramStatement::Return(_)
            | ProgramStatement::Throw(_)
            | ProgramStatement::ThrowOpaque(_) => {
                self.jumps += 1;
                *written = None;
            }
            _ => {
                let entered = before.clone();
                for_each_statement_child(statement, |child| {
                    let jumps = self.jumps;
                    let met = self.met_stale.len();
                    let mut inner = Some(entered.clone());
                    self.walk(child, &mut inner, called);
                    // A path that jumps out may leave any cell the child sets.
                    if self.jumps != jumps {
                        for cell in &self.met_stale[met..] {
                            before.stale.insert(cell.clone(), ());
                        }
                    }
                    if let Some(inner) = inner {
                        before.may_be_stale_as_in(&inner);
                    }
                });
            }
        }
    }
}

impl ExpectedCells {
    /// Read `body` for the cells its passes may read and leave freed. This
    /// decides which programs are refused, never what a pass may trust.
    pub(super) fn of(
        body: &ProgramStatement,
        calls: &CallsThatFree<'_>,
        state: &ExecutionState,
        entry: &EnteredAt,
        assumptions: &PureFactContext,
        budget: &ExecutionBudget,
    ) -> Self {
        // A lookup registers the address it is given. These are the kernel's own
        // questions, so what they register stays out of the caller's context.
        let assumptions = &assumptions.clone();
        let mut pointer_budget = budget.clone();
        let mut called = |name: &str,
                          dispatch: crate::kernel::CallDispatch,
                          callee: Option<&crate::kernel::Callee>| {
            let budget = &mut pointer_budget;
            calls
                .interfaces(name, dispatch, callee, state, assumptions, budget)
                .into_iter()
                .map(|interface| (calls.blocks(interface), calls.stored(interface)))
                .collect()
        };
        // A local that a pass may leave freed is no cell to copy from.
        let freed_before =
            !state.memory().heap_has_no_stale_pointers() || !state.cells_across_loops.is_empty();
        let mut written = WrittenCells::of(body, freed_before, &mut called);
        if !written.frees && !written.calls {
            return Self::default();
        }
        let mut budget = budget.clone();
        let mut at = |expression: &ProgramExpression| {
            evaluate_loop_effect_segment_pointer(
                state,
                expression,
                assumptions,
                "pointer cell",
                &mut budget,
            )
            .ok()
            .flatten()
            .map(|pointer| pointer.address().clone())
        };
        let mut expected = Self::default();
        let address = |name: &BindingName| {
            ProgramExpression::AddressOf(Box::new(ProgramExpression::Variable(name.clone())))
        };
        let named_read = written.named_read.iter().map(address).collect::<Vec<_>>();
        for expression in std::mem::take(&mut written.read)
            .into_iter()
            .chain(&named_read)
        {
            if let Some(cell) = at(expression)
                && entry.knows_base(&cell.base)
                && entry.knows_offset(&cell.offset)
            {
                expected.read.insert(cell);
            }
        }
        if !written.frees {
            return expected;
        }
        expected.frees = true;
        // The cells every pass ends by giving a pointer the body does not free.
        let mut kept = BTreeSet::new();
        for expression in std::mem::take(&mut written.left) {
            let cell = at(expression);
            let same = cell.as_ref().is_some_and(|cell| {
                entry.knows_base(&cell.base) && entry.knows_offset(&cell.offset)
            });
            if same && written.stores_usable(expression) {
                kept.extend(cell.clone());
            }
            if written.leaves_usable(expression, same) {
                continue;
            }
            let cell = cell
                .and_then(|cell| LeftCell::of(&cell, entry, &BTreeSet::new(), state, assumptions))
                .or_else(|| {
                    is_member(expression).then_some(())?;
                    Some(LeftCell::Member {
                        offset: constant_offset(expression)?,
                    })
                });
            expected.left.insert(cell.unwrap_or(LeftCell::Anywhere));
        }
        for cell in std::mem::take(&mut written.inside) {
            let left = match cell {
                Some((argument, offset)) => argument
                    .and_then(&mut at)
                    .map(|object| displaced(&object, offset))
                    .map_or(Some(LeftCell::Member { offset }), |cell| {
                        LeftCell::of(&cell, entry, &BTreeSet::new(), state, assumptions)
                    }),
                None => Some(LeftCell::Any),
            };
            expected.left.extend(left);
        }
        for cell in std::mem::take(&mut written.given) {
            let left = match cell {
                Some((argument, offset)) => match at(argument) {
                    Some(object) => {
                        let cell = displaced(&object, offset);
                        (!kept.contains(&cell))
                            .then(|| {
                                LeftCell::of(&cell, entry, &BTreeSet::new(), state, assumptions)
                            })
                            .flatten()
                    }
                    None => Some(LeftCell::Member { offset }),
                },
                None => Some(LeftCell::Any),
            };
            expected.left.extend(left);
        }
        let copied = std::mem::take(&mut written.copied);
        let copies = written.known.as_ref().is_none_or(|known| known.copies);
        for (target, layout) in copied.into_iter().filter(|_| copies) {
            let count = layout.size().bytes().map_or(i64::MAX, i64::from) / POINTER;
            let Some(target) = at(target).filter(|_| count <= MOST_COPIED) else {
                expected.left.insert(LeftCell::Anywhere);
                continue;
            };
            expected.left.extend((0..count).filter_map(|place| {
                let cell = displaced(&target, place * POINTER);
                LeftCell::of(&cell, entry, &BTreeSet::new(), state, assumptions)
            }));
        }
        for name in &written.named {
            if written.leaves_usable(&ProgramExpression::Variable(name.clone()), true) {
                continue;
            }
            if let Some(cell) = at(&address(name)) {
                let named = LeftCell::of(&cell, entry, &BTreeSet::new(), state, assumptions);
                expected.left.extend(named);
            }
        }
        expected.left = bounded(expected.left);
        expected
    }

    /// Whether no read has to wait for what a pass leaves.
    pub(super) fn is_empty(&self) -> bool {
        self.left.is_empty()
    }

    fn refuses(
        &self,
        cell: &Address,
        state: &ExecutionState,
        assumptions: &PureFactContext,
    ) -> bool {
        !self.read.contains(cell)
            && self.left.iter().any(|left| {
                crate::instrumentation::record_deterministic_work(1);
                left.may_be(cell, state, assumptions)
            })
    }
}

/// The constant offset of a member's address from the place it starts at.
pub(super) fn constant_offset(pointer: &ProgramExpression) -> Option<i64> {
    match pointer {
        ProgramExpression::Cast { expression, .. } => constant_offset(expression),
        ProgramExpression::Subobject { pointer, .. } => constant_offset(pointer),
        ProgramExpression::PointerOffsetBytes {
            pointer,
            bytes: crate::kernel::LayoutOffset::Bytes(bytes),
        } => Some(constant_offset(pointer)? + i64::from(*bytes)),
        ProgramExpression::Variable(_)
        | ProgramExpression::AddressOf(_)
        | ProgramExpression::TypedLoad { .. } => Some(0),
        _ => None,
    }
}

/// Whether `pointer` is a member's address, not a pointer the body computed,
/// which may be any element's.
fn is_member(pointer: &ProgramExpression) -> bool {
    match pointer {
        ProgramExpression::Cast { expression, .. } => is_member(expression),
        ProgramExpression::Subobject { .. } | ProgramExpression::PointerOffsetBytes { .. } => true,
        _ => false,
    }
}

const READ_NEXT_PASS: &str = "the next pass of the loop may read a pointer cell that this pass leaves pointing into a freed allocation";

/// Why a pass ending in `state` may not return to `head`: the next pass may
/// use a pointer cell this one leaves freed.
pub(super) fn freed_cell_read_next_pass(
    head: &LoopHead,
    state: &ExecutionState,
    assumptions: &PureFactContext,
) -> Option<String> {
    let assumptions = &assumptions.clone();
    if head.expected.frees
        && !state.has_no_stale_pointers()
        && head
            .expected
            .read
            .iter()
            .any(|cell| holds_freed(state, cell, assumptions))
    {
        return Some(READ_NEXT_PASS.to_owned());
    }
    let left = cells_left_freed(head, state, assumptions);
    let refused = left.iter().find(|cell| {
        head.expected
            .read
            .iter()
            .any(|read| cell.may_be(read, state, assumptions))
            || !head
                .expected
                .left
                .iter()
                .any(|expected| expected.covers(cell))
    });
    refused.map(|_| READ_NEXT_PASS.to_owned())
}

impl ExecutionState {
    /// Whether a declared resource held folded shows that `pointer` is null or
    /// points to an object that no free ended. Keyed by the pointer: the
    /// folded resources that take it.
    pub(in crate::kernel) fn folded_shows_live(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> bool {
        let Some(definitions) = &self.loop_definitions else {
            return false;
        };
        let shows = |fact: &ResourceFact| {
            crate::instrumentation::record_deterministic_work(1);
            let (name, arguments) = match fact.resource() {
                Resource::Composite { name, arguments } => (name.as_str(), arguments),
                Resource::Instance(instance) => (instance.name(), &instance.arguments),
                _ => return false,
            };
            definitions
                .binary_search_by(|definition| definition.name().cmp(name))
                .is_ok_and(|index| {
                    definitions[index].live_parameters.iter().any(|index| {
                        arguments
                            .get(*index)
                            .and_then(|argument| argument.as_program_value()?.pointer())
                            .is_some_and(|argument| argument.address() == pointer)
                    })
                })
                && fact.has_proven_positive_quantity(assumptions)
        };
        let resources = self.resources();
        resources
            .unique_owned_composite_with_pointer_argument(pointer)
            .is_some_and(shows)
            || resources
                .owned_instances_with_pointer_argument(pointer)
                .any(|(_, fact)| shows(fact))
    }

    /// What the loop whose step the read `pointer` names did to its cell:
    /// whether a pass may have left it freed, and what it held at the entry.
    pub(in crate::kernel) fn read_across_loop(
        &self,
        pointer: &Address,
        assumptions: &PureFactContext,
    ) -> Option<(bool, Option<Address>)> {
        let read = pointer.as_loaded_value()?;
        let across = self.cells_across_loops.get(&read.point.id()?)?;
        let cell = &read.defining_address;
        let left = across.left.iter().any(|left| {
            crate::instrumentation::record_deterministic_work(1);
            left.may_be(cell, self, assumptions)
        }) || across
            .expected
            .as_ref()
            .is_some_and(|expected| expected.refuses(cell, self, assumptions));
        let earlier = across.entry.as_ref().and_then(|entry| {
            let held = pointer_held_at(entry, cell)?;
            // What the cell held is freed only in a pass that wrote it.
            if across.rewritten.contains(cell) {
                return None;
            }
            Some(held.with_offset(AddressOffset::raw_add(
                held.offset.clone(),
                read.displacement.clone(),
            )))
        });
        Some((left, earlier))
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/freed_cells.rs");
}
