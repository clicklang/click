//! The retained hop evidence for one memory cell's recorded edges: why an
//! edge is known not to affect a cell, and the join-arm agreement that
//! compares two paths back to their common state. See
//! `docs/internals/resource-tracker.md` and `docs/internals/memory-dag.md`.

#[cfg(test)]
use crate::kernel::memory_history::typed_range_disjoint_from_pointer_evidence;
use crate::kernel::primitives::*;
use crate::kernel::reasoning::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Where the memory DAG says the cell at a pointer came from, read off the
/// write history execution recorded rather than reconstructed by
/// canonicalizing and deep-comparing state values.
///
/// It names a node and denotes the value of loading the pointer *in that
/// node*, which makes two lookups comparable by node identity alone.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum MemoryDagCell {
    /// `node` is reached from the queried state along `path` without
    /// crossing any edge that could have written the cell, so the load reads
    /// whatever `node` holds at the pointer.
    Unwritten {
        node: SharedMemory,
        path: Vec<MemoryDagHop>,
    },
}

/// One exact edge traversed while resolving a cell through the named memory
/// DAG. Retaining the edge is only the first half of a proof object: callers
/// that expose this walk as a certificate must additionally retain the typed
/// derivation that justified crossing assumption-dependent edges.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct MemoryDagHop {
    pub(in crate::kernel) derived: SharedMemory,
    pub(in crate::kernel) derivation: std::sync::Arc<MemoryDerivation>,
    pub(in crate::kernel) justification: MemoryDagHopJustification,
}

/// Why one exact memory-DAG edge was known not to affect the queried cell.
///
/// The first variants are complete local proof steps: they can be checked
/// from the edge, query pointer, and exact named premise without invoking an
/// alias or range solver. `AssumptionDependent` keeps the decision kind for
/// existing boolean consumers but deliberately is not a checkable proof;
/// those branches must gain typed child derivations before an atomic
/// certificate may consume the path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum MemoryDagHopJustification {
    StoreDistinctBlocks,
    /// The store and the read are in two distinct fields of one object of a
    /// symbolic layout, each reaching no further than its field: by the
    /// layout's rule they share no byte, decided by lookup on the offsets.
    StoreSymbolicFieldsApart,
    /// Full byte geometry in the maintained numeric-address classes.
    StoreAddressByteSeparation,
    /// The store's full address equals `write` in this checking context;
    /// exact byte geometry at that spelling misses the complete read.
    StoreAliasedByteSeparation {
        write: Address,
    },
    StoreCommonBaseUnequalConstants {
        condition: StoredConditionTerm,
    },
    StoreCommonBaseExactInequality {
        condition: StoredConditionTerm,
    },
    StoreCommonBaseSignedOrder {
        condition: StoredConditionTerm,
        path: Vec<OrderDerivationStep>,
        reversed: bool,
    },
    StoreSeparatedRanges {
        authority: StoreSeparatedRangesAuthority,
        left: MemoryRange,
        right: MemoryRange,
        orientation: StoreSeparatedRangeOrientation,
        write_membership: AccessInRangeEvidence,
        load_membership: AccessInRangeEvidence,
    },
    IntrinsicNoWrite,
    AllocationOfOtherBlock,
    LocalLifetimeEndedOfOtherBlock,
    /// The complete retired automatic object and this read occupy separate
    /// ranges, with the exact authority and memberships retained for checking.
    LocalLifetimeEndedSeparatedRanges {
        authority: StoreSeparatedRangesAuthority,
        left: MemoryRange,
        right: MemoryRange,
        orientation: StoreSeparatedRangeOrientation,
        write_membership: AccessInRangeEvidence,
        load_membership: AccessInRangeEvidence,
    },
    HeapFreeOfDistinctBlock,
    /// A `ContractAllocationRetired` edge whose retired allocation lies
    /// inside the write set of the call that retired it
    /// ([`retirement_inside_its_call_havoc`]). The edge writes no byte, and
    /// every byte it could have released was already rewritten by that
    /// call's `CallHavoc`, which is the next edge the walk meets for it.
    RetirementInsideItsCallHavoc,
    CallHavocRanges {
        ranges: Vec<RangeDisjointFromPointerEvidence>,
    },
    /// The caller kept the read's whole object, a value of a type of
    /// abstract size, under that object's own range.
    CallHavocKeptObject,
    CallHavocKeptRange {
        range: MemoryRange,
        first: PointerInRangeEvidence,
        last: PointerInRangeEvidence,
    },
    JoinReadAgreement {
        arms: Vec<(MemoryDagCell, MemoryDagCell)>,
    },
    LoopHavocRanges {
        ranges: Vec<RangeDisjointFromPointerEvidence>,
    },
    /// Every range a loop declared it may write lies in an object proven
    /// distinct from the read's.
    LoopHavocWriteSetInDistinctObjects,
    LoopHavocKeptRange {
        range: MemoryRange,
        first: PointerInRangeEvidence,
        last: PointerInRangeEvidence,
    },
    /// A `CellsSeeded` edge crossed: one justification per store it stands
    /// for, newest first ([`MemoryDerivation::seeded_stores`]).
    SeededStores {
        hops: Vec<MemoryDagHopJustification>,
    },
    /// A `CellsSeeded` edge crossed because its run's block is proven
    /// distinct from the cell's: every one of its stores is.
    SeededStoresDistinctBlock,
    /// The run caches byte-preserving scalar loads of its immediate base.
    SeededLoadsOfBase,
    /// A `CellsSeeded` edge crossed because the cell has the run base's atoms
    /// and a constant shift whose bytes meet no store of the run: each store
    /// is at an unequal constant shift with a gap its bytes clear.
    SeededStoresMissedByShift,
    AssumptionDependent(MemoryDagAssumptionKind),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum MemoryDagAssumptionKind {
    StoreCommonBaseDistinctness,
    StoreExplicitRange,
    StoreGeneralDistinctness,
    HeapFreeResourceSeparation,
    CallHavocRangeSeparation,
    /// A cell held by memory the caller kept owning across the call
    /// (`MemoryDerivation::CallHavoc::kept_by_caller`).
    CallHavocKeptByCaller,
    LoopHavocRangeSeparation,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum StoreSeparatedRangesAuthority {
    ExactProposition(Proposition),
    ResourceComposition(ResourceContext),
    BorrowPartition(ResourceContext),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum StoreSeparatedRangeOrientation {
    WriteLeftLoadRight,
    WriteRightLoadLeft,
}

/// Either an assumption-free structural membership or a pointer's exact
/// element index with the two retained signed bounds that place it inside one
/// range. Symbolic construction may search indexed order facts, but checking
/// touches only this index and the named bound premises.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum PointerInRangeEvidence {
    /// One spelling at the selected range's base, justified by the current
    /// maintained graph. Checking never searches other aliases or history.
    GraphAlias {
        alias: Address,
        membership: Box<PointerInRangeEvidence>,
    },
    ExactAlias {
        alias: Address,
        condition: StoredConditionTerm,
        membership: Box<PointerInRangeEvidence>,
    },
    ShiftedExactAlias {
        base: Address,
        alias: Address,
        bytes: u32,
        membership: Box<PointerInRangeEvidence>,
    },
    /// Existing structural constant/affine membership. Retaining this cheap
    /// form keeps ordinary store edges out of the symbolic bound producer.
    Shallow,
    Indexed {
        index: SharedMachineIntegerTerm,
        lower: RangeBoundEvidence,
        upper: RangeBoundEvidence,
    },
    /// An unsigned 64-bit element index of a 32-bit-bounded range: the read
    /// is the range's own base plus `index` whole elements, the range starts
    /// at a constant no greater than zero (an unsigned index is never
    /// below it), and `upper` — an exact fact of the context — keeps the
    /// index below the range's constant end ([`unsigned_index_in_range`]).
    UnsignedIndexed {
        index: SharedMachineIntegerTerm,
        upper: StoredConditionTerm,
    },
}

/// The unsigned 64-bit element index of `pointer` in a 32-bit-bounded
/// `range`, and the exact order facts any one of which keeps it below the
/// range's end: `index < end`, its mirror, and `index <= end - 1`.
///
/// The pointer must add one unsigned 64-bit scaled index, at the range's
/// element width, to exactly the range's base (structural identity, so one
/// object's elements at one origin); numeric address equality never
/// qualifies. The range must start at a constant at most zero and end at a
/// non-negative constant. The answer is built from the terms in hand; a
/// caller asks the context for each candidate by exact lookup.
pub(in crate::kernel) fn unsigned_index_in_range(
    pointer: &Address,
    range: &MemoryRange,
) -> Option<(
    SharedMachineIntegerTerm,
    impl Iterator<Item = StoredConditionTerm> + use<>,
)> {
    crate::instrumentation::record_deterministic_work(1);
    let start = range.signed_constant_start()?;
    let end = range.signed_constant_end()?;
    if start > 0 || end <= 0 {
        return None;
    }
    let (index_offset, base_rest) =
        crate::kernel::reasoning::common_base_index_offsets(pointer, range.base())?;
    if !matches!(base_rest.view(), OffsetView::Constant(0)) {
        return None;
    }
    let OffsetView::Int64Scaled {
        index: value,
        byte_width,
        unsigned: true,
    } = index_offset.view()
    else {
        return None;
    };
    if byte_width != i64::from(range.element_width()) {
        return None;
    }
    let index = value.clone();
    let end_term = KernelTerm::machine_word(MachineIntegerType::UInt64, end as u128);
    let last = KernelTerm::machine_word(MachineIntegerType::UInt64, (end - 1) as u128);
    let written_atom = matches!(
        index.operand_view().written_leaf(),
        Some(
            crate::kernel::WrittenMachineLeaf::Literal(..)
                | crate::kernel::WrittenMachineLeaf::Variable(_)
        )
    );
    let guard_index = index.clone();
    let guards = [
        (CompareRelation::LessThan, end_term.clone(), false),
        (CompareRelation::GreaterThan, end_term, true),
        (CompareRelation::LessEqual, last.clone(), false),
        (CompareRelation::GreaterEqual, last, true),
    ]
    .into_iter()
    .map(move |(relation, bound, reverse)| {
        let index = guard_index.operand_view();
        let mut operands = [index, MachineOperandView::Shared(&bound)];
        if reverse {
            operands.swap(0, 1);
        }
        if written_atom {
            return StoredConditionTerm::written_machine_comparison(
                MachineIntegerType::UInt64,
                relation,
                operands,
            );
        }
        crate::kernel::machine_integer::comparison::condition_for_operand_views(
            MachineIntegerType::UInt64,
            relation,
            operands,
        )
    });
    Some((index, guards))
}

/// A complete access stays in one range when its first and last addressed
/// elements are in that range. Both memberships retain their own premises.
/// An access in a field of a symbolic layout's object stays in the whole
/// object by the layout's rule, decided by lookup on the field's offset term,
/// with no premise.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum AccessInRangeEvidence {
    Elements {
        first: PointerInRangeEvidence,
        last: Option<PointerInRangeEvidence>,
    },
    SymbolicField,
    /// A constant displacement inside a concrete element. Both ends of the
    /// access are within the declared byte bounds, with no extra premises.
    InteriorBytes,
    /// The range's whole object of an abstract type, accessed at its base.
    WholeObject,
}

impl AccessInRangeEvidence {
    pub(in crate::kernel) fn for_access(
        pointer: &Address,
        extent: impl Into<AccessExtent>,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        let extent = extent.into();
        if crate::kernel::primitives::symbolic_object_holds_field_access(range, pointer, extent) {
            return Some(Self::SymbolicField);
        }
        if Self::is_whole_object(pointer, extent, range) {
            return Some(Self::WholeObject);
        }
        let bytes = extent.bytes()?;
        let last_offset = Self::last_offset(bytes, range)?;
        if let Some(covered) = range.constant_interior_access(pointer, bytes) {
            return covered.then_some(Self::InteriorBytes);
        }
        Some(Self::Elements {
            first: PointerInRangeEvidence::for_pointer(pointer, range, assumptions)?,
            last: if last_offset == 0 {
                None
            } else {
                Some(PointerInRangeEvidence::for_pointer(
                    &pointer.offset_by_bytes(last_offset),
                    range,
                    assumptions,
                )?)
            },
        })
    }

    /// Whether the access is the range's whole object of an abstract type:
    /// at its base, reaching `sizeof(T)` bytes, as `[p, p + sizeof(T))` is.
    fn is_whole_object(pointer: &Address, extent: AccessExtent, range: &MemoryRange) -> bool {
        let AccessExtent::Object(parameter) = extent else {
            return false;
        };
        pointer == range.base() && range.parameter_object() == Some(parameter)
    }

    fn last_offset(bytes: u32, range: &MemoryRange) -> Option<u32> {
        let width = range.element_width();
        (bytes != 0 && width != 0).then(|| ((bytes - 1) / width) * width)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum RangeBoundEvidence {
    Intrinsic,
    SignedOrderPath(Vec<OrderDerivationStep>),
    /// `left < base + 1` and `base < right` imply `left < right` over
    /// signed int32. The second strict bound also proves that `base + 1`
    /// does not wrap.
    StrictUpperViaSuccessor {
        to_successor: OrderDerivationStep,
        successor_base_to_upper: Vec<OrderDerivationStep>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum RangeDisjointFromPointerEvidence {
    /// Identical endpoints describe no bytes, independent of the base.
    Empty,
    DistinctBlocks,
    BorrowPartition(Box<BorrowPartitionRangeEvidence>),
    ExactSeparationFact(Box<SeparatedRangeEvidence>),
    DirectConstantOutside {
        index: i64,
        /// The access width the index was judged against. A range is a byte
        /// footprint, so an access wider than one element has to clear every
        /// element it reaches, and checking cannot re-derive that from
        /// the index alone.
        bytes: u32,
        start: i64,
        end: i64,
    },
    ForwardOffset {
        offset: SharedMachineIntegerTerm,
        positive: PositiveTermEvidence,
    },
}

/// A selected explicit separation, complete mutable footprint, and full read.
/// The selected members are retained input, rather than rediscovered by checking.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct SeparatedRangeEvidence {
    pub(in crate::kernel) fact: Proposition,
    pub(in crate::kernel) range_member: MemoryRange,
    pub(in crate::kernel) access_member: MemoryRange,
    pub(in crate::kernel) membership: AccessInRangeEvidence,
}

/// A complete mutable footprint and read selected from one live borrowed
/// view/owner partition. The selected members are explicit certificate input;
/// checking never rediscovers them among unrelated resources.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) struct BorrowPartitionRangeEvidence {
    pub(in crate::kernel) resources: ResourceContext,
    pub(in crate::kernel) range_member: MemoryRange,
    pub(in crate::kernel) access_member: MemoryRange,
    pub(in crate::kernel) membership: AccessInRangeEvidence,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(in crate::kernel) enum PositiveTermEvidence {
    Constant,
    ExactCondition(StoredConditionTerm),
    OneLowerBound(StoredConditionTerm),
}

impl MemoryDagHopJustification {
    fn is_typed(&self) -> bool {
        match self {
            Self::AssumptionDependent(_) => false,
            Self::SeededStores { hops } => hops.iter().all(Self::is_typed),
            Self::JoinReadAgreement { arms } => arms
                .iter()
                .all(|(left, right)| left.has_only_typed_hops() && right.has_only_typed_hops()),
            _ => true,
        }
    }
}

impl PositiveTermEvidence {
    pub(in crate::kernel) fn for_view(
        term: MachineOperandView<'_>,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        if crate::kernel::assumptions::signed_index_constant(term).is_some_and(|value| value > 0) {
            return Some(Self::Constant);
        }
        let exact = crate::kernel::assumptions::index_comparison(
            CompareRelation::LessThan,
            MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
            term,
        );
        if assumptions.selected_stored_comparison_value(&exact) == Some(true) {
            return Some(Self::ExactCondition(exact));
        }
        let lower_bound = crate::kernel::assumptions::index_comparison(
            CompareRelation::LessEqual,
            MachineOperandView::Shared(&KernelTerm::int32_literal(1)),
            term,
        );
        (assumptions.selected_stored_comparison_value(&lower_bound) == Some(true))
            .then_some(Self::OneLowerBound(lower_bound))
    }
}

impl MemoryDagCell {
    pub(in crate::kernel) fn has_only_typed_hops(&self) -> bool {
        match self {
            Self::Unwritten { path, .. } => path.iter().all(|hop| hop.justification.is_typed()),
        }
    }
}

// The hop predicates reach `decide` and the range-disjointness provers,
// which reach the cell-source provers again. A lookup already in progress
// for the same cell is a cycle through the facts and has no answer: the
// cell's source is what the outer lookup is computing, and an answer
// invented here would let each nested query pose the next one without
// end. Distinct cells nest freely, bounded by the cells the facts connect
// to the query. Answers computed inside another lookup may have met an
// in-progress cell, are weaker than a top-level answer, and are never
// memoized.
thread_local! {
    static CELL_LOOKUPS_IN_PROGRESS: std::cell::RefCell<
        std::collections::BTreeSet<((u32, u32), Address)>,
    > = const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

pub(in crate::kernel) struct CellLookupGuard {
    key: ((u32, u32), Address),
}

impl CellLookupGuard {
    pub(in crate::kernel) fn enter(memory: &SharedMemory, pointer: &Address) -> Option<Self> {
        let key = (memory.arena_id(), pointer.clone());
        // `then`, not `then_some`: a guard built eagerly and discarded on
        // the cycle path would run `drop` and unregister the outer lookup.
        let entered =
            CELL_LOOKUPS_IN_PROGRESS.with(|lookups| lookups.borrow_mut().insert(key.clone()));
        entered.then(|| Self { key })
    }
}

impl Drop for CellLookupGuard {
    fn drop(&mut self) {
        CELL_LOOKUPS_IN_PROGRESS.with(|lookups| {
            lookups.borrow_mut().remove(&self.key);
        });
    }
}

/// True outside any memory-DAG cell lookup. Answers computed inside a
/// lookup may have met an in-progress cell and are weaker than a top-level
/// answer, so they must not be memoized under a lookup-free key.
pub(in crate::kernel) fn memory_dag_cell_lookup_depth_is_zero() -> bool {
    CELL_LOOKUPS_IN_PROGRESS.with(|lookups| lookups.borrow().is_empty())
}

/// A fingerprint of the memory-DAG cell lookups in progress: a nested
/// answer is a function of this set (a lookup of an in-progress cell has no
/// answer), so a memo that remembers nested answers keys them by it. Work is
/// the set's size, the lookup nesting depth.
pub(in crate::kernel) fn memory_dag_cell_lookups_fingerprint() -> u64 {
    use std::hash::{Hash, Hasher};
    CELL_LOOKUPS_IN_PROGRESS.with(|lookups| {
        let lookups = lookups.borrow();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        lookups.len().hash(&mut hasher);
        for lookup in lookups.iter() {
            crate::instrumentation::record_deterministic_work(1);
            lookup.hash(&mut hasher);
        }
        hasher.finish()
    })
}

impl RangeBoundEvidence {
    fn for_true_condition(
        condition: &StoredConditionTerm,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        use crate::kernel::assumptions::{
            checked_scalar_facts::ScalarOperandKey as Key, order_view_at_format,
        };
        use crate::kernel::machine_integer::Relation;
        if condition.producer_view().constant() == Some(true) {
            return Some(Self::Intrinsic);
        }
        let view =
            order_view_at_format(condition.producer_view(), true, MachineIntegerType::Int32)?;
        let [left, right] = view
            .operands
            .each_ref()
            .map(|operand| operand.operand_view());
        let strict = view.relation == Relation::Less;
        if let Some(step) = assumptions.exact_direct_order_source_step(left, right, strict) {
            return Some(Self::SignedOrderPath(vec![step]));
        }
        if strict {
            let successor = assumptions.signed_order_bound_views(left).find_map(
                |(endpoint, successor, strict, forward)| {
                    if !strict || !forward || Key::new(endpoint) != Key::new(left) {
                        return None;
                    }
                    let base = successor.int32_add_const_base(1)?;
                    let to_successor =
                        assumptions.exact_direct_order_source_step(endpoint, successor, true)?;
                    let successor_base_to_upper = assumptions
                        .exact_direct_order_source_step(base, right, true)
                        .map(|step| vec![step])
                        .or_else(|| {
                            assumptions.exact_signed_order_source_path(base, right, true)
                        })?;
                    Some(Self::StrictUpperViaSuccessor {
                        to_successor,
                        successor_base_to_upper,
                    })
                },
            );
            if successor.is_some() {
                return successor;
            }
        }
        assumptions
            .exact_signed_order_source_path(left, right, strict)
            .map(Self::SignedOrderPath)
    }
}

impl PointerInRangeEvidence {
    pub(in crate::kernel) fn for_pointer(
        pointer: &Address,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        Self::for_model_start_alias(pointer, range, assumptions)
            .or_else(|| Self::for_pointer_direct(pointer, range, assumptions))
            .or_else(|| {
                assumptions
                    .exact_pointer_aliases(pointer)
                    .find_map(|alias| {
                        let membership = Self::for_pointer_direct(alias, range, assumptions)?;
                        let condition = StoredConditionTerm::address_equal(pointer, alias);
                        crate::kernel::record_implicit_consulted_premises(
                            assumptions,
                            &Proposition::condition_is(condition.clone(), true),
                        );
                        Some(Self::ExactAlias {
                            alias: alias.clone(),
                            condition,
                            membership: Box::new(membership),
                        })
                    })
            })
            .or_else(|| {
                assumptions
                    .exact_pointer_aliases(range.base())
                    .find_map(|base| {
                        let bytes = pointer
                            .shared_element_index_from_base_with_width(base, 1)?
                            .operand_view()
                            .word32_constant()?;
                        if *pointer != base.offset_by_bytes(bytes) {
                            return None;
                        }
                        let shifted = range.base().offset_by_bytes(bytes);
                        let membership = Self::for_pointer_direct(&shifted, range, assumptions)?;
                        crate::kernel::record_implicit_consulted_premises(
                            assumptions,
                            &Proposition::condition_is(
                                StoredConditionTerm::address_equal(base, range.base()),
                                true,
                            ),
                        );
                        Some(Self::ShiftedExactAlias {
                            base: base.clone(),
                            alias: range.base().clone(),
                            bytes,
                            membership: Box::new(membership),
                        })
                    })
            })
            .or_else(|| {
                // A named-call read and its model identity can be joined
                // through a third pointer. Ask the graph for one spelling;
                // keep membership and full address equality as separate checks.
                let alias = assumptions.pointer_at_known_constant_base(pointer, range.base())?;
                let membership = Self::for_pointer_direct(&alias, range, assumptions)?;
                if pointer.blocks_proven_distinct(&alias)
                    || !assumptions.pointers_known_equal(pointer, &alias)
                {
                    return None;
                }
                Some(Self::GraphAlias {
                    alias,
                    membership: Box::new(membership),
                })
            })
    }

    fn for_model_start_alias(
        pointer: &Address,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        // A resource's model start can name the loaded start used by
        // the program's index. Keep the existing bound spelling and
        // align only this selected access through checked address
        // equality; the spelling supplies no range authority.
        let [start, _] = range.int32_stored_bounds()?;
        let index = pointer
            .shared_element_index_from_base_with_width(range.base(), range.element_width())?;
        let Some((MachineIntegerType::Int32, MachineBinaryOp::Add, [left, right])) =
            index.operand_view().binary()
        else {
            return None;
        };
        let start = start.operand_view();
        let candidates = [[start, right], [left, start]].map(|operands| {
            MachineOperandView::Shared(&crate::kernel::KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                operands.map(|v| {
                    crate::kernel::KernelTerm::retained_machine_operand(
                        MachineIntegerType::Int32,
                        v,
                    )
                }),
            ))
            .retain(MachineIntegerType::Int32)
        });
        for candidate in candidates {
            if candidate == index {
                continue;
            }
            let alias = range
                .base()
                .offset_by_shared_elements(candidate, range.element_width());
            if pointer.blocks_proven_distinct(&alias)
                || !assumptions.pointers_known_equal(pointer, &alias)
            {
                continue;
            }
            if let Some(membership) = Self::for_pointer_direct(&alias, range, assumptions) {
                return Some(Self::GraphAlias {
                    alias,
                    membership: Box::new(membership),
                });
            }
        }
        None
    }

    fn for_pointer_direct(
        pointer: &Address,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> Option<Self> {
        if crate::kernel::assumptions::pointer_in_memory_range_shallow_with_facts(
            pointer,
            range,
            assumptions,
        ) {
            return Some(Self::Shallow);
        }
        // A wide range has the one membership rule the shallow check just
        // applied; the signed 32-bit index evidence below does not read it.
        if range.has_wide_bounds() {
            return None;
        }
        if let Some((index, mut guards)) = unsigned_index_in_range(pointer, range) {
            return guards
                .find(|guard| assumptions.exact_written_condition_value(guard) == Some(true))
                .map(|upper| Self::UnsignedIndexed { index, upper });
        }
        let index = pointer
            .shared_element_index_from_base_with_width(range.base(), range.element_width())?;
        let lower_condition = crate::kernel::assumptions::index_comparison(
            CompareRelation::LessEqual,
            range.start_operand(),
            index.operand_view(),
        );
        let upper_condition = crate::kernel::assumptions::index_comparison(
            CompareRelation::LessThan,
            index.operand_view(),
            range.end_operand(),
        );
        Some(Self::Indexed {
            index,
            lower: RangeBoundEvidence::for_true_condition(&lower_condition, assumptions)?,
            upper: RangeBoundEvidence::for_true_condition(&upper_condition, assumptions)?,
        })
    }
}

/// Whether `step` retires an allocation that the call retiring it had
/// already put inside its own write set: the edge is a
/// `ContractAllocationRetired` whose base, past any other retirements the
/// same call recorded, is a `CallHavoc` with a mutable range that covers every
/// byte of the allocation by structure.
///
/// Such an edge is transparent to a cell's value. It writes no byte; the only
/// reason a retirement ever stops a cell is that the callee may have freed the
/// allocation and let a later owner reuse its addresses, so a load after the
/// edge must not be named by a value from *before the call*. A byte of this
/// allocation cannot reach one: the havoc just below is inside the same call,
/// every such byte lies in one of its ranges, and a walk crosses a havoc only
/// on a proof that the cell misses every range. So the walk stops at the havoc
/// at the latest, and the name it gives is the call's post-call value, which is
/// exactly what the load reads. A byte outside the allocation is untouched by
/// the retirement in the first place.
///
/// Coverage is structural and assumption-free (the range starts at the
/// allocation's base pointer, and its byte count is the allocation's size or a
/// constant at least as large), so the answer is a property of the recorded
/// edges alone and may serve the naming walk. The work is one unit per edge
/// looked through, bounded by the retirements of one call.
pub(in crate::kernel) fn retirement_inside_its_call_havoc(step: &MemoryDerivation) -> bool {
    // A free a contract decides, `consumes allocation(p, n)` with nothing
    // returned, is the same edge as an undecided retirement here: every byte
    // it releases was the callee's, rewritten by the call's havoc.
    let (MemoryDerivation::ContractAllocationRetired {
        base,
        allocation_base,
        bytes,
    }
    | MemoryDerivation::HeapFreed {
        base,
        allocation_base,
        bytes,
    }) = step
    else {
        return false;
    };
    retired_allocation_inside_call_havoc(base, allocation_base, bytes.byte_operand())
}

/// Whether a retirement of `allocation_base[0..bytes]` taken from `base` may
/// keep `base`'s forget mark rather than marking itself forgotten from
/// `base` ([`SymbolicMemory::mark_forgotten_from`]).
///
/// The mark exists so a state that dropped knowledge cannot re-intern as
/// the one it forgot from, or as anything older. A retirement inside its
/// call's havoc ([`retirement_inside_its_call_havoc`]) is, for every cell
/// value, the same memory as that havoc's state: the dropped cells of the
/// allocation hold the havoc's post-call values, and the other dropped cells
/// are untouched. Keeping the havoc's mark is what makes the
/// content-addressed load names (the projections
/// `canonical_memory_for_pointer_load` interns, which carry the mark) agree
/// with the memory-DAG walk, which crosses such a retirement to the havoc.
///
/// Re-interning is still ruled out. The result carries the havoc's marker
/// block, whose identity is the call's fresh variable, so it cannot equal any
/// state from before the call. It can equal the havoc state itself only
/// when the retirement dropped nothing, and then the dropped edge lost
/// nothing either: the havoc, the next edge down, stops every cell and every
/// block question the retirement would have stopped for this allocation.
pub(in crate::kernel) fn retirement_keeps_its_call_havocs_forget_mark(
    base: &SharedMemory,
    allocation_base: &Address,
    bytes: MachineOperandView<'_>,
) -> bool {
    retired_allocation_inside_call_havoc(base, allocation_base, bytes)
}

/// The call havoc that retirements recorded from `base` belong to, if any.
/// A batch of them asks once: each only adds a step this walk passes over.
pub(in crate::kernel) fn call_havoc_retiring_from(
    base: &SharedMemory,
) -> Option<std::sync::Arc<MemoryDerivation>> {
    let mut current = base.clone();
    loop {
        crate::instrumentation::record_deterministic_work(1);
        let derivation = current.derivation()?;
        match derivation.as_ref() {
            // Retirements and claim records of the same call, which write
            // no byte the havoc did not.
            MemoryDerivation::ContractAllocationRetired { base, .. }
            | MemoryDerivation::HeapFreed { base, .. }
            | MemoryDerivation::ContractAllocationClaimsChanged { base } => current = base.clone(),
            MemoryDerivation::CallHavoc { .. } => return Some(derivation),
            _ => return None,
        }
    }
}

/// Whether `havoc`, found by [`call_havoc_retiring_from`], covers the block.
pub(in crate::kernel) fn call_havoc_covers_allocation(
    havoc: &MemoryDerivation,
    allocation_base: &Address,
    bytes: MachineOperandView<'_>,
) -> bool {
    matches!(havoc, MemoryDerivation::CallHavoc { mutable_ranges, .. }
    if mutable_ranges.iter().any(|range| {
        range_structurally_covers_allocation(range, allocation_base, bytes)
    }))
}

fn retired_allocation_inside_call_havoc(
    base: &SharedMemory,
    allocation_base: &Address,
    bytes: MachineOperandView<'_>,
) -> bool {
    call_havoc_retiring_from(base)
        .is_some_and(|havoc| call_havoc_covers_allocation(&havoc, allocation_base, bytes))
}

pub(in crate::kernel) fn range_structurally_covers_allocation(
    range: &MemoryRange,
    allocation_base: &Address,
    bytes: MachineOperandView<'_>,
) -> bool {
    // Structural identity of two byte counts: one interned root, or one
    // written word.
    let same = |left: MachineOperandView<'_>, right: MachineOperandView<'_>| match (left, right) {
        (MachineOperandView::Shared(left), MachineOperandView::Shared(right)) => left == right,
    };
    let (start, end) = range.retained_bounds();
    // A wide byte range `[0, n)` covers an allocation of exactly `n` bytes,
    // as an object of symbolic size is; other wide ranges are undecided by
    // this rule, which uses signed 32-bit indices.
    if range.has_wide_bounds() {
        return range.base() == allocation_base
            && range.element_width() == 1
            && start.operand_view().uint64_constant() == Some(0)
            && same(end.operand_view(), bytes);
    }
    if range.base() != allocation_base
        || start.operand_view().written_literal_bits() != Some((MachineIntegerType::Int32, 0))
    {
        return false;
    }
    let covered = range.loadable_byte_count();
    if same(covered.operand_view(), bytes) {
        return true;
    }
    // Both sizes constant: the range covers the allocation when it spans at
    // least as many bytes. A count that does not fit a non-negative `i32` is
    // not read as a size.
    match (
        signed_bitvector_constant(covered.operand_view()),
        signed_bitvector_constant(bytes),
    ) {
        (Some(covered), Some(bytes)) => bytes >= 0 && covered >= bytes,
        _ => false,
    }
}

/// Compare just the two paths back to their nearest common state. Arena
/// ids decrease on every edge, so walking the newer endpoint finds that
/// common ancestor without inspecting its history. Every hop carries the
/// same local typed certificate as an ordinary read-preservation query.
pub(in crate::kernel) fn join_read_agreement(
    base: &SharedMemory,
    incoming: &SharedMemory,
    pointer: &Address,
    bytes: u32,
    evidence: &super::step_effect::Evidence<'_>,
) -> Option<(MemoryDagCell, MemoryDagCell)> {
    let mut left = base.clone();
    let mut right = incoming.clone();
    let mut left_path = Vec::new();
    let mut right_path = Vec::new();
    while left != right {
        crate::instrumentation::record_deterministic_work(1);
        let (current, path) = if left.arena_id() > right.arena_id() {
            (&mut left, &mut left_path)
        } else {
            (&mut right, &mut right_path)
        };
        let _lookup = CellLookupGuard::enter(current, pointer)?;
        let derivation = current.derivation()?;
        let super::step_effect::StepEffect::Separate(super::step_effect::Separation::Cell(
            justification,
        )) = super::step_effect::affects(
            &derivation,
            current,
            super::TrackedResource::Cell {
                pointer,
                bytes: bytes.into(),
            },
            evidence,
        )
        else {
            return None;
        };
        if !justification.is_typed() {
            return None;
        }
        path.push(MemoryDagHop {
            derived: current.clone(),
            derivation: derivation.clone(),
            justification,
        });
        *current = derivation.base().clone();
    }
    Some((
        MemoryDagCell::Unwritten {
            node: left,
            path: left_path,
        },
        MemoryDagCell::Unwritten {
            node: right,
            path: right_path,
        },
    ))
}

#[cfg(test)]
mod wide_range_reader_tests {
    use super::*;
    #[test]
    fn a_record_member_access_has_to_fit_to_its_last_byte() {
        let base = Address::symbolic(Variable(984_310)).offset_by_int32_elements(
            crate::kernel::test_terms::view(&crate::kernel::test_terms::int32_var(Variable(
                984_311,
            ))),
        );
        let range = MemoryRange::new_with_element_width(
            base.clone(),
            &crate::kernel::test_terms::int32_literal(0u32),
            &crate::kernel::test_terms::int32_literal(1u32),
            16,
        );
        let facts = PureFactContext::new();
        let covered = |at, bytes: u32| {
            let access = base.offset_by_bytes(at);
            let held = facts.access_held_by_range(&access, bytes.into(), &range);
            assert_eq!(
                held,
                AccessInRangeEvidence::for_access(&access, bytes, &range, &facts).is_some()
            );
            held
        };
        assert!(covered(8, 8));
        assert!(!covered(8, 9));
        assert!(covered(15, 1));
        assert!(!covered(15, 2));
        assert!(!covered(16, 1));
    }

    // A signed certificate is not reusable against a native range, even when
    // its base and the low words of its bounds agree.
    #[test]
    fn wide_ranges_refuse_signed_allocation_and_index_certificates() {
        let base = Address::symbolic(Variable(984_300));
        let wide = MemoryRange::new_wide(
            base.clone(),
            &crate::kernel::test_terms::uint64_literal(0),
            &crate::kernel::test_terms::uint64_literal(1 << 33),
            4,
        );
        let facts = PureFactContext::new();
        let signed_index = crate::kernel::test_terms::binary_root!(
            Int32,
            Add,
            crate::kernel::test_terms::int32_var(Variable(984_301)),
            crate::kernel::test_terms::int32_var(Variable(984_302)),
        );
        let signed_access =
            base.offset_by_elements(crate::kernel::MachineOperandView::Shared(&signed_index), 4);
        assert!(PointerInRangeEvidence::for_pointer(&signed_access, &wide, &facts).is_none());
        assert!(!range_structurally_covers_allocation(
            &wide,
            &base,
            crate::kernel::MachineOperandView::Shared(&crate::kernel::KernelTerm::int32_literal(4))
        ));
    }
}

#[cfg(test)]
mod borrowed_range_frame_tests {
    use super::*;
    use crate::kernel::borrows::{BorrowBinding, BorrowLedger};
    use crate::kernel::{Proposition, PureFactContext, Variable};

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/resource_tracker/cell_source/borrowed_range_frame_tests.rs"
        );
    }
}

#[cfg(test)]
mod separated_range_frame_tests {
    use super::*;
    use crate::kernel::{Proposition, PureFactContext, Variable};

    fn model_start_frame() -> (
        Address,
        Address,
        Address,
        SharedMemory,
        PureFactContext,
        Vec<Proposition>,
    ) {
        use crate::kernel::test_terms::{binary_root, conditions, int32_literal, int32_var};
        let word = |id| int32_var(Variable(id));
        let start = word(9_941_001);
        let loaded_start = word(9_941_002);
        let end = word(9_941_003);
        let index = word(9_941_004);
        let model_index = binary_root!(Int32, Add, start.clone(), index.clone());
        let actual_index = binary_root!(Int32, Add, loaded_start.clone(), index);
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let data = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scaled_int32_node(word(9_941_005), 4),
        );
        let backing = MemoryRange::new(data.clone(), &start, &end);
        let descriptor = crate::kernel::test_terms::int32_literal_range(field.clone(), 0, 4);
        let facts = vec![
            Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(backing)),
                right: Box::new(Resource::Memory(descriptor)),
            },
            Proposition::condition_is(conditions::int32_equal(loaded_start, start.clone()), true),
            Proposition::condition_is(
                conditions::signed_less_equal(start.clone(), model_index.clone()),
                true,
            ),
            Proposition::condition_is(conditions::signed_less_than(model_index, end.clone()), true),
            Proposition::condition_is(conditions::signed_less_equal(int32_literal(0), start), true),
            Proposition::condition_is(
                conditions::signed_less_equal(end, int32_literal(1024)),
                true,
            ),
        ];
        let context = facts
            .iter()
            .cloned()
            .fold(PureFactContext::new(), PureFactContext::assume_proposition);
        let initial = SymbolicMemory::new();
        let before = crate::kernel::intern_memory_ref(&initial);
        let after = crate::kernel::intern_memory(initial.store(
            data.offset_by_elements(crate::kernel::MachineOperandView::Shared(&actual_index), 4),
            crate::kernel::test_terms::int32_literal_value(1),
        ));
        (
            Address::loaded_value(&before, &field),
            Address::loaded_value(&after, &field),
            field,
            before,
            context,
            facts,
        )
    }

    #[test]
    fn model_start_alias_frames_a_complete_pointer_read_only_with_its_premises() {
        let _session = crate::kernel::VerificationSession::enter();
        let (before, after, field, memory, context, facts) = model_start_frame();
        for missing in &facts[..4] {
            let without = facts
                .iter()
                .filter(|fact| *fact != missing)
                .cloned()
                .fold(PureFactContext::new(), PureFactContext::assume_proposition);
            assert!(
                !crate::kernel::memory_history::complete_pointer_reads_equal_across_frame(
                    &before, &after, &without
                ),
                "without {missing:?}"
            );
        }
        let partial = crate::kernel::intern_memory(memory.memory().clone().store(
            field.offset_by_bytes(4),
            crate::kernel::test_terms::int32_literal_value(2),
        ));
        let overwritten = Address::loaded_value(&partial, &field);
        assert!(
            !crate::kernel::memory_history::complete_pointer_reads_equal_across_frame(
                &before,
                &overwritten,
                &context
            ),
            "a four-byte store into the upper pointer half cannot preserve an eight-byte read"
        );
    }

    #[test]
    fn a_call_must_clear_the_entire_abstract_object() {
        use crate::kernel::{ProgramType, TypeParameterName, Variable};
        let _session = crate::kernel::VerificationSession::enter();
        let read = Address::symbolic(Variable(19));
        let write =
            crate::kernel::test_terms::int32_literal_range(Address::symbolic(Variable(21)), 0, 1);
        let t = TypeParameterName::intern("T");
        let object = |ty| MemoryRange::access(read.clone(), ProgramType::Parameter(ty));
        let separate = |access| {
            PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(write.clone())),
                right: Box::new(Resource::Memory(access)),
            })
        };
        let whole = separate(object(t));
        let part = separate(crate::kernel::test_terms::int32_literal_range(
            read.clone(),
            0,
            1,
        ));
        let proves = |ty, facts: &PureFactContext| {
            crate::kernel::memory_history::writes_miss_object(
                std::slice::from_ref(&write),
                &object(ty),
                facts,
            )
        };
        assert!(proves(t, &whole));
        assert!(!proves(TypeParameterName::intern("U"), &whole));
        assert!(!proves(t, &part));
        assert!(!proves(t, &PureFactContext::new()));
        assert!(!crate::kernel::memory_history::writes_miss_object(
            &[write, object(t)],
            &object(t),
            &whole,
        ));
    }

    #[test]
    fn separated_read_start_does_not_frame_an_overlapping_wide_read() {
        let field = Address::new("separated-frame".into(), AddressOffset::constant(0));
        let backing =
            crate::kernel::test_terms::int32_literal_range(field.offset_by_bytes(8), 0, 1);
        let descriptor = crate::kernel::test_terms::int32_literal_range(field.clone(), 0, 2);
        let context = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(backing.clone())),
            right: Box::new(Resource::Memory(descriptor)),
        });
        let read = field.offset_by_bytes(4);
        let proof = typed_range_disjoint_from_pointer_evidence(&backing, &read, 4, &context)
            .expect("read [4, 8) is separated from mutable bytes [8, 12)");
        assert!(matches!(
            &proof,
            RangeDisjointFromPointerEvidence::ExactSeparationFact(_)
        ));
        // The start still belongs to the descriptor, but [4, 12) actually
        // overlaps the mutable footprint. Point membership cannot frame it.
        assert!(typed_range_disjoint_from_pointer_evidence(&backing, &read, 8, &context).is_none());
    }

    #[cfg(test)]
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/resource_tracker/cell_source/separated_range_frame_tests.rs"
        );
    }
}

#[cfg(test)]
mod unsigned_index_membership_tests {
    use super::*;
    use crate::kernel::{PureFactContext, Variable};

    /// `base[k]` for an unsigned 64-bit `k`, one byte per element.
    fn byte_at(base: &Address, index: Variable) -> Address {
        base.with_offset(crate::kernel::test_terms::scaled_int64_node(
            crate::kernel::test_terms::uint64_var(index),
            1,
            true,
        ))
    }

    fn below(index: Variable, end: u64) -> crate::kernel::StoredConditionTerm {
        crate::kernel::test_terms::conditions::written_comparison(
            MachineIntegerType::UInt64,
            CompareRelation::LessThan,
            [
                &crate::kernel::test_terms::uint64_var(index),
                &crate::kernel::test_terms::uint64_literal(end),
            ],
        )
    }

    fn bytes(base: &Address, end: u32) -> MemoryRange {
        crate::kernel::test_terms::int32_width_range(base.clone(), 0, end, 1)
    }

    #[test]
    fn a_guarded_unsigned_index_is_inside_the_range() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(984_400));
        let k = Variable(984_401);
        let read = byte_at(&base, k);
        let range = bytes(&base, 4);
        let (_, mut guards) = unsigned_index_in_range(&read, &range).unwrap();
        let upper = guards.next().unwrap();
        assert!(
            upper.root().is_some(),
            "unsigned range bound has a typed root"
        );
        let (format, relation, [left, right]) = upper.producer_view().comparison().unwrap();
        assert_eq!(
            (format, relation),
            (MachineIntegerType::UInt64, CompareRelation::LessThan)
        );
        assert_eq!(left.variable(), Some(&k));
        assert_eq!(
            right.written_literal_bits(),
            Some((MachineIntegerType::UInt64, 4))
        );

        let context = PureFactContext::new().assume_condition_field(below(k, 4), true);
        let membership = PointerInRangeEvidence::for_pointer(&read, &range, &context)
            .expect("k < 4 places base[k] in base[0..4]");
        assert!(matches!(
            &membership,
            PointerInRangeEvidence::UnsignedIndexed { upper: selected, .. }
                if selected.matches_written_field(&upper)
        ));
        // `k <= 3` is the same bound written inclusively.
        let inclusive = PureFactContext::new().assume_condition_field(
            crate::kernel::test_terms::conditions::written_comparison(
                MachineIntegerType::UInt64,
                CompareRelation::LessEqual,
                [
                    &crate::kernel::test_terms::uint64_var(k),
                    &crate::kernel::test_terms::uint64_literal(3),
                ],
            ),
            true,
        );
        assert!(PointerInRangeEvidence::for_pointer(&read, &range, &inclusive).is_some());
    }

    #[test]
    fn an_index_bounded_past_the_end_is_refused() {
        let base = Address::symbolic(Variable(984_410));
        let k = Variable(984_411);
        let read = byte_at(&base, k);
        let range = bytes(&base, 4);
        // `k < 5` allows `k == 4`, one past the range.
        let context = PureFactContext::new().assume_condition_field(below(k, 5), true);
        assert!(PointerInRangeEvidence::for_pointer(&read, &range, &context).is_none());
    }

    #[test]
    fn an_index_on_another_base_is_refused() {
        let base = Address::symbolic(Variable(984_420));
        let other = Address::symbolic(Variable(984_421));
        let k = Variable(984_422);
        let range = bytes(&base, 4);
        let context = PureFactContext::new().assume_condition_field(below(k, 4), true);
        // `other[k]` is not `base[k]` however `k` is bounded.
        let elsewhere = byte_at(&other, k);
        assert!(PointerInRangeEvidence::for_pointer(&elsewhere, &range, &context).is_none());
        assert!(
            PointerInRangeEvidence::for_pointer(&byte_at(&base, k), &range, &context).is_some(),
            "base[k] is inside"
        );
        // One block at another origin is another base too: `base + 8 + k`.
        let shifted_base = base.offset_by_bytes(8);
        let shifted = base.with_offset(AddressOffset::raw_add(
            shifted_base.offset.clone(),
            byte_at(&base, k).offset.clone(),
        ));
        assert!(PointerInRangeEvidence::for_pointer(&shifted, &range, &context).is_none());
    }

    #[test]
    fn a_signed_or_wider_element_index_is_refused() {
        let base = Address::symbolic(Variable(984_430));
        let k = Variable(984_431);
        let range = bytes(&base, 4);
        let context = PureFactContext::new().assume_condition_field(below(k, 4), true);
        let signed = base.with_offset(crate::kernel::test_terms::scaled_int64_node(
            crate::kernel::test_terms::uint64_var(k),
            1,
            false,
        ));
        assert!(unsigned_index_in_range(&signed, &range).is_none());
        // Four-byte elements of a one-byte range: the scale is not the
        // range's element width.
        let wide = base.with_offset(crate::kernel::test_terms::scaled_int64_node(
            crate::kernel::test_terms::uint64_var(k),
            4,
            true,
        ));
        assert!(unsigned_index_in_range(&wide, &range).is_none());
        assert!(PointerInRangeEvidence::for_pointer(&wide, &range, &context).is_none());
    }

    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/resource_tracker/cell_source/unsigned_index_membership_tests.rs"
        );
    }
}

#[cfg(test)]
mod empty_range_frame_tests {
    use super::*;
    use crate::kernel::OffsetTree;

    #[test]
    fn empty_frames_cover_every_access_width_but_not_nonempty_ranges() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(9_951_000));
        let bound = crate::kernel::test_terms::int32_var(Variable(9_951_001));
        let wide_bound = crate::kernel::test_terms::uint64_var(Variable(9_951_001));
        let context = PureFactContext::new();
        let ranges = [
            MemoryRange::new(base.clone(), &bound, &bound),
            MemoryRange::new_wide(base.clone(), &wide_bound, &wide_bound, 4),
        ];
        let nonempty = [
            crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 1),
            MemoryRange::new_wide(
                base.clone(),
                &crate::kernel::test_terms::uint64_literal(0),
                &crate::kernel::test_terms::uint64_literal(1),
                4,
            ),
        ];
        for (empty, changed) in ranges.iter().zip(&nonempty) {
            for bytes in [1, 4, 8, 16] {
                let proof =
                    typed_range_disjoint_from_pointer_evidence(empty, &base, bytes, &context)
                        .expect("an empty footprint cannot change any bytes");
                assert!(matches!(proof, RangeDisjointFromPointerEvidence::Empty));
                assert!(
                    typed_range_disjoint_from_pointer_evidence(changed, &base, bytes, &context,)
                        .is_none()
                );
            }
        }
    }

    /// A byte range can start 2^31 below its base, so its start relative to a
    /// pointer after that base may not fit in 32 bits. The wrapped sum is
    /// positive, but the range does not begin after the pointer.
    #[test]
    fn a_forward_offset_that_wraps_does_not_place_a_byte_range_after_the_pointer() {
        let _session = crate::kernel::VerificationSession::enter();
        let offset = crate::kernel::test_terms::int32_var_offset(Variable(9_951_010), 1);
        let pointer = Address::symbolic(Variable(9_951_011)).with_offset(offset.clone());
        let base = pointer.with_offset(crate::kernel::AddressOffset::raw_add(
            offset,
            crate::kernel::AddressOffset::constant(-1),
        ));
        let context = PureFactContext::new();
        let proof = |start: i32, end: i32| {
            let word = |value: i32| crate::kernel::test_terms::int32_literal(value as u32);
            let range =
                MemoryRange::new_with_element_width(base.clone(), &word(start), &word(end), 1);
            typed_range_disjoint_from_pointer_evidence(&range, &pointer, 1, &context)
        };
        assert!(proof(i32::MIN, 10).is_none());
        assert!(proof(-4, 10).is_none());
        assert!(proof(1, 10).is_none());
        assert!(proof(2, 10).is_some());
    }

    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/resource_tracker/cell_source/empty_range_frame_tests.rs"
        );
    }
}

#[cfg(test)]
mod shared_range_bound_evidence_tests {
    use super::*;

    #[test]
    fn range_bounds_retain_shared_sources_and_checked_successor_links() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable =
            |n| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(n));
        let product = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Multiply,
            [variable(994101), variable(994102)],
        );
        let next = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [product.clone(), KernelTerm::machine_word(format, 1)],
        );
        let observed = SharedMachineIntegerTerm::from_shared(format, product.clone()).unwrap();
        let compare = |a, b| {
            crate::kernel::IntegerComparisonOperator::LessThan.condition(
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, a).unwrap()),
                IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, b).unwrap()),
            )
        };
        let goal = compare(variable(994103), variable(994104));
        for successor in [false, true] {
            let first = Proposition::condition_is(
                compare(
                    variable(994103),
                    if successor {
                        next.clone()
                    } else {
                        product.clone()
                    },
                ),
                true,
            );
            let second =
                Proposition::condition_is(compare(product.clone(), variable(994104)), true);
            let exports = KernelTermExport::machine_export_count();
            let facts = PureFactContext::new()
                .assume_proposition(first.clone())
                .assume_proposition(second.clone());
            let evidence =
                RangeBoundEvidence::for_true_condition(&goal, &facts).expect("shared range path");
            assert_eq!(
                matches!(evidence, RangeBoundEvidence::StrictUpperViaSuccessor { .. }),
                successor
            );
            for source in [first, second] {
                // Either premise alone does not bound the goal.
                let alone = PureFactContext::new().assume_proposition(source);
                assert!(RangeBoundEvidence::for_true_condition(&goal, &alone).is_none());
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(!observed.has_boxed_operand());
        }
    }
    mod scaling_tests {
        include!(
            "../../scaling_tests/kernel/resource_tracker/cell_source/shared_range_bound_evidence_tests.rs"
        );
    }
}
