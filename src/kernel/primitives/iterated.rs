//! Iterated guarded ownership: one resource fact for a bounded family of
//! element ranges, each held exactly when a guard cell says so.
//!
//! `forall (k: int32) where lo <= k and k < hi { if g[k] == v { owns
//! base[s * k + a..s * k + b]; } }` in a resource body lowers to one
//! [`IteratedMemory`]. The fact is never enumerated: every question about one
//! element is answered from the index's range membership and the guard cell's
//! value at that index, read from the current memory.
//!
//! The fact denotes the separating conjunction, over every index `k` in
//! `lo..hi` that is not a hole, of `base[s * k + a..s * k + b]` when the guard
//! holds at `k` and of nothing when it does not. Every held fact's scaled
//! indices fit in `int32` ([`IteratedMemory::index_bound_facts`]): the
//! whole-clause fold that forms a fact requires it. A hole is an index whose
//! element an indexed `unfold` exposed or whose guard a C store has just
//! changed from false; the fact makes no claim about a hole. The checked
//! operations that change holes, and the store rule that keeps the guard
//! honest while the fact is held, are in `crate::kernel::iterated`.

use super::*;

/// The guard cell array and the comparison that selects an index.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct IteratedGuard {
    /// Address of the guard cell at index 0.
    pub(in crate::kernel) base: Address,
    /// The C type of one guard cell (its loads are read at this type).
    pub(in crate::kernel) cell_type: ProgramType,
    /// The byte width of one guard cell.
    pub(in crate::kernel) cell_width: u32,
    /// `true` for `g[k] == value`, `false` for `g[k] != value`.
    pub(in crate::kernel) holds_when_equal: bool,
    pub(in crate::kernel) value: StoredMachineTerm,
}

/// The name of the resource definition whose clause formed a fact. It is
/// presentation only: two definitions that declare the same clause over the
/// same cells denote the same holding, so the label takes no part in
/// equality, ordering, or hashing (as `ExpressionLoadSource` does not).
#[derive(Clone, Debug)]
pub struct IteratedOwnerLabel(Arc<str>);

impl PartialEq for IteratedOwnerLabel {
    fn eq(&self, _other: &Self) -> bool {
        true
    }
}

impl Eq for IteratedOwnerLabel {}

impl std::hash::Hash for IteratedOwnerLabel {
    fn hash<H: std::hash::Hasher>(&self, _state: &mut H) {}
}

impl Ord for IteratedOwnerLabel {
    fn cmp(&self, _other: &Self) -> std::cmp::Ordering {
        std::cmp::Ordering::Equal
    }
}

impl PartialOrd for IteratedOwnerLabel {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// One held iterated-ownership fact.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct IteratedMemory {
    /// The resource definition whose body declared the clause the fact was
    /// formed from, for diagnostics only.
    pub(in crate::kernel) owner: IteratedOwnerLabel,
    /// Address of element index 0's base (the clause's `base`).
    pub(in crate::kernel) element_base: Address,
    /// Byte width of one logical element of `base`.
    pub(in crate::kernel) element_width: u32,
    /// Element `k` covers `base[stride * k + start_offset..stride * k +
    /// end_offset]`; validation guarantees `0 < end_offset - start_offset <=
    /// stride`, so distinct indices never overlap.
    pub(in crate::kernel) stride: u32,
    pub(in crate::kernel) start_offset: i32,
    pub(in crate::kernel) end_offset: i32,
    pub(in crate::kernel) lower: StoredMachineTerm,
    pub(in crate::kernel) upper: StoredMachineTerm,
    pub(in crate::kernel) guard: IteratedGuard,
    /// The gaps in each `element_width` bytes of an element, which the clause
    /// does not promise written.
    pub(in crate::kernel) padding: Option<ObjectPadding>,
    /// The elements are held with no claim that their bytes are written.
    pub(in crate::kernel) uninitialized: bool,
    /// Indices about which the fact currently makes no claim, in the order
    /// they were opened. Only explicit proof steps and checked C stores add
    /// one, so the list is bounded by the proof's own operations.
    pub(in crate::kernel) holes: Arc<[StoredMachineTerm]>,
}

impl IteratedMemory {
    #[cfg(any(test, feature = "test-support"))]
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        owner: &str,
        element_base: Address,
        element_width: u32,
        stride: u32,
        start_offset: i32,
        end_offset: i32,
        lower: KernelTerm,
        upper: KernelTerm,
        guard: IteratedGuard,
    ) -> Option<Self> {
        Self::new_stored(
            owner,
            element_base,
            element_width,
            stride,
            start_offset,
            end_offset,
            StoredMachineTerm::new(MachineIntegerType::Int32, lower),
            StoredMachineTerm::new(MachineIntegerType::Int32, upper),
            guard,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new_stored(
        owner: &str,
        element_base: Address,
        element_width: u32,
        stride: u32,
        start_offset: i32,
        end_offset: i32,
        lower: StoredMachineTerm,
        upper: StoredMachineTerm,
        guard: IteratedGuard,
    ) -> Option<Self> {
        if stride == 0
            || element_width == 0
            || guard.cell_width == 0
            || end_offset <= start_offset
            || i64::from(end_offset) - i64::from(start_offset) > i64::from(stride)
        {
            return None;
        }
        Some(Self {
            owner: IteratedOwnerLabel(Arc::from(owner)),
            element_base,
            element_width,
            stride,
            start_offset,
            end_offset,
            lower,
            upper,
            guard,
            padding: None,
            uninitialized: false,
            holes: Arc::from(Vec::new()),
        })
    }

    pub fn with_padding(mut self, padding: Option<ObjectPadding>) -> Self {
        self.padding = padding;
        self
    }

    /// The same clause written `owns uninitialized(base[..])`.
    pub fn with_uninitialized(mut self, uninitialized: bool) -> Self {
        self.uninitialized = uninitialized;
        self
    }

    pub fn is_uninitialized(&self) -> bool {
        self.uninitialized
    }

    pub fn owner(&self) -> &str {
        &self.owner.0
    }

    pub fn element_base(&self) -> &Address {
        &self.element_base
    }

    pub fn element_width(&self) -> u32 {
        self.element_width
    }

    pub fn retained_bounds(&self) -> (&StoredMachineTerm, &StoredMachineTerm) {
        (&self.lower, &self.upper)
    }

    pub(crate) fn lower(&self) -> &StoredMachineTerm {
        &self.lower
    }

    pub(crate) fn upper(&self) -> &StoredMachineTerm {
        &self.upper
    }

    pub fn guard(&self) -> &IteratedGuard {
        &self.guard
    }

    pub fn holes(&self) -> &[StoredMachineTerm] {
        &self.holes
    }

    /// The element index expressed in the clause's range coordinates:
    /// `index * stride + offset` at `int32`.
    fn scaled(&self, index: MachineOperandView<'_>, offset: i32) -> StoredMachineTerm {
        let int32 = MachineIntegerType::Int32;
        let stride = KernelTerm::int32_literal(self.stride);
        let product = KernelTerm::machine_binary_folded(
            int32,
            MachineBinaryOp::Multiply,
            [index, MachineOperandView::Shared(&stride)],
        );
        let offset = KernelTerm::int32_literal(offset as u32);
        StoredMachineTerm::new(
            int32,
            KernelTerm::machine_binary_folded(
                int32,
                MachineBinaryOp::Add,
                [
                    MachineOperandView::Shared(&product),
                    MachineOperandView::Shared(&offset),
                ],
            ),
        )
    }

    /// An `int32`-indexed range of this fact's elements' width.
    fn int32_range(
        base: &Address,
        start: StoredMachineTerm,
        end: StoredMachineTerm,
        element_width: u32,
    ) -> MemoryRange {
        MemoryRange::from_bound_operands(
            base.clone(),
            start,
            end,
            element_width,
            RangeIndexKind::Int32,
        )
    }

    /// The memory range element `index` covers.
    pub fn element_range(&self, index: MachineOperandView<'_>) -> MemoryRange {
        Self::int32_range(
            &self.element_base,
            self.scaled(index, self.start_offset),
            self.scaled(index, self.end_offset),
            self.element_width,
        )
    }

    /// The memory range spanned by every element of `lo..hi`, when the
    /// elements tile it without gaps (`end_offset - start_offset ==
    /// stride`). This is the range whole-clause folding consumes and unfolding produces.
    pub(crate) fn covering_range(&self) -> Option<MemoryRange> {
        (i64::from(self.end_offset) - i64::from(self.start_offset) == i64::from(self.stride)).then(
            || {
                Self::int32_range(
                    &self.element_base,
                    self.scaled(self.lower.operand_view(), self.start_offset),
                    self.scaled(self.upper.operand_view(), self.start_offset),
                    self.element_width,
                )
            },
        )
    }

    /// A memory range containing every element of `lo..hi`: the covering
    /// range when the elements tile it, otherwise the span from the first
    /// element's start to the last element's end. An upper bound on the
    /// memory the fact can ever hold, whatever its guards and holes say.
    pub(crate) fn spanning_range(&self) -> MemoryRange {
        self.covering_range().unwrap_or_else(|| {
            Self::int32_range(
                &self.element_base,
                self.scaled(self.lower.operand_view(), self.start_offset),
                self.scaled(self.last_index().operand_view(), self.end_offset),
                self.element_width,
            )
        })
    }

    /// The range's last index, `upper - 1` at `int32`.
    pub(crate) fn last_index(&self) -> StoredMachineTerm {
        let one = KernelTerm::int32_literal(1);
        StoredMachineTerm::new(
            MachineIntegerType::Int32,
            KernelTerm::machine_binary_folded(
                MachineIntegerType::Int32,
                MachineBinaryOp::Subtract,
                [self.upper.operand_view(), MachineOperandView::Shared(&one)],
            ),
        )
    }

    /// The bounds under which no scaled index of the fact leaves `int32`:
    /// both `lower` and `upper` keep `stride * k + start_offset` and
    /// `stride * (k - 1) + end_offset` in range. Element, covering, and
    /// spanning ranges are `int32` ranges, so without these bounds two
    /// indices could name one element, or the covering range could be shorter
    /// than the elements it stands for. Forming a fact requires them, and a
    /// held fact supplies them. A bound every `int32` satisfies is omitted, so
    /// the one-cell element `base[k..k + 1]` has none.
    pub fn index_bound_facts(&self) -> Vec<Proposition> {
        let (minimum, maximum) = (i64::from(i32::MIN), i64::from(i32::MAX));
        let stride = i64::from(self.stride);
        let least = -(i64::from(self.start_offset) - minimum).div_euclid(stride);
        let greatest = (maximum - i64::from(self.end_offset)).div_euclid(stride) + 1;
        let at_most = |sides: [MachineOperandView<'_>; 2]| {
            Proposition::condition_is(
                StoredConditionTerm::word32_compare_views(
                    MachineIntegerType::Int32,
                    CompareRelation::LessEqual,
                    sides,
                ),
                true,
            )
        };
        let mut facts = Vec::new();
        for bound in [&self.lower, &self.upper] {
            let bound = bound.operand_view();
            if least > minimum {
                let least = KernelTerm::int32_literal(least as i32 as u32);
                facts.push(at_most([MachineOperandView::Shared(&least), bound]));
            }
            if greatest < maximum {
                let greatest = KernelTerm::int32_literal(greatest as i32 as u32);
                facts.push(at_most([bound, MachineOperandView::Shared(&greatest)]));
            }
        }
        facts
    }

    /// The address of the guard cell at `index`.
    pub(crate) fn guard_cell(&self, index: MachineOperandView<'_>) -> Address {
        self.guard
            .base
            .offset_by_elements(index, self.guard.cell_width)
    }

    /// The guard cells of every index in the range.
    pub fn guard_range(&self) -> MemoryRange {
        Self::int32_range(
            &self.guard.base,
            self.lower.clone(),
            self.upper.clone(),
            self.guard.cell_width,
        )
    }

    /// The immutable clause coordinates, independent of its open slots.
    pub(crate) fn without_holes(&self) -> Self {
        Self {
            holes: Arc::from([]),
            ..self.clone()
        }
    }

    pub fn with_hole(&self, index: StoredMachineTerm) -> Self {
        let mut holes = self.holes.to_vec();
        holes.push(index);
        Self {
            holes: Arc::from(holes),
            ..self.clone()
        }
    }

    pub(crate) fn without_hole_at(&self, position: usize) -> Self {
        let mut holes = self.holes.to_vec();
        holes.remove(position);
        Self {
            holes: Arc::from(holes),
            ..self.clone()
        }
    }

    /// The same fact with every term rewritten by `term` and every pointer by
    /// `pointer`. Substitution, canonicalization, and state rewriting use
    /// this so that every term the fact carries is visited exactly once.
    pub(crate) fn map_terms(
        &self,
        mut term: impl FnMut(&StoredMachineTerm) -> StoredMachineTerm,
        mut pointer: impl FnMut(&Address) -> Address,
    ) -> Self {
        Self {
            owner: self.owner.clone(),
            element_base: pointer(&self.element_base),
            element_width: self.element_width,
            stride: self.stride,
            start_offset: self.start_offset,
            end_offset: self.end_offset,
            lower: term(&self.lower),
            upper: term(&self.upper),
            guard: IteratedGuard {
                base: pointer(&self.guard.base),
                cell_type: self.guard.cell_type,
                cell_width: self.guard.cell_width,
                holds_when_equal: self.guard.holds_when_equal,
                value: term(&self.guard.value),
            },
            padding: self.padding.clone(),
            uninitialized: self.uninitialized,
            holes: self.holes.iter().map(term).collect::<Vec<_>>().into(),
        }
    }

    /// Every machine operand the fact carries, excluding pointer offsets.
    pub(crate) fn operand_roots(&self) -> impl Iterator<Item = &KernelTerm> {
        [&self.lower, &self.upper, &self.guard.value]
            .into_iter()
            .chain(self.holes.iter())
            .map(StoredMachineTerm::operand_root)
    }

    /// Both pointers the fact carries.
    pub(crate) fn pointers(&self) -> [&Address; 2] {
        [&self.element_base, &self.guard.base]
    }

    /// The two blocks the fact's denotation depends on.
    pub(crate) fn blocks(&self) -> [&AddressBase; 2] {
        [&self.element_base.base, &self.guard.base.base]
    }
}

impl IteratedGuard {
    #[cfg(any(test, feature = "test-support"))]
    pub fn new(
        base: Address,
        cell_type: ProgramType,
        cell_width: u32,
        holds_when_equal: bool,
        value: KernelTerm,
    ) -> Self {
        Self::new_stored(
            base,
            cell_type,
            cell_width,
            holds_when_equal,
            StoredMachineTerm::new(MachineIntegerType::Int32, value),
        )
    }
    pub fn new_stored(
        base: Address,
        cell_type: ProgramType,
        cell_width: u32,
        holds_when_equal: bool,
        value: StoredMachineTerm,
    ) -> Self {
        Self {
            base,
            cell_type,
            cell_width,
            holds_when_equal,
            value,
        }
    }

    pub fn base(&self) -> &Address {
        &self.base
    }

    pub fn holds_when_equal(&self) -> bool {
        self.holds_when_equal
    }

    pub fn value_operand(&self) -> MachineOperandView<'_> {
        self.value.operand_view()
    }
}

impl IteratedSpec {
    /// Every C expression the clause carries: the element base, the index
    /// bounds, the guard base, and the guard value.
    pub(crate) fn expressions(&self) -> [&ProgramExpression; 5] {
        [
            &self.element.base,
            &self.element.start,
            &self.element.end,
            &self.guard_base,
            &self.guard_value,
        ]
    }

    /// The same clause with every expression rewritten by `rewrite`.
    pub(crate) fn map_expressions(
        &self,
        mut rewrite: impl FnMut(&ProgramExpression) -> ProgramExpression,
    ) -> Self {
        Self {
            owner: self.owner.clone(),
            element: MemorySegment {
                base: rewrite(&self.element.base),
                start: rewrite(&self.element.start),
                end: rewrite(&self.element.end),
                element_width: self.element.element_width,
                uninitialized: self.element.uninitialized,
                value_runs: self.element.value_runs.clone(),
                guard: self.element.guard.clone(),
            },
            stride: self.stride,
            start_offset: self.start_offset,
            end_offset: self.end_offset,
            guard_base: rewrite(&self.guard_base),
            guard_cell_type: self.guard_cell_type,
            guard_cell_width: self.guard_cell_width,
            holds_when_equal: self.holds_when_equal,
            guard_value: rewrite(&self.guard_value),
        }
    }

    pub(crate) fn expressions_mut(&mut self) -> [&mut ProgramExpression; 5] {
        [
            &mut self.element.base,
            &mut self.element.start,
            &mut self.element.end,
            &mut self.guard_base,
            &mut self.guard_value,
        ]
    }
}
