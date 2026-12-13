use super::*;
use crate::kernel::{ExecutionValue, KernelTerm, MachineOperandView};

enum SelectedLoadCell {
    Stored(ExecutionValue),
    Unwritten,
}

pub(in crate::kernel) enum ResolvedMemoryLoad {
    Retained(KernelTerm),
    Native(OldMachineTerm),
}

impl ResolvedMemoryLoad {
    pub(in crate::kernel) fn operand(&self) -> MachineOperandView<'_> {
        match self {
            Self::Retained(root) => MachineOperandView::Shared(root),
            Self::Native(word) => MachineOperandView::Old(word),
        }
    }

    /// The resolved value as a written word, for written-word callers.
    // TODO(M5-delete): X; written-word load normalization in memory_history.
    pub(in crate::kernel) fn into_compatibility_word(self) -> Option<OldMachineTerm> {
        match self {
            Self::Retained(root) => MachineOperandView::Shared(&root)
                .try_written_predicate_operand()
                .ok()
                .map(std::borrow::Cow::into_owned),
            Self::Native(word) => Some(word),
        }
    }
}

impl PureFactContext {
    /// Decides whether two conditions are two forms of one fact that
    /// differ only in the memory states their load atoms carry.
    ///
    /// Sound because it is exact everywhere except at load atoms, and a pair
    /// of load atoms is accepted only when `memory_loads_proven_equal`
    /// proves the two loads denote the same value under these assumptions —
    /// which for differing states means proving the states agree at the
    /// loaded pointer. Structurally different conditions never match.
    pub fn conditions_equal_modulo_proven_states(
        &self,
        left: &StoredConditionTerm,
        right: &StoredConditionTerm,
    ) -> bool {
        if let (Some([a, b]), Some([c, d])) = (
            left.operand_view().written_pointer_values(),
            right.operand_view().written_pointer_values(),
        ) {
            let same_value =
                |a: &Pointer, b: &Pointer| {
                    self.pointer_provenance_match(a, b)
                    && (crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                        a.address(), b.address(), self,
                    ) || crate::kernel::memory_history::complete_pointer_reads_equal_across_frame(
                        a.address(), b.address(), self,
                    ))
                };
            return same_value(&a, &c) && same_value(&b, &d);
        }
        conditions_equal_with_load_atoms(left, right, &|left, right| {
            left.same_predicate_operand(right)
                || self.memory_load_operands_proven_equal(left, right)
        })
    }

    pub(in crate::kernel) fn offsets_equal_modulo_proven_states(
        &self,
        a: &AddressOffset,
        b: &AddressOffset,
    ) -> bool {
        offsets_equal_with_load_atoms(a, b, &|a, b| {
            a.same_predicate_operand(b) || self.memory_load_operands_proven_equal(a, b)
        })
    }

    pub(in crate::kernel) fn stored_conditions_equal_modulo_proven_states(
        &self,
        left: &StoredConditionTerm,
        right: &StoredConditionTerm,
    ) -> bool {
        if let (Some(left), Some(right)) = (
            left.is_pointer_equality().then_some(left),
            right.is_pointer_equality().then_some(right),
        ) {
            return self.conditions_equal_modulo_proven_states(left, right);
        }
        boolean_operands_equal_with_load_atoms(
            left.producer_view(),
            right.producer_view(),
            &|a, b| a.same_predicate_operand(b) || self.memory_load_operands_proven_equal(a, b),
        )
    }

    /// Like [`Self::conditions_equal_modulo_proven_states`], additionally
    /// accepting two loads of one pointer whose states the recorded memory
    /// DAG proves agree at that pointer under these assumptions, crossing
    /// call-havoc and store edges by the separation and ownership facts in
    /// this context. This is the checked replacement for load names that
    /// were once shared across such edges by a recording path's assumptions;
    /// it is reserved for target-selected candidates, not broad matching.
    pub(crate) fn conditions_equal_modulo_origin_unchanged(
        &self,
        left: &StoredConditionTerm,
        right: &StoredConditionTerm,
    ) -> bool {
        let (Some(left), Some(right)) = (
            left.is_pointer_equality().then_some(left),
            right.is_pointer_equality().then_some(right),
        ) else {
            return boolean_operands_equal_with_load_atoms(
                left.producer_view(),
                right.producer_view(),
                &|left, right| self.load_atoms_equal_modulo_origin_unchanged(left, right),
            );
        };
        if let (Some([a, b]), Some([c, d])) = (
            left.operand_view().written_pointer_values(),
            right.operand_view().written_pointer_values(),
        ) {
            let same_value =
                |a: &Pointer, b: &Pointer| {
                    self.pointer_provenance_match(a, b)
                    && (crate::kernel::reasoning::pointers_proven_equal_for_memory_resolution(
                        a.address(), b.address(), self,
                    ) || crate::kernel::memory_history::complete_pointer_reads_equal_across_frame(
                        a.address(), b.address(), self,
                    ))
                };
            return same_value(&a, &c) && same_value(&b, &d);
        }
        conditions_equal_with_load_atoms(left, right, &|left, right| {
            self.load_atoms_equal_modulo_origin_unchanged(left, right)
        })
    }

    pub(in crate::kernel) fn operands_equal_modulo_origin_unchanged(
        &self,
        format: MachineIntegerType,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        operands_equal_with_load_atoms(format, left, right, &|left, right| {
            self.load_atoms_equal_modulo_origin_unchanged(left, right)
        })
    }

    fn load_atoms_equal_modulo_origin_unchanged(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        // An explicitly held equality supplies authority for either reading.
        let word_read = |operand| {
            crate::kernel::eval::written_read_operand(operand)
                .is_some_and(|read| read.borrowed_identity().1.is_word32())
        };
        if word_read(left) && word_read(right) && self.int32_values_known_equal_views(left, right) {
            return true;
        }
        if left.same_predicate_operand(right) {
            return true;
        }
        // Check recorded edges before the broader search can apply its cache.
        if let (Some((_, left_pointer, left_kind)), Some((_, right_pointer, right_kind))) =
            (left.written_read_parts(), right.written_read_parts())
            && left_pointer == right_pointer
            && left_kind == right_kind
            && crate::kernel::memory_history::explicit_atomic_equality_from_memory_derivations_views(
                left, right, self,
            )
        {
            return true;
        }
        self.memory_load_operands_proven_equal(left, right)
    }

    pub(crate) fn proves_condition_exact(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        self.condition_facts.stored_value(condition) == Some(value)
    }

    /// Whether a fact proves `condition`, an equality of values of an
    /// abstract type, up to the states its loads read: a field the fact
    /// read at one state holds the same value at another that agrees at
    /// its address. Only the facts mentioning a variable of a load's
    /// address are candidates, since a matching fact loads the same one.
    pub(in crate::kernel) fn proves_algebraic_condition_modulo_states(
        &self,
        condition: &StoredConditionTerm,
        value: bool,
    ) -> bool {
        let Some([left, right]) = condition.producer_view().written_algebraic_equality() else {
            return false;
        };
        let mut variables = BTreeSet::new();
        for term in [left, right] {
            if let AlgebraicTermNode::MemoryLoad { pointer, .. } = &term.node {
                crate::kernel::reasoning::variable_collection::collect_pointer_bitvector_variables(
                    pointer,
                    &mut variables,
                );
            }
        }
        let Some(variable) = variables.first() else {
            return false;
        };
        self.condition_facts_mentioning_variable(*variable)
            .is_some_and(|mut facts| {
                facts.any(|(fact, fact_value)| {
                    fact_value == value
                        && boolean_operands_equal_with_load_atoms(
                            fact.producer_view(),
                            condition.producer_view(),
                            &load_atoms_equal_ignoring_memories,
                        )
                        && boolean_operands_equal_with_load_atoms(
                            fact.producer_view(),
                            condition.producer_view(),
                            &|a, b| {
                                a.same_predicate_operand(b)
                                    || self.memory_load_operands_proven_equal(a, b)
                            },
                        )
                })
            })
    }

    pub(in crate::kernel) fn memory_loads_proven_equal(
        &self,
        left: &OldMachineTerm,
        right: &OldMachineTerm,
    ) -> bool {
        self.memory_load_operands_proven_equal(left.into(), right.into())
    }

    pub(in crate::kernel) fn memory_load_operands_proven_equal(
        &self,
        left: MachineOperandView<'_>,
        right: MachineOperandView<'_>,
    ) -> bool {
        let checked_load_equality =
            |left: MachineOperandView<'_>, right: MachineOperandView<'_>| {
                let atomic = || {
                    let (Some(left), Some(right)) = (
                        crate::kernel::eval::written_read_operand(left),
                        crate::kernel::eval::written_read_operand(right),
                    ) else {
                        return false;
                    };
                    crate::kernel::memory_history::checked_recorded_atomic_load_equality(
                        left, right,
                    )
                };
                crate::kernel::memory_history::checked_origin_load_equality_views(left, right, self)
                    || atomic()
            };
        if checked_load_equality(left, right) {
            return true;
        }
        // Four-byte integer reads may use the int32 graph. Other read kinds
        // require checked load evidence or an exact resolved value.
        let is_four_byte_load = |load: MachineOperandView<'_>| {
            let kind = match load.variable() {
                Some(variable) => crate::kernel::registered_load_kind_for_variable(variable),
                None => load.read_kind(),
            };
            kind.is_some_and(LoadKind::is_word32)
        };
        let resolved_matches = |load: MachineOperandView<'_>,
                                resolved: &ResolvedMemoryLoad,
                                other: MachineOperandView<'_>| {
            let operand = resolved.operand();
            operand.same_predicate_operand(other)
                || (is_four_byte_load(load) && self.int32_values_known_equal_views(operand, other))
        };
        if let Some(resolved_left) = self.resolve_memory_load_operand(left) {
            if resolved_matches(left, &resolved_left, right) {
                return true;
            }
            // Two checked resolutions can expose an equality between their
            // values without equating either value to the other named read.
            if is_four_byte_load(left)
                && is_four_byte_load(right)
                && let Some(resolved_right) = self.resolve_memory_load_operand(right)
                && self.int32_values_known_equal_views(
                    resolved_left.operand(),
                    resolved_right.operand(),
                )
            {
                return true;
            }
            return matches!(resolved_left, ResolvedMemoryLoad::Native(word) if checked_load_equality(MachineOperandView::Old(&word), right));
        }
        if let Some(resolved_right) = self.resolve_memory_load_operand(right) {
            return resolved_matches(right, &resolved_right, left)
                || matches!(resolved_right, ResolvedMemoryLoad::Native(word) if checked_load_equality(left, MachineOperandView::Old(&word)));
        }
        false
    }

    #[cfg(test)]
    pub(in crate::kernel) fn resolve_memory_load_term(
        &self,
        term: &OldMachineTerm,
    ) -> Option<OldMachineTerm> {
        self.resolve_memory_load_operand(term.into())?
            .into_compatibility_word()
    }

    pub(in crate::kernel) fn resolve_memory_load_operand(
        &self,
        operand: MachineOperandView<'_>,
    ) -> Option<ResolvedMemoryLoad> {
        // A load variable resolves as the load it represents: the cell it reads
        // may be decided by this context's facts (a bound index proven
        // distinct from every stored cell) even though the variable was
        // created without them. The result is canonical so a resolution
        // to an earlier state's load compares by canonical form.
        let named = operand
            .variable()
            .and_then(crate::kernel::eval::registered_load_read_for_variable);
        let (point, pointer, kind) = match &named {
            Some(read) => read.written_read_parts(),
            None => operand.written_read_parts()?,
        };
        let selected = self.select_memory_load_cell(point, pointer, kind)?;
        let value = match selected {
            SelectedLoadCell::Stored(stored) => {
                if let Some(root) = kind.read_retained_integer_cell(&stored) {
                    return (!MachineOperandView::Shared(&root).same_predicate_operand(operand))
                        .then_some(ResolvedMemoryLoad::Retained(root));
                }
                kind.read_cell(&stored.into_native())?
            }
            SelectedLoadCell::Unwritten => Self::symbolic_memory_load_value(point, pointer, kind)?,
        };
        let value = match value.numeric_value().clone() {
            ProgramValue::PointerInteger(_) => unreachable!("numeric projection"),
            // A read decoded at an algebraic type resolves to the same
            // decoding at the state's own point.
            ProgramValue::Parameter(value) => match value.node {
                AlgebraicTermNode::MemoryLoad { point, pointer } => {
                    crate::kernel::KernelMemoryRead::at(point, &pointer).written_scalar(kind)
                }
                _ => return None,
            },
            ProgramValue::Bool(value) => value.old_form().clone(),
            // An integer cell resolves to its root, canonical when the
            // operand names a load, so a resolution to an earlier state's load
            // compares by canonical form without exporting the cell.
            value @ (ProgramValue::Int32(_)
            | ProgramValue::UInt32(_)
            | ProgramValue::Int8(_)
            | ProgramValue::UInt8(_)
            | ProgramValue::Int16(_)
            | ProgramValue::UInt16(_)
            | ProgramValue::Int64(_)
            | ProgramValue::UInt64(_)
            | ProgramValue::Int128(_)
            | ProgramValue::UInt128(_)) => {
                let (_, MachineOperandView::Shared(root)) = value.written_integer_operand()? else {
                    return None;
                };
                return resolved_root(root, named.as_ref(), operand);
            }
            ProgramValue::Void
            | ProgramValue::Pointer(_)
            | ProgramValue::Float32(_)
            | ProgramValue::Float64(_) => {
                return None;
            }
        };
        let value = if let Some(read) = named {
            // TODO(M5-delete): X; a written word is canonicalized as written.
            let canonical = crate::kernel::eval::canonical_term(&value);
            if MachineOperandView::Old(&canonical)
                .held_read_identity()
                .as_ref()
                .map(|(load, kind)| (load, *kind))
                == Some(read.borrowed_identity())
            {
                return None;
            }
            canonical
        } else {
            value
        };
        (!MachineOperandView::Old(&value).same_predicate_operand(operand))
            .then_some(ResolvedMemoryLoad::Native(value))
    }

    /// The value a `kind` read at `pointer` returns in `memory`: the cell
    /// proven at that address when it is exactly that read
    /// ([`LoadKind::reads_value`]), or else the read itself as a load term of
    /// the same kind, when no cell may alias it.
    #[cfg(test)]
    pub(in crate::kernel) fn resolve_memory_load_value(
        &self,
        point: &crate::kernel::ProgramPoint,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<ProgramValue> {
        match self.select_memory_load_cell(point, pointer, kind)? {
            SelectedLoadCell::Stored(value) => kind.read_cell(&value.into_native()),
            SelectedLoadCell::Unwritten => Self::symbolic_memory_load_value(point, pointer, kind),
        }
    }

    fn select_memory_load_cell(
        &self,
        point: &crate::kernel::ProgramPoint,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<SelectedLoadCell> {
        let seen_memory = point.seen_memory();
        let memory = seen_memory.memory();
        let byte_width = kind.byte_width();
        if let Some(value) = memory.known_retained_value(pointer) {
            return Some(SelectedLoadCell::Stored(value));
        }

        // The first cell, in pointer order, proven at `pointer` answers; short
        // of one, a cell neither proven there nor proven elsewhere leaves the
        // load unresolved. Runs use compact slot selection even for symbolic
        // indexes: an unresolved alias is not a reason to enumerate the array.
        let mut unresolved_alias = false;
        let mut first_equal = None;
        let normalized = std::cell::OnceCell::new();
        let consider =
            |cell_pointer: &Address,
             value: &ExecutionValue,
             first_equal: &mut Option<(Address, ExecutionValue)>| {
                if pointers_proven_distinct_for_memory_resolution(cell_pointer, pointer, self) {
                    return false;
                }
                if pointers_proven_equal_for_memory_resolution(cell_pointer, pointer, self) {
                    if first_equal
                        .as_ref()
                        .is_none_or(|(earlier, _)| cell_pointer < earlier)
                    {
                        *first_equal = Some((cell_pointer.clone(), value.clone()));
                    }
                    return true;
                }
                true
            };
        // A cell or run outside the load's alias candidates is in a block
        // proven distinct from it, which `consider` and
        // `run_slots_resolving_load` answer as elsewhere, so only the
        // candidates are asked. Each candidate asked, cell or run, is one
        // unit, independent of the run's logical element count.
        let candidates = crate::kernel::primitives::AliasCandidates::of_block(&pointer.base);
        for run in memory.cells.candidate_runs(&candidates) {
            crate::instrumentation::record_deterministic_work(1);
            match crate::kernel::reasoning::memory_resolution::run_slots_resolving_load(
                run, pointer,
            ) {
                Some((equal, unresolved)) => {
                    #[cfg(debug_assertions)]
                    if run.count() <= crate::kernel::primitives::CHECKED_RUN_SLOTS {
                        crate::instrumentation::uncharged_debug_check(|| {
                            let mut slot_equal = None;
                            let mut slot_unresolved = false;
                            for index in run.live_indexes() {
                                let cell_pointer = run.slot_pointer(index);
                                if pointers_proven_distinct_for_memory_resolution(
                                    &cell_pointer,
                                    pointer,
                                    self,
                                ) {
                                    continue;
                                }
                                if pointers_proven_equal_for_memory_resolution(
                                    &cell_pointer,
                                    pointer,
                                    self,
                                ) {
                                    slot_equal = slot_equal.or(Some(index));
                                } else {
                                    slot_unresolved = true;
                                }
                            }
                            assert_eq!(
                                (slot_equal, slot_unresolved && slot_equal.is_none()),
                                (equal, unresolved && equal.is_none()),
                                "a run's whole-run load resolution disagrees with its slots for {pointer:?} in {run:?}"
                            );
                        });
                    }
                    unresolved_alias |= unresolved;
                    if let Some(index) = equal {
                        let cell_pointer = run.slot_pointer(index);
                        if first_equal
                            .as_ref()
                            .is_none_or(|(earlier, _)| cell_pointer < *earlier)
                        {
                            first_equal = Some((cell_pointer, run.value(index).into()));
                        }
                    }
                }
                None => {
                    let (slots, _) =
                        crate::kernel::reasoning::memory_resolution::run_slots_equal_to_load(
                            run,
                            pointer,
                            &normalized,
                            self,
                        );
                    let selected = match slots {
                        crate::kernel::primitives::SlotSet::Elements(index, end)
                            if end == index + 1 =>
                        {
                            Some(index)
                        }
                        _ => None,
                    };
                    // A field/base alias may be known through recorded load
                    // identities rather than the exact alias index. Propose
                    // one slot from the constant offset difference, then ask
                    // the full pointer matcher about that candidate only.
                    let selected = selected.or_else(|| {
                        use crate::kernel::reasoning::memory_resolution::offset_atoms_and_constant;
                        let (_, read_shift) = offset_atoms_and_constant(&pointer.offset);
                        let (_, base_shift) = offset_atoms_and_constant(&run.base().offset);
                        let shift = read_shift.checked_sub(base_shift)?;
                        let stride = i64::from(run.element_width());
                        if stride <= 0 || shift < 0 || shift % stride != 0 {
                            return None;
                        }
                        let index = u32::try_from(shift / stride).ok()?;
                        (index < run.count()
                            && !run.holes().contains(index)
                            && pointers_proven_equal_for_memory_resolution(
                                &run.slot_pointer(index),
                                pointer,
                                self,
                            ))
                        .then_some(index)
                    });
                    if let Some(index) = selected.filter(|index| !run.holes().contains(*index)) {
                        let cell_pointer = run.slot_pointer(index);
                        if first_equal
                            .as_ref()
                            .is_none_or(|(earlier, _)| cell_pointer < *earlier)
                        {
                            first_equal = Some((cell_pointer, run.value(index).into()));
                        }
                    } else if !run.holes().covers_range(0, run.count()) {
                        // Keeping a possibly aliasing run unresolved is
                        // conservative. Only a whole-range separation proof
                        // permits falling through to an unrecorded load.
                        unresolved_alias |= crate::kernel::memory_history::typed_ranges_disjoint_from_pointer_evidence(
                            &[run.range()], pointer, byte_width, self,
                        ).is_none();
                    }
                }
            }
        }
        for (cell_pointer, value) in candidates.entries(memory.cells.concrete()) {
            crate::instrumentation::record_deterministic_work(1);
            let met = consider(cell_pointer, value.value(), &mut first_equal);
            unresolved_alias |= met
                && !first_equal
                    .as_ref()
                    .is_some_and(|(equal, _)| equal == cell_pointer);
        }
        if let Some((_, value)) = first_equal {
            return Some(SelectedLoadCell::Stored(value));
        }

        if unresolved_alias {
            return None;
        }

        if !memory.is_loadable_concretely(pointer, byte_width) {
            return None;
        }
        Some(SelectedLoadCell::Unwritten)
    }

    fn symbolic_memory_load_value(
        point: &crate::kernel::ProgramPoint,
        pointer: &Address,
        kind: LoadKind,
    ) -> Option<ProgramValue> {
        match kind {
            LoadKind::Int8 => Some(point.symbolic_int8_load(pointer)),
            LoadKind::UInt8 => Some(point.symbolic_uint8_load(pointer)),
            LoadKind::Int16 => Some(point.symbolic_int16_load(pointer)),
            LoadKind::UInt16 => Some(point.symbolic_uint16_load(pointer)),
            LoadKind::Int32 => Some(point.symbolic_int32_load(pointer)),
            LoadKind::UInt32 => Some(point.symbolic_uint32_load(pointer)),
            LoadKind::Bits64 => Some(point.symbolic_int64_load(pointer)),
            // A slice's count is read only with its slice
            // (`Pointer::slice_read`), never as a scalar of its own.
            LoadKind::SliceCount => None,
            // A value of algebraic type is its own decoding of the cell.
            LoadKind::Algebraic(parameter) => {
                Some(point.symbolic_algebraic_load(pointer, parameter))
            }
            LoadKind::Int128 => {
                point.symbolic_wide_integer_load(pointer, MachineIntegerType::Int128)
            }
            LoadKind::UInt128 => {
                point.symbolic_wide_integer_load(pointer, MachineIntegerType::UInt128)
            }
            LoadKind::Float32 | LoadKind::Float64 => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selected_alias_keeps_resolved_word_in_the_retained_arena() {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("resolved-typed-alias".into(), AddressOffset::constant(0));
        let alias = cell.with_offset(AddressOffset::scaled_int32_node(
            OldMachineTerm::var(Variable(3_108_200)),
            4,
        ));
        let value = KernelTerm::machine_word(MachineIntegerType::UInt32, u32::MAX.into());
        let memory = SymbolicMemory::new()
            .with_block("resolved-typed-alias", 8)
            .store_retained(cell.clone(), value.into());
        let point = ProgramPoint::starting_at(&memory).for_exact_read();
        let read = OldMachineTerm::read_named(point.clone(), alias.clone(), LoadKind::Int32);
        let empty = PureFactContext::new();
        assert!(empty.resolve_memory_load_operand((&read).into()).is_none());
        let facts =
            empty.assume_condition_field(StoredConditionTerm::address_equal(&alias, &cell), true);
        let exports = crate::kernel::KernelTermExport::machine_export_count();
        let shared = KernelTerm::scalar_read_descriptor(
            MachineIntegerType::Int32,
            &point,
            &alias,
            LoadKind::Int32,
        )
        .unwrap();
        for operand in [
            MachineOperandView::Old(&read),
            MachineOperandView::Shared(&shared),
        ] {
            let Some(ResolvedMemoryLoad::Retained(resolved)) =
                facts.resolve_memory_load_operand(operand)
            else {
                panic!("the exact alias should select a retained integer");
            };
            assert_eq!(
                MachineOperandView::Shared(&resolved).written_literal_bits(),
                Some((MachineIntegerType::Int32, u32::MAX.into()))
            );
        }
        assert!(!shared.has_cached_machine_leaf());
        assert!(facts.memory_loads_proven_equal(&read, &OldMachineTerm::constant(u32::MAX)));
        let held = WrittenMachineRead::from_word(read.clone())
            .expect("selected read")
            .integer_operand()
            .expect("integer read");
        assert!(facts.memory_load_operands_proven_equal(
            MachineOperandView::Shared(&held),
            MachineOperandView::Old(&OldMachineTerm::constant(u32::MAX)),
        ));
        assert!(!held.has_cached_machine_leaf());
        assert_eq!(
            crate::kernel::KernelTermExport::machine_export_count(),
            exports
        );
        assert!(
            facts
                .resolve_memory_load_operand(MachineOperandView::Old(&OldMachineTerm::read_named(
                    point,
                    alias,
                    LoadKind::UInt16,
                )))
                .is_none()
        );
    }

    #[test]
    fn resolved_terminal_narrow_reads_check_width_and_sign() {
        use MachineIntegerType::{Int8, Int16, UInt8, UInt16};

        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::new("retained-narrow-read".into(), AddressOffset::constant(0));
        let facts = PureFactContext::new();
        for (source, target, kind, refused_kind, bits) in [
            (Int8, UInt8, LoadKind::UInt8, LoadKind::UInt16, 255),
            (UInt8, Int8, LoadKind::Int8, LoadKind::Int16, 255),
            (Int16, UInt16, LoadKind::UInt16, LoadKind::UInt8, 65535),
            (UInt16, Int16, LoadKind::Int16, LoadKind::Int8, 65535),
        ] {
            let stored = KernelTerm::machine_word(source, bits);
            let memory = SymbolicMemory::new()
                .with_block("retained-narrow-read", 8)
                .store_retained(cell.clone(), stored.into());
            let point = ProgramPoint::starting_at(&memory).for_exact_read();
            let read = KernelTerm::scalar_read_descriptor(target, &point, &cell, kind).unwrap();
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let Some(ResolvedMemoryLoad::Retained(result)) =
                facts.resolve_memory_load_operand(MachineOperandView::Shared(&read))
            else {
                panic!("the paired signedness must decode the same cell");
            };
            assert_eq!(
                MachineOperandView::Shared(&result).written_literal_bits(),
                Some((target, bits))
            );
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
            assert!(!read.has_cached_machine_leaf());
            let refused_format = refused_kind.written_integer_format().unwrap();
            let wrong_width =
                KernelTerm::scalar_read_descriptor(refused_format, &point, &cell, refused_kind)
                    .unwrap();
            assert!(
                facts
                    .resolve_memory_load_operand(MachineOperandView::Shared(&wrong_width))
                    .is_none()
            );
        }
    }

    #[test]
    fn held_word_read_equality_accepts_named_raw_and_mixed_atoms() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::starting_at(
            &SymbolicMemory::new()
                .with_block("held-read-left", 4)
                .with_block("held-read-right", 4),
        )
        .for_exact_read();
        let read = |block: &str| {
            let pointer = Address::new(block.into(), AddressOffset::constant(0));
            let raw = OldMachineTerm::read_named(point.clone(), pointer, LoadKind::Int32);
            let (variable, _) = crate::kernel::eval::load_variable_for_term(&raw).unwrap();
            (OldMachineTerm::var(variable), raw)
        };
        let (left_name, left_raw) = read("held-read-left");
        let (right_name, right_raw) = read("held-read-right");
        let empty = PureFactContext::new();
        let held = empty.clone().assume_condition_field(
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&left_name),
                    crate::kernel::MachineOperandView::Old(&right_name),
                ],
            ),
            true,
        );
        // Distinct uninitialized cells have no store or frame evidence linking
        // them. Every representation must consume the explicitly held equality.
        for (label, left, right) in [
            ("named", &left_name, &right_name),
            ("raw", &left_raw, &right_raw),
            ("named/raw", &left_name, &right_raw),
            ("raw/named", &left_raw, &right_name),
        ] {
            assert!(
                !empty.load_atoms_equal_modulo_origin_unchanged(left.into(), right.into()),
                "unjustified equality for {label}",
            );
            assert!(
                held.int32_values_known_equal_views(
                    crate::kernel::MachineOperandView::Old(left),
                    crate::kernel::MachineOperandView::Old(right)
                ),
                "held graph authority missing for {label}",
            );
            assert!(
                held.load_atoms_equal_modulo_origin_unchanged(left.into(), right.into()),
                "held graph authority not consumed for {label}",
            );
        }
    }
}

/// A resolved integer cell's root: canonical when the operand names a load,
/// and none when it is that load itself or the operand already.
fn resolved_root(
    root: &KernelTerm,
    named: Option<&crate::kernel::WrittenMachineRead>,
    operand: MachineOperandView<'_>,
) -> Option<ResolvedMemoryLoad> {
    let root = match named {
        Some(read) => {
            let canonical = crate::kernel::eval::canonical_root(root);
            if MachineOperandView::Shared(&canonical)
                .held_read_identity()
                .as_ref()
                .map(|(load, kind)| (load, *kind))
                == Some(read.borrowed_identity())
            {
                return None;
            }
            canonical
        }
        None => root.clone(),
    };
    (!MachineOperandView::Shared(&root).same_predicate_operand(operand))
        .then_some(ResolvedMemoryLoad::Retained(root))
}
