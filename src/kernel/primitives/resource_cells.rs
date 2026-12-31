//! Storage exposed by one memory clause of a resource definition.
use super::*;

/// The declaration supplies the cell types and physical layout. The body
/// evaluation supplies the address and bounds at this particular opening.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ResourceCellLayout {
    pub element_type: ProgramType,
    pub field_count: Option<u32>,
    pub fields: Option<Arc<[(u32, ProgramType, u32)]>>,
    pub plain_integer: bool,
    /// The gaps in each element, which the clause does not promise written.
    pub padding: Option<ObjectPadding>,
}

/// Names one cell of an opened body. Naming is not a write: a cell whose bytes
/// the facts place in unwritten storage under another pointer stays unnamed,
/// as `materialize_named_cell` leaves one placed there by its own spelling.
fn name_cell(
    memory: SymbolicMemory,
    pointer: Address,
    ty: ProgramType,
    naming_point: &ProgramPoint,
    beside: Option<&ResourceContext>,
    assumptions: &PureFactContext,
) -> SymbolicMemory {
    if crate::kernel::functions::cell_is_unwritten_through_an_alias(
        &memory,
        naming_point.path_link(),
        &pointer,
        ty,
        beside,
        assumptions,
    ) {
        return memory;
    }
    memory.materialize_cell_at(pointer, ty, naming_point)
}

impl ResourceCellLayout {
    /// `memory` with the clause's cells named and its padding unwritten.
    pub fn name_range(
        &self,
        memory: SymbolicMemory,
        naming_point: &ProgramPoint,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> SymbolicMemory {
        self.name_range_beside(None, memory, naming_point, range, assumptions)
    }

    /// The same for a clause of a resource owned `beside` these resources,
    /// which therefore hold none of its bytes.
    pub fn name_range_beside(
        &self,
        beside: Option<&ResourceContext>,
        memory: SymbolicMemory,
        naming_point: &ProgramPoint,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> SymbolicMemory {
        let memory = match &self.padding {
            Some(padding) => memory.with_range_padding(range, padding),
            None => memory,
        };
        self.name_cells(beside, memory, naming_point, range, assumptions)
    }

    fn name_cells(
        &self,
        beside: Option<&ResourceContext>,
        mut memory: SymbolicMemory,
        naming_point: &ProgramPoint,
        range: &MemoryRange,
        assumptions: &PureFactContext,
    ) -> SymbolicMemory {
        // A whole object of a symbolic layout, `[p, p + sizeof(S))`, has its
        // fields at their `offsetof` terms: each is observed as a concrete
        // object's is.
        if let Some(layout) = range.symbolic_object()
            && !range.has_holes()
        {
            for field in 0..layout.field_count() {
                // An embedded record holds no one cell.
                let Some(field_type) = layout.field_type(field) else {
                    continue;
                };
                let pointer = range.base().offset_by_layout(layout.field_offset(field));
                if !memory.cells.contains_key(&pointer) {
                    memory = name_cell(
                        memory,
                        pointer,
                        field_type,
                        naming_point,
                        beside,
                        assumptions,
                    );
                }
            }
            return memory;
        }
        // A whole value of an abstract type, `[p, p + sizeof(T))`, is one
        // cell of that type: its width is not a number, but it is read whole.
        if let Some(parameter) = range.parameter_object()
            && self.element_type == ProgramType::Parameter(parameter)
        {
            let pointer = range.base().clone();
            if !memory.cells.contains_key(&pointer) {
                memory = name_cell(
                    memory,
                    pointer,
                    self.element_type,
                    naming_point,
                    beside,
                    assumptions,
                );
            }
            return memory;
        }
        // Only signed constant spans have the bounded cell-materialization rule.
        if range.has_wide_bounds() {
            return memory;
        }
        let (start, end) = range.retained_bounds();
        let (Some((crate::kernel::MachineIntegerType::Int32, start)), Some(end)) = (
            start.operand_view().written_literal_bits(),
            end.operand_view().written_word32(),
        ) else {
            return memory;
        };
        let start = constant_u32(start);
        // A range that ends before it starts holds no cells, whichever way the
        // words are read: `0..-1` is not 4294967295 cells.
        if end < start || (end as i32) < (start as i32) {
            return memory;
        }

        // Observe complete typed fields. In particular, an eight-byte pointer read
        // cannot reuse two independently named four-byte integer observations.
        if let Some(fields) = &self.fields
            && start == 0
        {
            for &(offset, ty, length) in fields.iter() {
                let field = range.base().offset_by_bytes(offset);
                for index in 0..length {
                    let pointer = field.offset_by_bytes(
                        index
                            .checked_mul(ty.byte_width())
                            .expect("validated array field stride"),
                    );
                    if !memory.cells.contains_key(&pointer) {
                        let storage_type = if matches!(
                            ty,
                            ProgramType::Pointer(interned!(ProgramType::Function(_)))
                        ) {
                            ProgramType::Int32
                        } else {
                            ty
                        };
                        memory = name_cell(
                            memory,
                            pointer,
                            storage_type,
                            naming_point,
                            beside,
                            assumptions,
                        );
                    }
                }
            }
            return memory;
        }
        // A range of records describes ownership of storage. Only a
        // declaration with a layout above can name its individual cells.
        if self.element_type.is_aggregate() {
            return memory;
        }
        let element_width = range.element_width();
        let segment_type = self.element_type;
        // A scalar field's ownership span can include alignment padding. Its retained
        // declaration names only the actual scalar/array elements, not typed reads
        // of every word in that wider span.
        let (element_width, start, end) = if let Some(count) = self.field_count {
            let width = segment_type.byte_width();
            let Some(first_byte) = start.checked_mul(element_width) else {
                return memory;
            };
            let Some(end_byte) = end.checked_mul(element_width) else {
                return memory;
            };
            if !first_byte.is_multiple_of(width) {
                return memory;
            }
            let first = first_byte / width;
            let Some(last) = first.checked_add(count) else {
                return memory;
            };
            if last.checked_mul(width).is_none_or(|bytes| bytes > end_byte) {
                return memory;
            }
            (width, first, last)
        } else {
            (element_width, start, end)
        };
        // Keep typed reads at their physical stride. A narrower byte/word view
        // does not authorize overlapping whole-pointer observations.
        let run_type = if !segment_type.is_thin_pointer()
            || (segment_type.is_object_pointer() && segment_type.byte_width() <= element_width)
        {
            segment_type
        } else if element_width == 1 {
            ProgramType::UInt8
        } else {
            ProgramType::Int32
        };
        let point_named = self.plain_integer
            && start == 0
            && run_type == ProgramType::Int32
            && element_width == ProgramType::Int32.byte_width()
            && naming_point
                .entry_integer_version(range.base(), crate::kernel::LoadKind::Int32)
                .is_some();
        let element = |index| {
            range.base().offset_by_elements(
                crate::kernel::MachineOperandView::Shared(&KernelTerm::int32_literal(index)),
                element_width,
            )
        };
        // An entry cell or a run would name every element, so where one is
        // unwritten under another pointer the elements are named one by one.
        // The whole span is asked about once, before any element.
        let unwritten = |pointer: &Address, width: u32| {
            crate::kernel::functions::bytes_are_unwritten_through_an_alias(
                &memory,
                pointer,
                width,
                beside,
                assumptions,
            )
        };
        let one_by_one = start < end
            && memory.may_hold_unwritten_storage_for(&range.base().base)
            && unwritten(&element(start), (end - start).saturating_mul(element_width))
            && (start..end).any(|index| unwritten(&element(index), run_type.byte_width()));
        if point_named && end == 1 && !one_by_one {
            return memory.materialize_entry_integer_cell_at(range.base().clone(), naming_point);
        }
        if !one_by_one && run_type.byte_width() <= element_width {
            match memory.with_named_cell_run(
                range.base().clone(),
                element_width,
                run_type,
                start,
                end,
                naming_point.clone(),
            ) {
                Ok(seeded) => return seeded,
                Err(unchanged) => memory = unchanged,
            }
        }
        for index in start..end {
            let pointer = element(index);
            if memory.cells.contains_key(&pointer) {
                continue;
            }
            memory = name_cell(memory, pointer, run_type, naming_point, beside, assumptions);
        }
        memory
    }
}

impl ExecutionState {
    /// Name the selected body's ranges at this one program point. Each
    /// descriptor comes from the clause paired with its instantiated range.
    pub(in crate::kernel) fn naming_resource_cells<'a>(
        &self,
        cells: impl IntoIterator<Item = (&'a ResourceCellLayout, &'a MemoryRange)>,
        assumptions: &PureFactContext,
    ) -> Self {
        let mut cells = cells.into_iter().peekable();
        if cells.peek().is_none() {
            return self.clone();
        }
        let point = self.program_point();
        self.naming_resource_cells_at(&point, cells, assumptions)
    }

    pub(in crate::kernel) fn naming_resource_cells_at<'a>(
        &self,
        point: &ProgramPoint,
        cells: impl IntoIterator<Item = (&'a ResourceCellLayout, &'a MemoryRange)>,
        assumptions: &PureFactContext,
    ) -> Self {
        self.naming_resource_cells_beside(None, point, cells, assumptions)
    }

    /// The same for clauses of a resource owned `beside` these resources.
    pub(in crate::kernel) fn naming_resource_cells_beside<'a>(
        &self,
        beside: Option<&ResourceContext>,
        point: &ProgramPoint,
        cells: impl IntoIterator<Item = (&'a ResourceCellLayout, &'a MemoryRange)>,
        assumptions: &PureFactContext,
    ) -> Self {
        let mut memory = self.memory().clone();
        for (layout, range) in cells {
            crate::instrumentation::record_deterministic_work(1);
            memory = layout.name_range_beside(beside, memory, point, range, assumptions);
        }
        self.viewing_memory_at_point(memory)
    }

    /// This state seeing `memory`, which records more about the same program
    /// memory, at the point where it stands.
    pub(in crate::kernel) fn viewing_memory_at_point(&self, mut memory: SymbolicMemory) -> Self {
        let mut state = self.clone();
        let source = super::intern_memory_ref(self.memory());
        let view = super::intern_memory_ref(&memory);
        let path = std::mem::take(&mut state.state_at_mut().point);
        state.state_at_mut().point = path.with_materialized_view(&source, &view, true);
        memory.pending_steps = None;
        state.with_materialized_memory(memory)
    }
}

pub(in crate::kernel) fn resource_body_cells<'a>(
    specs: &'a [ResourceSpec],
    children: &'a [ResourceFact],
) -> impl Iterator<Item = (&'a ResourceCellLayout, &'a MemoryRange)> {
    specs
        .iter()
        .zip(children)
        .filter_map(|(spec, fact)| Some((spec.cell_layout.as_deref()?, fact.memory_range()?)))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A resource that owns one whole value of an abstract type,
    /// `[p, p + sizeof(T))`, exposes it as one cell of that type, so a read
    /// of `*p` in the same resource body, such as `T(*self)`, has a value.
    #[test]
    fn a_whole_abstract_value_is_named_as_one_cell() {
        let _session = crate::kernel::VerificationSession::enter();
        let parameter = TypeParameterName::intern("T");
        assert!(parameter.has_abstract_size());
        // An object reached through a pointer, as a box's is.
        let base = Address::new(
            AddressBase::Symbolic(crate::kernel::Variable(7)),
            AddressOffset::constant(0),
        );
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory);
        let range = MemoryRange::access(base.clone(), ProgramType::Parameter(parameter));
        let layout = ResourceCellLayout {
            element_type: ProgramType::Parameter(parameter),
            field_count: Some(1),
            fields: None,
            plain_integer: false,
            padding: None,
        };
        assert_eq!(range.parameter_object(), Some(parameter));
        let named = layout.name_range(memory, &point, &range, &PureFactContext::new());
        assert!(named.known_value(&base).is_some());
    }

    /// A view of a whole abstract value permits reading it, and no write to
    /// it or read of a value of another type.
    #[test]
    fn a_view_of_a_whole_abstract_value_permits_reading_it() {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::new(
            AddressBase::Symbolic(crate::kernel::Variable(7)),
            AddressOffset::constant(0),
        );
        let object = |name| {
            let ty = ProgramType::Parameter(TypeParameterName::intern(name));
            MemoryRange::access(base.clone(), ty)
        };
        let resources = crate::kernel::ResourceContext::new()
            .unchecked_with_fact(ResourceFact::view_memory(object("T")));
        let facts = crate::kernel::PureFactContext::new();
        assert!(resources.permits_object_access(&object("T"), false, &facts));
        assert!(!resources.permits_object_access(&object("T"), true, &facts));
        assert!(!resources.permits_object_access(&object("U"), false, &facts));
    }

    /// Names the bytes `pointer[0..count]`.
    fn name_bytes(
        point: &ProgramPoint,
        memory: &SymbolicMemory,
        pointer: &Address,
        count: u32,
        assumptions: &PureFactContext,
    ) -> SymbolicMemory {
        let range = crate::kernel::test_terms::int32_width_range(pointer.clone(), 0, count, 1);
        let layout = ResourceCellLayout {
            element_type: ProgramType::UInt8,
            field_count: None,
            fields: None,
            plain_integer: false,
            padding: None,
        };
        layout.name_range(memory.clone(), point, &range, assumptions)
    }

    /// A pointer whose block says nothing of where it points, as a loaded one's.
    fn unplaced_pointer(id: u64) -> Address {
        Address::new(
            AddressBase::Symbolic(crate::kernel::Variable(id)),
            AddressOffset::constant(0),
        )
    }

    fn stating_equal(facts: PureFactContext, left: &Address, right: &Address) -> PureFactContext {
        facts.assume_condition(
            crate::kernel::StoredConditionTerm::address_equal(left, right),
            true,
        )
    }

    /// A later `fold` compares the names, so an equality that places no cell
    /// in unwritten storage must not change how any is named.
    #[test]
    fn an_equality_to_written_storage_names_the_same_cells() {
        let _session = crate::kernel::VerificationSession::enter();
        let [pointer, other] = [933_000, 933_001].map(unplaced_pointer);
        let memory = SymbolicMemory::new();
        let point = ProgramPoint::starting_at(&memory);
        let plain = name_bytes(&point, &memory, &pointer, 4, &PureFactContext::new());
        assert_eq!(plain.cells.runs().count(), 1);
        for named in [pointer.clone(), pointer.offset_by_bytes(1)] {
            let facts = stating_equal(PureFactContext::new(), &named, &other);
            let named = name_bytes(&point, &memory, &pointer, 4, &facts);
            assert_eq!(named.cells, plain.cells);
        }
    }

    /// The range starts below, at and above the pointer it is spelled from.
    #[test]
    fn an_equality_to_unwritten_storage_leaves_that_cell_unnamed() {
        let _session = crate::kernel::VerificationSession::enter();
        let [pointer, unwritten] = [933_010, 933_011].map(|id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(crate::kernel::Variable(id)),
            )
        });
        let memory = SymbolicMemory::new().with_uninitialized_object(unwritten.clone(), 1);
        let point = ProgramPoint::starting_at(&memory);
        for start in [-3, -1, 0, 2] {
            let start = pointer.with_offset(AddressOffset::add(
                pointer.offset.clone(),
                AddressOffset::constant(start),
            ));
            let plain = name_bytes(&point, &memory, &start, 4, &PureFactContext::new());
            for byte in 0..4 {
                let byte = start.offset_by_bytes(byte);
                assert!(plain.known_value(&byte).is_some());
                let facts = stating_equal(PureFactContext::new(), &byte, &unwritten);
                let named = name_bytes(&point, &memory, &start, 4, &facts);
                assert!(named.known_value(&byte).is_none(), "{byte:?}");
            }
        }
    }

    mod scaling_tests {
        use super::*;
        include!("../../scaling_tests/kernel/primitives/resource_cells.rs");
    }
}
