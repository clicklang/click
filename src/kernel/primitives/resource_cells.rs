//! Storage exposed by one memory clause of a resource definition.
use super::*;

/// The declaration supplies the cell types and physical layout. The body
/// evaluation supplies the address and bounds at this particular opening.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub(crate) struct ResourceCellLayout {
    pub(crate) element_type: ProgramType,
    pub(crate) field_count: Option<u32>,
    pub(crate) fields: Option<Arc<[(u32, ProgramType, u32)]>>,
    pub(crate) plain_integer: bool,
}

impl ResourceCellLayout {
    pub(crate) fn name_range(
        &self,
        mut memory: SymbolicMemory,
        naming_point: &ProgramPoint,
        range: &MemoryRange,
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
                    memory = memory.materialize_cell_at(pointer, field_type, naming_point);
                }
            }
            return memory;
        }
        // Only signed constant spans have the bounded cell-materialization rule.
        let Some((start, end)) = range.int32_bounds() else {
            return memory;
        };
        let (Some((crate::kernel::MachineIntegerType::Int32, start)), Some(end)) = (
            start.written_literal_bits(),
            crate::kernel::MachineOperandView::from(end).written_word32(),
        ) else {
            return memory;
        };
        let start = constant_u32(start);
        if end < start {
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
                        let storage_type = if matches!(ty, ProgramType::FunctionPointer(_)) {
                            ProgramType::Int32
                        } else {
                            ty
                        };
                        memory = memory.materialize_cell_at(pointer, storage_type, naming_point);
                    }
                }
            }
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
        let run_type = if !segment_type.is_pointer()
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
        if point_named && end == 1 {
            return memory.materialize_entry_integer_cell_at(range.base().clone(), naming_point);
        }
        if run_type.byte_width() <= element_width {
            let indexed_pointer_field = run_type.is_object_pointer()
                && start == 0
                && end == 1
                && naming_point
                    .indexed_typed_version(range.base(), run_type)
                    .is_some();
            let point_named_float = crate::kernel::KernelFloatType::from_program_type(run_type)
                .is_some()
                && naming_point.has_certified_read_view();
            let source = if point_named_float
                || indexed_pointer_field
                || naming_point
                    .entry_cell_version(range.base(), run_type)
                    .is_some()
            {
                naming_point.clone()
            } else {
                // Named by the memory, as a legacy read is, and recording the
                // point the cells are read at.
                crate::kernel::ProgramPoint::read_at(naming_point.shared_memory(), naming_point)
            };
            match memory.with_named_cell_run(
                range.base().clone(),
                element_width,
                run_type,
                start,
                end,
                source,
            ) {
                Ok(seeded) => return seeded,
                Err(unchanged) => memory = unchanged,
            }
        }
        for index in start..end {
            let pointer = range
                .base()
                .offset_by_elements(OldMachineTerm::constant(index), element_width);
            if memory.cells.contains_key(&pointer) {
                continue;
            }
            memory = memory.materialize_cell_at(pointer, run_type, naming_point);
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
    ) -> Self {
        let mut cells = cells.into_iter().peekable();
        if cells.peek().is_none() {
            return self.clone();
        }
        let point = self.program_point();
        self.naming_resource_cells_at(&point, cells)
    }

    pub(in crate::kernel) fn naming_resource_cells_at<'a>(
        &self,
        point: &ProgramPoint,
        cells: impl IntoIterator<Item = (&'a ResourceCellLayout, &'a MemoryRange)>,
    ) -> Self {
        let mut memory = self.memory().clone();
        for (layout, range) in cells {
            crate::instrumentation::record_deterministic_work(1);
            memory = layout.name_range(memory, point, range);
        }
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
