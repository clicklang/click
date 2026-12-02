//! Exact read descriptions and the version identities used to compare them.
//!
//! A read names the producer's point, cell and kind. The version used for
//! comparisons can be selected independently without changing the exact read.

use super::*;

/// A borrowed view of the exact memory, address, and kind written in a read.
/// Constructing this view performs no version selection or registry lookup.
#[derive(Clone, Copy)]
pub(super) struct ScalarReadDescriptor<'a> {
    input: Option<&'a OldMachineTerm>,
    point: &'a ProgramPoint,
    pointer: &'a Address,
    kind: LoadKind,
}

impl<'a> ScalarReadDescriptor<'a> {
    pub(super) fn kind(self) -> LoadKind {
        self.kind
    }

    pub(super) fn lookup_key(self) -> (Load, LoadKind) {
        let load = match self.input {
            Some(OldMachineTerm::MemoryLoad(_, cell, _)) => cell.load().clone(),
            _ => Load::at(self.point.clone(), self.pointer),
        };
        (load, self.kind)
    }

    pub(super) fn memory(&self) -> &'a SharedMemory {
        self.point.shared_memory()
    }

    /// The read's own point, whose memory [`Self::memory`] is.
    pub(super) fn point(&self) -> &'a ProgramPoint {
        self.point
    }

    pub(super) fn address(&self) -> &'a Address {
        self.pointer
    }

    pub(super) fn narrow_bytes(&self) -> Option<u32> {
        match self.kind {
            LoadKind::Int8 | LoadKind::UInt8 => Some(1),
            LoadKind::Int16 | LoadKind::UInt16 => Some(2),
            _ => None,
        }
    }

    pub(super) fn new(point: &'a ProgramPoint, pointer: &'a Address, kind: LoadKind) -> Self {
        Self {
            point,
            pointer,
            kind,
            input: None,
        }
    }

    pub(super) fn from_term(term: &'a OldMachineTerm) -> Option<Self> {
        let (point, pointer, kind) = crate::kernel::MachineOperandView::Old(term).read_point()?;
        Some(Self {
            input: Some(term),
            ..Self::new(point, pointer, kind)
        })
    }

    fn written(self) -> std::borrow::Cow<'a, OldMachineTerm> {
        self.input.map_or_else(
            || {
                std::borrow::Cow::Owned(
                    crate::kernel::KernelMemoryRead::at(self.point.clone(), self.pointer)
                        .written_scalar(self.kind),
                )
            },
            std::borrow::Cow::Borrowed,
        )
    }

    fn holds_integer_arithmetic(self) -> bool {
        use crate::kernel::{KernelTermNode, MachineOperandView};
        let Some((format, word)) = self
            .point
            .memory()
            .cells
            .concrete()
            .get(self.address())
            .and_then(|cell| cell.value().machine())
        else {
            return false;
        };
        if format.format().bits() > 64
            || LoadKind::of_type(format.program_type()) != Some(self.kind)
        {
            return false;
        }
        match word {
            MachineOperandView::Old(term) => matches!(
                term,
                OldMachineTerm::RetainedBinary { .. } | OldMachineTerm::RetainedUnary(_)
            ),
            MachineOperandView::Shared(term) => matches!(
                term.node(),
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
            ),
        }
    }

    /// Only a read of this same cell, or a variable naming such a read, can
    /// select another version. Integer arithmetic keeps its operator when
    /// atomic loads are canonicalized, irrespective of its children.
    fn comparison_source(self, bits: &OldMachineTerm) -> Option<OldMachineTerm> {
        let original_pointer = self.address();
        let original_kind = self.kind;
        if !self.point.is_entry_read()
            && self.holds_integer_arithmetic()
            && (matches!(
                original_pointer.offset.view(),
                OffsetView::Constant(_) | OffsetView::Variable(_)
            ) || crate::kernel::memory_history::canonicalize_pointer_loads(original_pointer)
                == *original_pointer)
        {
            return None;
        }
        let canonical = crate::kernel::memory_history::canonicalize_atomic_loads(bits);
        let same_cell = |candidate: &OldMachineTerm| {
            crate::kernel::MachineOperandView::Old(candidate)
                .read_point()
                .is_some_and(|(_, address, kind)| {
                    address == original_pointer && kind == original_kind
                })
        };
        if let Some(variable) = canonical.written_variable() {
            registered_load_term_for_variable(variable).filter(&same_cell)
        } else if same_cell(&canonical) {
            let (point, address, _) = crate::kernel::MachineOperandView::Old(&canonical)
                .read_point()
                .expect("selected scalar read");
            point
                .memory()
                .known_value(address)
                .and_then(|value| crate::kernel::spec::program_value_bitvector_term(&value))
                .and_then(|value| match value {
                    word if let Some(variable) = word.written_variable().copied() => {
                        registered_load_term_for_variable(&variable)
                    }
                    held => Some(held),
                })
                .filter(&same_cell)
                .or(Some(canonical))
        } else {
            None
        }
    }
}

/// A selected read's comparison identity, distinct from the exact descriptor.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ScalarReadComparisonIdentity {
    cell: crate::kernel::KernelMemoryRead,
    kind: LoadKind,
}

impl ScalarReadComparisonIdentity {
    pub(super) fn new(point: ProgramPoint, address: &Address, kind: LoadKind) -> Self {
        Self {
            cell: crate::kernel::KernelMemoryRead::new(point, address.shared().clone()),
            kind,
        }
    }

    pub(super) fn parts(&self) -> (&ProgramPoint, &Address, LoadKind) {
        let (point, address) = self.cell.parts();
        (
            point,
            address.written().expect("selected read address"),
            self.kind,
        )
    }

    /// A cached comparison chooses the version. The current producer supplies
    /// the spelling of its cell, even when another declaration has its key.
    pub(super) fn cell_at(
        &self,
        site: &ProgramPoint,
        address: &Address,
    ) -> crate::kernel::KernelMemoryRead {
        let selected = self.cell.parts().0;
        let point = if selected.read_version_id().is_some() {
            selected.clone()
        } else {
            ProgramPoint::read_at(selected.shared_memory(), site).for_unchanged_cell(
                site,
                address,
                self.kind.byte_width(),
            )
        };
        crate::kernel::KernelMemoryRead::at(point, address)
    }
}

/// The existing cold version-selection route, with no new callers or walks.
/// This does not publish the selected read's observation; the compatibility
/// adapter does so once, after selection and before filling its cache.
/// `observed_bytes` distinguishes a known access width from the conservative
/// untyped default, preserving the adapter's cache invalidation rules.
pub(super) fn select_comparison_identity(
    read: ScalarReadDescriptor<'_>,
) -> (ScalarReadComparisonIdentity, Option<u32>) {
    let original_pointer = read.address();
    let original_kind = read.kind;
    let origin = read.memory();
    let narrow_bytes = read.narrow_bytes();
    let bits = read.written();
    let selected = read.comparison_source(&bits);
    let (memory, pointer, kind) =
        crate::kernel::MachineOperandView::Old(selected.as_ref().unwrap_or(&bits))
            .read_point()
            .expect("selected scalar read");
    let recorded_bytes = narrow_bytes
        .or_else(|| recorded_load_access_width(origin, original_pointer))
        .or_else(|| recorded_load_access_width(memory.shared_memory(), pointer))
        .or_else(|| {
            existing_read_access_width(origin, original_pointer, original_kind).max(
                existing_read_access_width(memory.shared_memory(), pointer, kind),
            )
        });
    let bytes = recorded_bytes.unwrap_or_else(|| kind.unrecorded_access_byte_width());
    let version = crate::kernel::resource_tracker::last_same_version_point(
        crate::kernel::resource_tracker::TrackedResource::Cell {
            pointer,
            bytes: bytes.into(),
        },
        memory,
    )
    .unwrap_or_else(|| memory.clone());
    (
        ScalarReadComparisonIdentity::new(version, original_pointer, kind),
        recorded_bytes,
    )
}

/// Publish width, defining state, and live origin for a selected identity.
/// This is bookkeeping, not the construction or selection of the read term.
pub(super) fn record_comparison_observation(
    identity: &ScalarReadComparisonIdentity,
    origin: &ProgramPoint,
    observed_bytes: Option<u32>,
) {
    let (memory, pointer, kind) = identity.parts();
    // The identity is memory-named; place it where the read's own point is.
    let point = ProgramPoint::viewing(memory.shared_memory(), memory);
    let origin = ProgramPoint::viewing(origin.shared_memory(), origin);
    let id = match observed_bytes {
        Some(bytes) => read_observations::record_at(&point, pointer, kind, &origin, bytes),
        None => read_observations::record_untyped_at(&point, pointer, kind, &origin),
    };
    read_observations::select(id);
}
