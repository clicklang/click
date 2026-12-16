//! Typed float reads keep the producer's state and shared address.
use super::*;

impl KernelFloatType {
    pub(crate) fn load_kind(self) -> LoadKind {
        match self {
            Self::Float32 => LoadKind::Float32,
            Self::Float64 => LoadKind::Float64,
        }
    }
}

impl FloatOperandView<'_> {
    /// Keep the actual load kind of imported inputs, even when it differs
    /// from the float carrier. Only a typed float read implies its kind.
    pub(crate) fn written_cell(self) -> Option<(KernelMemoryRead, LoadKind)> {
        match self.producer() {
            Self::Shared(root) if let KernelTermNode::FloatRead(read) = root.node() => {
                Some((read.clone(), self.format().load_kind()))
            }
            Self::Shared(root) => MachineOperandView::Shared(root).written_cell(),
            Self::Native(_, word) => MachineOperandView::Old(word).written_cell(),
        }
    }
}

impl KernelTerm {
    pub(crate) fn float_read(
        format: KernelFloatType,
        point: ProgramPoint,
        address: SharedAddress,
    ) -> Self {
        // Keep an already selected version even when the same cell is read again.
        let point = match point.read_version_id() {
            None => address
                .written()
                .ok()
                .and_then(|pointer| point.point_for_read(pointer, format.load_kind()))
                .unwrap_or_else(|| point.for_exact_read()),
            Some(_) => point,
        };
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::FloatRead(KernelMemoryRead::new(point, address)),
        )
    }

    /// A float read's selected point, written address and load kind, read
    /// from the node without exporting a written word.
    pub(crate) fn float_read_parts(&self) -> Option<(&ProgramPoint, &Address, LoadKind)> {
        let KernelTermNode::FloatRead(read) = self.node() else {
            return None;
        };
        let KernelType::Program(ty) = self.ty() else {
            return None;
        };
        let format = KernelFloatType::from_program_type(*ty)?;
        let (point, address) = read.parts();
        Some((point, address.written().ok()?, format.load_kind()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn float_reads_keep_exact_states_widths_and_shared_addresses() {
        let first = {
            let _session = crate::kernel::VerificationSession::enter();
            intern_memory(SymbolicMemory::new())
        };
        let _session = crate::kernel::VerificationSession::enter();
        // Reads of the first session's memory, on purpose.
        let _cross_arena = crate::kernel::primitives::allow_cross_arena_loads();
        let second = intern_memory(SymbolicMemory::new());
        let pointer = Address::new(
            AddressBase::Symbolic(Variable(999814)),
            crate::kernel::test_terms::int32_var_offset(Variable(999815), 4),
        );
        let address = pointer.shared().clone();
        let mut identities = std::collections::HashSet::new();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for memory in [&first, &second] {
                let point = ProgramPoint::at(memory);
                let root = KernelTerm::float_read(format, point.clone(), address.clone());
                assert!(identities.insert(root.id()));
                assert!(!root.is_shared_machine_operand());
                let KernelTermNode::FloatRead(read) = root.node() else {
                    panic!("float read")
                };
                assert_eq!(read.parts().0.id(), point.id());
                assert_eq!(read.parts().1, &address);
                let (read_point, read_address, read_kind) =
                    root.float_read_parts().expect("float read parts");
                assert_eq!(read_point.id(), point.id());
                assert_eq!(read_address, &pointer);
                assert_eq!(read_kind, format.load_kind());
                assert_eq!(
                    root,
                    KernelTerm::float_read(format, read_point.clone(), address.clone())
                );
                let exports = KernelTermExport::float_export_count();
                let value = KernelTermExport::float(&root).unwrap();
                let FloatOperandView::Shared(operand) =
                    FloatOperandView::from_value(&value).unwrap()
                else {
                    panic!("retained float operand");
                };
                assert_eq!(operand, &root);
                let scalar = crate::kernel::spec::program_value_bitvector_input(&value).unwrap();
                assert!(
                    matches!(scalar, MachineOperandView::Shared(selected) if selected == &root)
                );
                assert!(scalar.has_read_source());
                assert_eq!(
                    scalar.written_read_parts(),
                    Some((read_point, &pointer, format.load_kind()))
                );
                // In a machine argument the outer carrier does not determine
                // which read was selected by the floating producer.
                let slot = KernelTerm::from_written_word_slot(
                    MachineIntegerType::UInt32,
                    WrittenWordSlot::Float(root.clone()),
                );
                let view = MachineOperandView::Shared(&slot);
                assert_eq!(view.read_kind(), Some(format.load_kind()));
                assert_eq!(
                    view.written_read_parts(),
                    Some((read_point, &pointer, format.load_kind()))
                );
                let selected =
                    crate::kernel::eval::written_read_operand(view).expect("selected float input");
                assert_eq!(
                    selected.written_read_parts(),
                    (read_point, &pointer, format.load_kind())
                );
                assert!(root.0.machine_leaf.0.get().is_none());
                assert_eq!(KernelTermExport::float_export_count(), exports);
                let restored = round_trip_float(&root);
                assert_eq!(
                    restored.float_read_parts(),
                    Some((read_point, &pointer, format.load_kind()))
                );
                assert_eq!(KernelTermExport::float_export_count(), exports);
            }
        }
        // The supplied read keeps its integer load kind at a float position.
        let point = ProgramPoint::at(&second).for_exact_read();
        let read = crate::kernel::WrittenMachineRead::named(
            point.clone(),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let root =
            WrittenWordSlot::Read(read, Default::default()).numeric_operand(ProgramType::Float32);
        assert!(matches!(root.node(), KernelTermNode::ImportedScalar(_)));
        assert!(root.float_read_parts().is_none());
        let slot = root.node().written_word_slot().unwrap();
        let WrittenWordSlot::Read(original, output) = slot else {
            panic!("integer read")
        };
        assert_eq!(
            original.written_read_parts(),
            (&point, &pointer, LoadKind::Int32)
        );
        let view = FloatOperandView::Shared(&root);
        let (actual, kind) = view.written_cell().unwrap();
        assert_eq!(kind, LoadKind::Int32);
        assert_eq!(actual.parts(), (&point, pointer.shared()));
        assert!(output.get().is_none());
        let restored = round_trip_float(&root);
        let (selected, kind) = FloatOperandView::Shared(&restored).written_cell().unwrap();
        assert_eq!(selected.parts(), (&point, pointer.shared()));
        assert_eq!(kind, LoadKind::Int32);
        assert!(output.get().is_none());
    }
}
