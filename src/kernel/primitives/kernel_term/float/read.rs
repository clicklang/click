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

impl KernelTerm {
    pub(crate) fn float_read(
        format: KernelFloatType,
        point: ProgramPoint,
        address: SharedAddress,
    ) -> Self {
        // Named as `OldMachineTerm::read_named` names a read.
        let point = match point.read_version_id() {
            None => address
                .export()
                .ok()
                .and_then(|pointer| point.point_for_read(&pointer, format.load_kind()))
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
    #[cfg(test)]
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
            AddressOffset::scaled_int32_node(OldMachineTerm::var(Variable(999815)), 4),
        );
        let address = pointer.shared().clone();
        let mut identities = std::collections::HashSet::new();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            for memory in [&first, &second] {
                let point = ProgramPoint::at(memory);
                let source = OldMachineTerm::read_named(
                    point.clone(),
                    Box::new(pointer.clone()),
                    format.load_kind(),
                );
                let root = KernelTermImport::default().float(format, &source);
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
                    KernelTerm::float_read(format, point.clone(), address.clone())
                );
                let exports = KernelTermExport::float_export_count();
                let value = KernelTermExport::float(&root).unwrap();
                let FloatOperandView::Shared(operand) =
                    FloatOperandView::from_value(&value).unwrap()
                else {
                    panic!("retained float operand");
                };
                assert_eq!(operand, &root);
                assert!(root.0.machine_leaf.0.get().is_none());
                assert_eq!(KernelTermExport::float_export_count(), exports);
                assert_eq!(value, format.value(source));
            }
        }
        // A malformed native carrier is preserved at its existing boundary,
        // rather than silently changing the written load kind during import.
        let mismatch = OldMachineTerm::read_named(
            ProgramPoint::at(&second),
            Box::new(pointer),
            LoadKind::Int32,
        );
        let root = KernelTermImport::default().float(KernelFloatType::Float32, &mismatch);
        assert!(matches!(root.node(), KernelTermNode::ImportedScalar(_)));
        assert_eq!(
            KernelTermExport::float(&root).unwrap(),
            crate::kernel::KernelFloatType::Float32.value(mismatch)
        );
    }
}
