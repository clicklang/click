//! Exact read terms at the native/shared boundary. This does not choose a
//! memory version, follow an alias, or read a stored value.
use super::*;

/// One integer read held at the root of a term, in either retained form.
///
/// Staging for moving owned integer reads onto [`KernelTermNode::MemoryLoad`]:
/// this is the one place a top-level integer read is recognized. `Slot` is
/// not a compatibility path; it is removed once every width interns its owned
/// reads as `MemoryLoad`.
#[derive(Clone, Copy)]
pub(crate) enum IntegerReadForm<'a> {
    /// An owned read and its lazy call argument.
    Slot(
        &'a WrittenMachineRead,
        // Tests check that inspecting a read leaves the argument unopened.
        #[cfg_attr(not(test), expect(dead_code))] &'a OnceLock<KernelTerm>,
    ),
    /// A typed read descriptor.
    Descriptor {
        point: &'a ProgramPoint,
        address: &'a SharedAddress,
        kind: LoadKind,
    },
}

impl KernelTerm {
    /// The integer read at this term's root, if it is one. One match on the node.
    pub(crate) fn integer_read_form(&self) -> Option<IntegerReadForm<'_>> {
        self.node().integer_read_form()
    }
}

impl KernelTermNode {
    pub(super) fn integer_read_form(&self) -> Option<IntegerReadForm<'_>> {
        match self {
            KernelTermNode::MemoryLoad {
                point,
                address,
                kind,
                ..
            } => Some(IntegerReadForm::Descriptor {
                point,
                address,
                kind: *kind,
            }),
            node => match node.written_word_slot()? {
                WrittenWordSlot::Read(read, output) => Some(IntegerReadForm::Slot(read, output)),
                _ => None,
            },
        }
    }
}

#[derive(Clone, Debug)]
pub struct KernelMemoryRead {
    point: ProgramPoint,
    address: SharedAddress,
    observation: Option<SharedAddress>,
}
impl PartialEq for KernelMemoryRead {
    fn eq(&self, other: &Self) -> bool {
        match (&self.observation, &other.observation) {
            (None, None) => {
                // Preserve the point and declaration the producer wrote.
                self.point.written_read_key() == other.point.written_read_key()
                    && self.address == other.address
                    && self.address.atom().block_payload() == other.address.atom().block_payload()
            }
            (Some(a), Some(b)) => self.point == other.point && a == b,
            _ => false,
        }
    }
}
impl Eq for KernelMemoryRead {}
impl Hash for KernelMemoryRead {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.observation.is_some().hash(state);
        if let Some(address) = &self.observation {
            self.point.hash(state);
            address.hash(state);
        } else {
            self.point.written_read_key().hash(state);
            self.address.hash(state);
            self.address.atom().hash_block_payload(state);
        }
    }
}
impl KernelMemoryRead {
    pub(crate) fn new(point: ProgramPoint, address: SharedAddress) -> Self {
        Self {
            point,
            address,
            observation: None,
        }
    }
    pub fn at(point: impl Into<ProgramPoint>, address: &Address) -> Self {
        Self::new(point.into(), address.shared().clone())
    }

    pub fn parts(&self) -> (&ProgramPoint, &SharedAddress) {
        (&self.point, &self.address)
    }
    #[cfg_attr(test, track_caller)]
    pub fn written_read(&self, kind: LoadKind) -> WrittenMachineRead {
        WrittenMachineRead::named(
            self.point.clone(),
            Box::new(self.address.export().expect("written read address")),
            kind,
        )
    }

    /// The operand of a read a rewrite selected in place of an owned read.
    /// A rewrite's selection is a read site: its load is interned as one,
    /// as naming the read does ([`Self::written_read`]), so the descriptor
    /// owns its read ([`KernelTerm::owned_integer_read`]) and a retained
    /// word admits it as the original read was admitted.
    pub(crate) fn selected_scalar_operand(
        &self,
        format: MachineIntegerType,
        kind: LoadKind,
    ) -> KernelTerm {
        let _read_site = self.written_read(kind);
        self.scalar_operand(format, kind)
    }

    pub fn scalar_operand(&self, format: MachineIntegerType, kind: LoadKind) -> KernelTerm {
        KernelTerm::shared_scalar_read_descriptor(format, &self.point, &self.address, kind)
    }

    pub(crate) fn observe(&self, address: SharedAddress) -> Self {
        Self {
            point: self.point.clone(),
            address: self.address.clone(),
            observation: Some(address),
        }
    }
}

impl WrittenMachineRead {
    /// Load equality compares the selected origin even when no arithmetic
    /// operand exists. Preserve the cell and point that supplied this read.
    pub(in crate::kernel) fn load_atom_operand(&self) -> KernelTerm {
        // An origin can predate read-version selection. Constructing
        // a new float read there would select a point a second time.
        let selected_float = |carrier| {
            KernelTerm::exact_scalar_input(
                carrier,
                WrittenWordInput::Word(WrittenWordSlot::Read(self.clone(), OnceLock::new())),
            )
        };
        match self.kind() {
            LoadKind::Float32 => selected_float(ProgramType::Float32),
            LoadKind::Float64 => selected_float(ProgramType::Float64),
            // Algebraic memory loads use an opaque Int32 carrier. Their
            // algebraic load kind remains part of the key.
            LoadKind::Algebraic(_) => {
                KernelTerm::from_owned_machine_read(MachineIntegerType::Int32, self.clone())
            }
            _ => self.integer_operand().expect("integer load kind"),
        }
    }
}

impl KernelTermImport {
    // An exact field preserves the written name. Its registered read has a
    // separate reader scope and cannot share the field's output slot.
    pub(super) fn registered_variable_read(
        &mut self,
        format: MachineIntegerType,
        variable: &crate::kernel::Variable,
    ) -> Option<KernelTerm> {
        if self.exact_field_inputs || !crate::kernel::eval::is_load_variable(variable) {
            return None;
        }
        self.machine_input_requires_export = true;
        crate::kernel::eval::registered_scalar_read_term(variable, format)
    }
}

impl KernelTerm {
    /// Retain a pointer result only when its producer already retained a read
    /// definition. This reads term metadata, never hypotheses or stored values.
    pub fn retained_pointer_read(value: &Pointer) -> Option<Self> {
        // Later arithmetic and ordinary pointer values belong to their own
        // producer slices. Do not clone or hash a growing displacement merely
        // to ask whether it is an undisplaced read atom.
        if !matches!(value.address().offset.view(), OffsetView::Constant(0))
            || !matches!(
                value.address().base,
                AddressBase::Load(_) | AddressBase::FunctionSymbolic(_)
            )
        {
            return None;
        }
        let cell = crate::kernel::equality_graph::logical_pointer_read_cell(value.address())?;
        let (point, address) = cell.parts();
        Some(Self::shared_pointer_read(
            value.shared().clone(),
            point.clone(),
            address.clone(),
        ))
    }

    pub fn shared_pointer_read(
        value: SharedPointer,
        point: ProgramPoint,
        address: SharedAddress,
    ) -> Self {
        Self::intern(
            KernelType::Program(value.node().program_type),
            KernelTermNode::PointerRead {
                value,
                point,
                address,
            },
        )
    }

    #[cfg(test)]
    fn imported_read(format: MachineIntegerType, read: &WrittenMachineRead) -> Self {
        if format.bits() == 128 && LoadKind::of_type(format.program_type()) == Some(read.kind()) {
            // A wide read keeps its selected descriptor across registry reset.
            // UInt64 cast admission checks registration separately.
            return Self::from_owned_machine_read(format, read.clone());
        }
        read.producer(format)
    }

    #[cfg(test)]
    /// A compared read can outlive its producing memory arena. Preserve the
    /// existing load handle for consumers that request its written operand.
    pub(in crate::kernel::primitives) fn compared_read_operand(
        format: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let root = Self::imported_read(format, read);
        if matches!(root.node(), KernelTermNode::MemoryLoad { .. }) {
            root.0.machine_leaf.select_read(|| read.clone());
        }
        root
    }

    /// A previously selected native read can outlive its load interner. Keep
    /// its existing load identity when projecting a storage key in another arena.
    pub(in crate::kernel) fn selected_read_load(&self) -> Option<&Load> {
        Some(self.selected_read()?.borrowed_identity().0)
    }

    fn selected_read(&self) -> Option<&WrittenMachineRead> {
        match self.0.machine_leaf.0.get()? {
            MachineLeaf::Read(read) => Some(read),
            _ => None,
        }
    }

    /// Borrow a slot read directly or recover the registered load at the
    /// typed descriptor's read site.
    ///
    /// Ownership is a registered load at the descriptor's point and cell. The
    /// descriptor and that read name one load by construction, so the lookup
    /// finds it in O(1) and never creates one.
    pub(in crate::kernel) fn owned_integer_read(
        &self,
    ) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
        match self.integer_read_form()? {
            IntegerReadForm::Slot(read, _) => Some(std::borrow::Cow::Borrowed(read)),
            IntegerReadForm::Descriptor {
                point,
                address,
                kind,
            } => {
                let KernelType::Program(program_type) = self.ty() else {
                    return None;
                };
                let format = MachineIntegerType::from_program_type(*program_type)?;
                if !Self::owns_reads_as_descriptor(format)
                    || LoadKind::of_type(format.program_type()) != Some(kind)
                {
                    return None;
                }
                let read = WrittenMachineRead::from_descriptor(point, address, kind)?;
                read.is_read_site().then_some(std::borrow::Cow::Owned(read))
            }
        }
    }

    /// Register the load of every indexed read this evaluated value computes
    /// with, and say whether there was one. An indexed read such as `p[i]`
    /// stays unregistered until program evaluation consumes it. Only
    /// evaluation, which performed the read, may call this: proof transport
    /// relies on an unregistered read being refused.
    pub(in crate::kernel) fn register_evaluated_reads(&self) -> bool {
        let mut seen = std::collections::HashSet::new();
        let mut pending = vec![self];
        let mut registered = false;
        while let Some(root) = pending.pop() {
            if !seen.insert(root.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            match root.node() {
                KernelTermNode::MachineBinary { arguments, .. } => pending.extend(arguments),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => pending.push(operand),
                KernelTermNode::MemoryLoad { .. } if root.owned_integer_read().is_none() => {
                    let Some((point, address, kind)) = root.written_read_descriptor() else {
                        continue;
                    };
                    if point.read_version_id().is_some() {
                        KernelMemoryRead::at(point.clone(), &address).written_read(kind);
                        registered = true;
                    }
                }
                _ => {}
            }
        }
        registered
    }

    /// A whole slice cell supplies its own count read. The count must name
    /// the selected version of that cell, independently of memory facts.
    pub(in crate::kernel) fn slice_count_read(&self) -> Option<WrittenMachineRead> {
        let read = match self.node() {
            KernelTermNode::MemoryLoad {
                point,
                address,
                kind: LoadKind::SliceCount,
                ..
            } => {
                let read =
                    WrittenMachineRead::from_descriptor(point, address, LoadKind::SliceCount)?;
                read.is_read_site().then_some(read)?
            }
            KernelTermNode::ImportedScalar(input) => {
                let (MachineIntegerType::UInt64, read) = input.exact_machine_read()? else {
                    return None;
                };
                read.clone()
            }
            _ => self.owned_integer_read()?.into_owned(),
        };
        let (point, _, kind) = read.written_read_parts();
        (kind == LoadKind::SliceCount && point.read_version_id().is_some()).then_some(read)
    }

    /// Look up the registered read for this producer.
    pub(in crate::kernel) fn held_written_machine_read(
        &self,
    ) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
        if let Some(read) = self.owned_integer_read() {
            Some(read)
        } else {
            self.written_machine_slot()?
                .written_machine_read()
                .map(|(_, read)| read)
        }
    }

    /// The selected read descriptor without populating its compatibility leaf.
    /// Compared reads can carry the producer's original spelling.
    pub fn written_read_descriptor(&self) -> Option<(&ProgramPoint, Address, LoadKind)> {
        let IntegerReadForm::Descriptor {
            point,
            address,
            kind,
        } = self.integer_read_form()?
        else {
            return None;
        };
        if let Some(read) = self.selected_read() {
            let (point, address, kind) = read.written_read_parts();
            return Some((point, address.clone(), kind));
        }
        Some((point, address.export().ok()?, kind))
    }

    /// Borrow a cached producer's address or the address stored directly in the read.
    pub fn borrowed_read_descriptor(&self) -> Option<(&ProgramPoint, &Address, LoadKind)> {
        let IntegerReadForm::Descriptor {
            point,
            address,
            kind,
        } = self.integer_read_form()?
        else {
            return None;
        };
        if let Some(read) = self.selected_read() {
            return Some(read.written_read_parts());
        }
        Some((point, address.written().ok()?, kind))
    }

    /// Retain the selected UInt64 read with its program point and kind.
    pub(in crate::kernel) fn retained_uint64_read(&self) -> Option<WrittenMachineRead> {
        if self.ty() != &KernelType::Program(ProgramType::UInt64) {
            return None;
        }
        let expected_kind = LoadKind::of_type(ProgramType::UInt64)?;
        if let Some(crate::kernel::IntegerReadForm::Slot(read, _)) = self.integer_read_form() {
            let (point, _, kind) = read.written_read_parts();
            return (kind == expected_kind && point.read_version_id().is_some())
                .then(|| read.clone());
        }
        let (point, address, kind) = self.borrowed_read_descriptor()?;
        if kind != expected_kind {
            return None;
        }
        if let Some(read) = self.held_machine_read() {
            return Some(read);
        }
        point.read_version_id()?;
        Some(WrittenMachineRead::named(
            point.clone(),
            Box::new(address.clone()),
            kind,
        ))
    }

    /// Recover a held read without initializing a compatibility leaf.
    pub(in crate::kernel) fn held_machine_read(&self) -> Option<WrittenMachineRead> {
        self.selected_read().cloned()
    }

    /// Inspect just the operand selected by a comparison. A raw descriptor can
    /// name a read even when it has no read-site identity. Never resolve a
    /// variable here, since name equality is checked separately by the caller.
    pub(in crate::kernel) fn comparison_read(
        &self,
    ) -> Option<std::borrow::Cow<'_, WrittenMachineRead>> {
        use std::borrow::Cow;

        let mut root = self;
        loop {
            if let Some(argument) = root.captured_machine_argument() {
                root = argument.producer();
                continue;
            }
            if let Some(read) = root.held_written_machine_read() {
                return Some(read);
            }
            root = match root.node() {
                KernelTermNode::MemoryLoad { .. } => return root.read_for_output().map(Cow::Owned),
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    observation.written_producer()
                }
                _ => return None,
            };
        }
    }

    /// An output read keeps its selected producer. A cold descriptor
    /// supplies the load at its own point without acquiring read-site
    /// ownership or populating the compatibility leaf.
    pub(in crate::kernel) fn read_for_output(&self) -> Option<WrittenMachineRead> {
        if let Some(read) = self.held_machine_read() {
            return Some(read);
        }
        let (point, address, kind) = self.written_read_descriptor()?;
        Some(WrittenMachineRead::exported(
            point.clone(),
            Box::new(address),
            kind,
        ))
    }

    /// Pin the addressed load on this root for consumers that require its
    /// identity across arenas. Inspecting an unselected descriptor stays cold.
    pub(in crate::kernel) fn cache_descriptor_read(&self) -> Option<&WrittenMachineRead> {
        let IntegerReadForm::Descriptor {
            point,
            address,
            kind,
        } = self.integer_read_form()?
        else {
            return None;
        };
        Some(self.0.machine_leaf.select_read(|| {
            WrittenMachineRead::exported(
                point.clone(),
                Box::new(address.export().expect("retained read address")),
                kind,
            )
        }))
    }

    #[cfg(any(test, feature = "test-support"))]
    pub fn has_cached_machine_leaf(&self) -> bool {
        self.0.machine_leaf.0.get().is_some()
    }

    /// A boxed program argument is an output. A retained read or call
    /// descriptor can be present before an output is requested.
    #[cfg(any(test, feature = "test-support"))]
    pub fn has_exported_machine_leaf(&self) -> bool {
        self.has_boxed_machine_output()
    }

    pub fn scalar_read_descriptor(
        format: MachineIntegerType,
        point: &ProgramPoint,
        address: &Address,
        kind: LoadKind,
    ) -> Option<Self> {
        let address = Self::scalar_read_address(address);
        Some(Self::shared_scalar_read_descriptor(
            format, point, &address, kind,
        ))
    }

    /// Prepare the immutable address at a native read's admission boundary.
    pub(crate) fn scalar_read_address(address: &Address) -> SharedAddress {
        address.shared().clone()
    }

    /// Retain the selected common address. This only constructs read syntax;
    /// memory selection, access evidence and value resolution stay with callers.
    pub fn shared_scalar_read_descriptor(
        format: MachineIntegerType,
        point: &ProgramPoint,
        address: &SharedAddress,
        kind: LoadKind,
    ) -> Self {
        // Use the same selection as a named read.
        let point = match point.read_version_id() {
            None => address
                .export()
                .ok()
                .and_then(|pointer| point.point_for_read(&pointer, kind))
                .unwrap_or_else(|| point.clone().for_exact_read()),
            Some(_) => point.clone(),
        };
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MemoryLoad {
                point,
                address: address.clone(),
                written_point: true,
                block_payload: address.atom().block_payload(),
                kind,
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    fn selected_read(term: &KernelTerm) -> WrittenMachineRead {
        let before = KernelTermExport::machine_export_count();
        let read = crate::kernel::eval::written_read_operand(MachineOperandView::Shared(term))
            .expect("selected machine read");
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(!term.has_cached_machine_leaf());
        read
    }

    #[test]
    fn selected_read_storage_key_keeps_the_load_across_verifications() {
        let (root, expected) = {
            let _session = VerificationSession::enter();
            let memory = crate::kernel::intern_memory(SymbolicMemory::new());
            let read = WrittenMachineRead::named(
                ProgramPoint::at(&memory),
                Box::new(Address::symbolic(Variable(998895))),
                LoadKind::UInt32,
            );
            let root = KernelTerm::compared_read_operand(MachineIntegerType::UInt32, &read);
            use crate::kernel::execution_value::storage_keys::{ScalarAtom, ScalarStorageKey};
            let (load, kind) = read.identity();
            let key = ScalarStorageKey::from_atom(ScalarAtom::Read(load, kind));
            (root, key)
        };
        let _session = VerificationSession::enter();
        assert_eq!(root.scalar_storage_key(), expected);
    }

    #[test]
    fn pointer_read_execution_results_keep_definition_type_and_complete_payload() {
        let _session = VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let address = Address::symbolic(Variable(1018000));
        for ty in [
            ProgramType::Int32.ptr(),
            ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
        ] {
            let ProgramValue::Pointer(pointer) = memory.symbolic_pointer_load_here(&address, ty)
            else {
                panic!("pointer producer");
            };
            let pointer = pointer;
            let expected = pointer.shared().clone();
            let native = ProgramValue::Pointer(pointer);
            let result = crate::kernel::ExecutionValue::retain_native(native.clone());
            let root = result.shared().expect("retained pointer read");
            let KernelTermNode::PointerRead {
                value,
                point: retained_point,
                address: cell,
            } = root.node()
            else {
                panic!("pointer read root");
            };
            let retained_state = retained_point.seen_memory();
            assert_eq!(root.ty(), &KernelType::Program(ty));
            assert_eq!(
                retained_state.arena_id(),
                intern_memory(memory.clone()).arena_id()
            );
            assert_eq!(cell, address.shared());
            assert!(value.same_source_payload(&expected));
            assert!(root.0.argument_leaf.get().is_none());
            let ProgramValue::Pointer(restored) = result.native_payload().unwrap() else {
                panic!("compatibility value");
            };
            assert!(restored.shared().clone().same_source_payload(&expected));
            assert_eq!(result.clone().into_native(), native);
            // Locals retain their existing compatibility policy until their slice.
            assert_eq!(
                crate::kernel::StoredExecutionValue::from(result).into_native(),
                native
            );
        }
    }

    #[test]
    fn pointer_read_root_retains_definition_after_registry_reset() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(1018001));
        let memory = SymbolicMemory::new();
        let native = memory.symbolic_pointer_load_here(&address, ProgramType::UInt8.ptr());
        let retained = crate::kernel::ExecutionValue::retain_native(native);
        let root = retained.shared().expect("read root").clone();
        crate::kernel::eval::clear_load_variable_registry();
        crate::kernel::equality_graph::clear_logical_pointer_reads();
        let KernelTermNode::PointerRead {
            point: retained_point,
            address: cell,
            ..
        } = root.node()
        else {
            panic!("read root");
        };
        let retained_state = retained_point.seen_memory();
        assert_eq!(retained_state.arena_id(), intern_memory(memory).arena_id());
        assert_eq!(cell, address.shared());
        assert!(matches!(
            root.old_pointer_value(),
            Some(ProgramValue::Pointer(_))
        ));
    }

    #[test]
    fn scalar_reads_retain_exact_descriptors_and_survive_registry_reset() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(993100));
        let memory = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        for (kind, format) in [
            (LoadKind::Int8, MachineIntegerType::Int8),
            (LoadKind::UInt8, MachineIntegerType::UInt8),
            (LoadKind::Int16, MachineIntegerType::Int16),
            (LoadKind::UInt16, MachineIntegerType::UInt16),
            (LoadKind::Int32, MachineIntegerType::Int32),
            (LoadKind::UInt32, MachineIntegerType::UInt32),
            (LoadKind::Bits64, MachineIntegerType::UInt64),
            (LoadKind::Int128, MachineIntegerType::Int128),
            (LoadKind::UInt128, MachineIntegerType::UInt128),
        ] {
            let selected_input = WrittenMachineRead::named(
                ProgramPoint::at(&memory),
                Box::new(address.clone()),
                kind,
            );
            let term = KernelTerm::imported_read(format, &selected_input);
            if format.bits() == 128 {
                assert!(matches!(
                    term.integer_read_form(),
                    Some(crate::kernel::IntegerReadForm::Slot(..))
                ));
            } else {
                assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
            }
            assert!(term.is_shared_machine_operand());
            let view = MachineOperandView::Shared(&term);
            let (point, selected, selected_kind) = view.written_read_parts().unwrap();
            assert_eq!(&point.seen_memory(), &memory);
            assert_eq!(selected, &address);
            assert_eq!(selected_kind, kind);
            assert!(!term.has_cached_machine_leaf());
            let cast = (format.bits() == 128).then(|| {
                KernelTerm::machine_cast_shared(
                    MachineCastSpelling::Generic,
                    format,
                    MachineIntegerType::UInt64,
                    term.clone(),
                )
            });
            if let Some(cast) = &cast {
                assert!(crate::kernel::RetainedUInt64::from_operator_result(cast.clone()).is_ok());
            }
            crate::kernel::eval::clear_load_variable_registry();
            let read =
                crate::kernel::eval::written_read_operand(view).expect("retained scalar read");
            let (point, selected, selected_kind) = read.written_read_parts();
            assert_eq!(&point.seen_memory(), &memory);
            assert_eq!(selected, &address);
            assert_eq!(selected_kind, kind);
            assert!(!term.has_cached_machine_leaf());
            assert_eq!(read, selected_input);
            assert_eq!(KernelTerm::imported_read(format, &read), term);
            if let Some(cast) = cast {
                assert!(crate::kernel::RetainedUInt64::from_operator_result(cast).is_err());
            }
        }
    }

    #[test]
    fn shared_read_addresses_preserve_call_payloads_ignored_by_logical_identity() {
        let _session = VerificationSession::enter();
        let memory = intern_memory(SymbolicMemory::new());
        let pointer = Pointer::new(
            Address::symbolic(Variable(1017200)),
            ProgramType::Int32.ptr(),
        );
        let mut outputs = Vec::new();
        let mut roots = Vec::new();
        for constant in [false, true] {
            let call = SharedPureApplication::intern(
                "read_address".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(
                    pointer
                        .clone()
                        .with_declared_object_class(constant.then_some(
                            crate::kernel::effective_type::CAccessClass::Scalar(
                                crate::kernel::effective_type::CScalarClass::Int,
                            ),
                        )),
                ))],
            );
            let payload = call.payload_id();
            let address = Address::new(
                AddressBase::PureFunctionApplication(call),
                AddressOffset::constant(0),
            );
            let root = KernelTerm::scalar_read_descriptor(
                MachineIntegerType::Int32,
                &crate::kernel::ProgramPoint::at(&memory),
                &address,
                LoadKind::Int32,
            )
            .unwrap();
            let read = selected_read(&root);
            let AddressBase::PureFunctionApplication(call) = &read.address().base else {
                panic!("call address")
            };
            assert_eq!(call.payload_id(), payload);
            let [crate::kernel::program_argument!(ProgramValue::Pointer(argument))] =
                call.arguments()
            else {
                panic!("pointer argument")
            };
            assert_eq!(argument.object_class().is_some(), constant);
            roots.push(root);
            outputs.push(read);
        }
        assert_eq!(outputs[0], outputs[1], "logical read identity is unchanged");
        assert_ne!(roots[0], roots[1], "exact payloads must not coalesce");
    }

    #[test]
    fn scalar_read_identity_distinguishes_state_address_and_kind() {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(993110));
        let memory = intern_memory(SymbolicMemory::new());
        let written = intern_memory(SymbolicMemory::new().store(
            address.clone(),
            crate::kernel::test_terms::int32_literal_value(7),
        ));
        let load = |memory, address, kind| {
            KernelTerm::imported_read(
                MachineIntegerType::Int32,
                &WrittenMachineRead::named(memory, Box::new(address), kind),
            )
        };
        let first = load(ProgramPoint::at(&memory), address.clone(), LoadKind::Int32);
        assert_ne!(
            first,
            load(ProgramPoint::at(&written), address.clone(), LoadKind::Int32)
        );
        assert_ne!(
            first,
            load(
                ProgramPoint::at(&memory),
                Address::symbolic(Variable(993111)),
                LoadKind::Int32
            )
        );
        assert_ne!(
            first,
            load(ProgramPoint::at(&memory), address, LoadKind::UInt32)
        );
    }

    #[test]
    fn registered_read_handle_imports_as_its_owned_read_descriptor() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let raw = crate::kernel::WrittenMachineRead::named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(993120))),
            LoadKind::Int32,
        );
        let (name, definition) = crate::kernel::eval::name_written_load(&raw);
        let term = crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
        assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
        assert_eq!(term, KernelTerm::imported_read(format, &definition));
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(selected_read(&term), definition);
    }
    #[test]
    fn named_read_import_and_arithmetic_storage_retain_the_same_descriptor() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt32;
        let raw = crate::kernel::WrittenMachineRead::named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(993126))),
            LoadKind::UInt32,
        );
        let (name, definition) = crate::kernel::eval::name_written_load(&raw);
        let variable = crate::kernel::test_terms::machine_variable(format, name);
        let arithmetic = KernelTermImport::default()
            .import_written_operator(
                &variable,
                format,
                written_unary::WrittenOperatorImport::Arithmetic,
            )
            .unwrap();
        let general = KernelTermImport::default()
            .machine_operator_input(&variable, format)
            .unwrap();
        let field = KernelTerm::owned_imported_scalar(
            format.program_type(),
            WrittenWordSlot::rewritten_argument(variable.clone()).unwrap(),
        );
        assert_eq!(
            KernelTermImport::default().open_machine_input(format, &field),
            general
        );
        assert_eq!(
            KernelTermImport::for_exact_field_inputs().open_machine_input(format, &field),
            variable,
        );
        let Some(WrittenWordSlot::Leaf(_, output)) = field.node().written_word_slot() else {
            panic!("expected the registered variable")
        };
        assert!(output.get().is_none());
        assert_eq!(general, arithmetic);
        assert_eq!(selected_read(&general), definition);
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(KernelTerm::imported_read(format, &definition), general);
        assert_eq!(selected_read(&arithmetic), definition);
    }

    #[test]
    fn registered_read_cache_follows_registry_capture_and_restore() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let raw = crate::kernel::WrittenMachineRead::named(
            ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
            Box::new(Address::symbolic(Variable(993125))),
            LoadKind::Int32,
        );
        let (name, definition) = crate::kernel::eval::name_written_load(&raw);
        let term = crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
        let registry = crate::kernel::eval::capture_load_variable_registry();
        crate::kernel::eval::clear_load_variable_registry();
        assert!(crate::kernel::eval::registered_scalar_read_term(&name, format).is_none());
        crate::kernel::eval::restore_load_variable_registry(&registry);
        assert_eq!(
            crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap(),
            term
        );
        assert_eq!(selected_read(&term), definition);
    }

    #[test]
    fn nested_scalar_reads_retain_both_states_without_registered_names() {
        let _session = VerificationSession::enter();
        let p = Address::symbolic(Variable(993140));
        let before = intern_memory(SymbolicMemory::new());
        let after = intern_memory(
            SymbolicMemory::new()
                .store(p.clone(), crate::kernel::test_terms::int32_literal_value(1)),
        );
        let nested = |inner: SharedMemory, outer: SharedMemory, kind| {
            WrittenMachineRead::named(
                ProgramPoint::at(&outer),
                Box::new(Address::new(
                    AddressBase::Symbolic(Variable(993141)),
                    crate::kernel::test_terms::scaled_int32_root(
                        crate::kernel::test_terms::read_root(
                            crate::kernel::MachineIntegerType::Int32,
                            ProgramPoint::at(&inner),
                            Box::new(p.clone()),
                            kind,
                        ),
                        4,
                    ),
                )),
                LoadKind::Int32,
            )
        };
        let raw = nested(before.clone(), after.clone(), LoadKind::Int32);
        let term = KernelTerm::imported_read(MachineIntegerType::Int32, &raw);
        assert!(matches!(term.node(), KernelTermNode::MemoryLoad { .. }));
        for other in [
            nested(after.clone(), after.clone(), LoadKind::Int32),
            nested(before.clone(), before.clone(), LoadKind::Int32),
            nested(before, after, LoadKind::UInt32),
        ] {
            assert_ne!(
                term,
                KernelTerm::imported_read(MachineIntegerType::Int32, &other)
            );
        }
        crate::kernel::eval::clear_load_variable_registry();
        assert_eq!(selected_read(&term), raw);
        assert_eq!(
            term,
            KernelTerm::imported_read(MachineIntegerType::Int32, &raw)
        );
    }

    #[test]
    fn index_producers_retain_structural_reads_despite_a_cached_written_name() {
        let _session = VerificationSession::enter();
        for (format, kind, wide) in [
            (MachineIntegerType::Int32, LoadKind::Int32, false),
            (MachineIntegerType::Int64, LoadKind::Bits64, true),
        ] {
            let read = crate::kernel::WrittenMachineRead::named(
                ProgramPoint::at(&(intern_memory(SymbolicMemory::new()))),
                Box::new(Address::symbolic(Variable(993160))),
                kind,
            );
            let (name, definition) = crate::kernel::eval::name_written_load(&read);
            let source = crate::kernel::test_terms::machine_variable(format, name);
            let field = KernelTerm::owned_imported_scalar(
                format.program_type(),
                WrittenWordSlot::rewritten_argument(source.clone()).unwrap(),
            );
            let written = SharedMachineIntegerTerm::from_retained_input(format, &field).unwrap();
            assert_eq!(
                MachineOperandView::Shared(written.written_producer()).variable(),
                Some(&name)
            );
            // The cached spelling belongs to the numeric observation. The
            // offset carries the exact read, including its written point.
            let registered =
                crate::kernel::eval::registered_scalar_read_term(&name, format).unwrap();
            let observed = SharedMachineIntegerTerm::observe_shared(format, registered).unwrap();
            assert_eq!(observed.id(), written.id());
            let index = crate::kernel::eval::canonicalized_offset_index(&source).unwrap();
            assert_eq!(index.ty(), format);
            assert_eq!(selected_read(index.shared_operand().unwrap()), definition);
            let offset = if wide {
                AddressOffset::int64_scaled(index, 4, true)
            } else {
                AddressOffset::int32_scaled(index, 4)
            };
            let (crate::kernel::OffsetView::Int32Scaled { index: value, .. }
            | crate::kernel::OffsetView::Int64Scaled { index: value, .. }) = offset.clone().view()
            else {
                unreachable!()
            };
            assert!(matches!(
                value.shared_operand().unwrap().node(),
                KernelTermNode::MemoryLoad { .. }
            ));
            crate::kernel::eval::clear_load_variable_registry();
            assert_eq!(selected_read(value.shared_operand().unwrap()), definition);
            assert_eq!(
                MachineOperandView::Shared(written.written_producer()).variable(),
                Some(&name)
            );
            let restored = if wide {
                crate::kernel::test_terms::scaled_int64_root(
                    value.shared_operand().unwrap().clone(),
                    4,
                    true,
                )
            } else {
                crate::kernel::test_terms::scaled_int32_root(
                    value.shared_operand().unwrap().clone(),
                    4,
                )
            };
            assert_eq!(offset, restored);
        }
    }

    #[test]
    fn forming_an_outer_read_does_not_fold_the_index_read_to_its_stored_value() {
        let _session = VerificationSession::enter();
        let p = Address::symbolic(Variable(993162));
        let memory = intern_memory(
            SymbolicMemory::new()
                .store(p.clone(), crate::kernel::test_terms::int32_literal_value(3)),
        );
        let index = crate::kernel::test_terms::canonical_load(memory.clone(), &p, LoadKind::Int32);
        let address = Address::new(
            AddressBase::Symbolic(Variable(993163)),
            crate::kernel::test_terms::scale_int32(index, 4),
        );
        let shared = crate::kernel::test_terms::canonical_load(memory, &address, LoadKind::Int32);
        let KernelTermNode::MemoryLoad {
            address: actual, ..
        } = shared.node()
        else {
            panic!("outer read")
        };
        assert_eq!(actual, address.shared());
        let KernelAddressOffset::Int32Scaled { value, .. } = actual.offset().node() else {
            panic!("index read retained")
        };
        assert!(matches!(value.node(), KernelTermNode::MemoryLoad { .. }));
    }
}
