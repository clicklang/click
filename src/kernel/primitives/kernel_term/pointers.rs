//! Complete pointer payloads. Expression-bearing fields use common children;
//! proof/access metadata is retained without affecting numeric address identity.
use super::addresses::SharedAddress;
use super::*;
mod rewrite;
mod written;
pub(crate) use rewrite::{PointerRewrite, PointerRewriteError};
use std::sync::{Mutex, OnceLock};
pub(in crate::kernel) use written::ArrayObject;
pub(in crate::kernel) use written::PointerMetadata;
pub use written::{Pointer, SubobjectBounds};

/// A pointer's bounds as the kernel reads them: the start address and the
/// width term. The written view is [`SubobjectBounds`].
#[derive(Clone, Debug)]
pub struct KernelSubobjectBounds {
    pub start: SharedAddress,
    width: KernelTerm,
}
impl KernelSubobjectBounds {
    pub(crate) fn new(start: SharedAddress, width: KernelTerm) -> Self {
        Self { start, width }
    }
    /// Keep the exact supplied width available to certificate syntax matching.
    pub fn written_width(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(&self.width)
    }
    /// The retained width in bytes.
    pub(crate) fn width(&self) -> &KernelTerm {
        &self.width
    }
}
#[derive(Clone, Debug, Default)]
pub struct KernelPointerQualifiers {
    pub(crate) object_class: Option<crate::kernel::effective_type::CAccessClass>,
    pub(crate) object_type_evidence: Option<ObjectTypeEvidence>,
    pub member_cast: Option<Arc<MemberCastSpelling>>,
}
/// A pointer's array object; [`ArrayObject`] is its written view.
#[derive(Clone, Debug)]
pub enum KernelArrayObject {
    Allocation,
    Opaque(Option<SharedAddress>),
    Member(Arc<KernelMemberArray>),
}
/// A member subobject (`design/pointer-subobject-bounds.md`).
#[derive(Clone, Debug)]
pub struct KernelMemberArray {
    pub(crate) bounds: Option<KernelSubobjectBounds>,
    pub(crate) within: Option<SharedAddress>,
}
impl KernelArrayObject {
    /// As [`ArrayObject::from_parts`].
    pub(crate) fn from_parts(
        known: bool,
        bounds: Option<KernelSubobjectBounds>,
        owner: Option<SharedAddress>,
    ) -> Self {
        if !known {
            debug_assert!(bounds.is_none(), "an opaque array object has no bounds");
            return Self::Opaque(owner);
        }
        match (bounds, owner) {
            (None, None) => Self::Allocation,
            (bounds, within) => Self::Member(Arc::new(KernelMemberArray { bounds, within })),
        }
    }
    pub fn is_known(&self) -> bool {
        !matches!(self, Self::Opaque(_))
    }
    pub fn bounds(&self) -> Option<&KernelSubobjectBounds> {
        match self {
            Self::Member(member) => member.bounds.as_ref(),
            Self::Allocation | Self::Opaque(_) => None,
        }
    }
    pub fn owner(&self) -> Option<&SharedAddress> {
        match self {
            Self::Allocation => None,
            Self::Opaque(owner) => owner.as_ref(),
            Self::Member(member) => member.within.as_ref(),
        }
    }
    /// The owner where it is part of identity: an opaque array object's name.
    pub(crate) fn opaque_owner(&self) -> Option<&SharedAddress> {
        match self {
            Self::Opaque(owner) => owner.as_ref(),
            Self::Allocation | Self::Member(_) => None,
        }
    }
    pub(crate) fn with_owner(&self, owner: Option<SharedAddress>) -> Self {
        Self::from_parts(self.is_known(), self.bounds().cloned(), owner)
    }
    pub(crate) fn with_bounds(&self, bounds: Option<KernelSubobjectBounds>) -> Self {
        Self::from_parts(true, bounds, self.owner().cloned())
    }
    /// Exact payload equality: retained children by identity.
    pub(crate) fn same_payload(&self, other: &Self) -> bool {
        self.is_known() == other.is_known()
            && self.owner() == other.owner()
            && match (self.bounds(), other.bounds()) {
                (None, None) => true,
                (Some(a), Some(b)) => a.start == b.start && a.width() == b.width(),
                _ => false,
            }
    }
}
/// A wide pointer's metadata (`design/rust-slice-values.md`, MiniRust's
/// `PointerMeta`): the component a pointer to an unsized type carries beside
/// its thin part. A thin pointer has none. A `dyn` vtable would be a second
/// kind; only the element count of a pointer to `[T]` or `str` exists.
#[derive(Clone, Debug)]
pub(crate) enum KernelPointerMetadata {
    /// The element count, a `UInt64` (`usize`) term.
    ElementCount(KernelTerm),
}
impl KernelPointerMetadata {
    pub(crate) fn element_count(term: KernelTerm) -> Self {
        assert_eq!(
            term.ty(),
            &KernelType::Program(ProgramType::UInt64),
            "a wide pointer's element count is a usize term"
        );
        Self::ElementCount(term)
    }
    /// The element count term. Every metadata kind today is a count.
    pub(crate) fn count(&self) -> &KernelTerm {
        match self {
            Self::ElementCount(count) => count,
        }
    }
    /// Exact payload equality: retained children by identity.
    fn same_payload(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::ElementCount(a), Self::ElementCount(b)) => a == b,
        }
    }
}

/// A wide pointer's metadata as one field of a derived pointer key. It
/// compares as an `Option` (thin first) and hashes nothing when thin, so a
/// thin pointer's key keeps the hash stream it had before metadata existed.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) struct PointerMetadataKey<K>(pub(crate) Option<K>);
impl<K: Hash> Hash for PointerMetadataKey<K> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if let Some(key) = &self.0 {
            true.hash(state);
            key.hash(state);
        }
    }
}

#[derive(Clone, Debug)]
pub struct KernelPointer {
    pub address: SharedAddress,
    pub provenance: SharedAddress,
    pub array: KernelArrayObject,
    pub program_type: ProgramType,
    pub qualifiers: Option<Arc<KernelPointerQualifiers>>,
    /// `None` for a thin pointer. Shared so a thin pointer pays one word.
    pub(crate) metadata: Option<Arc<KernelPointerMetadata>>,
    /// This allocation's evidence-qualified forms
    /// ([`Pointer::derived_with_evidence`]). A copied payload starts empty.
    pub(crate) evidence_derivations: EvidenceDerivations,
}

/// The pointers derived from one allocation by attaching evidence, one per
/// distinct evidence. The table is bounded by the evidence variants attached
/// to this allocation and is read by exact evidence, never scanned beyond it.
#[derive(Default)]
pub(crate) struct EvidenceDerivations(OnceLock<Mutex<Vec<(ObjectTypeEvidence, SharedPointer)>>>);

impl EvidenceDerivations {
    pub(super) fn table(&self) -> EvidenceTable<'_> {
        EvidenceTable(self.0.get_or_init(Default::default))
    }
}

/// A copy of a pointer payload is a new producer: it derives its own forms.
impl Clone for EvidenceDerivations {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl std::fmt::Debug for EvidenceDerivations {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("EvidenceDerivations")
    }
}

pub(super) struct EvidenceTable<'a>(&'a Mutex<Vec<(ObjectTypeEvidence, SharedPointer)>>);

impl EvidenceTable<'_> {
    pub(super) fn get(&self, evidence: &ObjectTypeEvidence) -> Option<SharedPointer> {
        self.0
            .lock()
            .expect("pointer evidence table poisoned")
            .iter()
            .find(|(stored, _)| stored == evidence)
            .map(|(_, derived)| derived.clone())
    }

    /// Record `derived` for `evidence`, or return the form another caller
    /// recorded first, so every caller shares one allocation.
    pub(super) fn insert(
        &self,
        evidence: ObjectTypeEvidence,
        derived: SharedPointer,
    ) -> SharedPointer {
        let mut table = self.0.lock().expect("pointer evidence table poisoned");
        if let Some((_, stored)) = table.iter().find(|(stored, _)| *stored == evidence) {
            return stored.clone();
        }
        table.push((evidence, derived.clone()));
        derived
    }
}
/// The key of a theorem parameter's pointer value: every input of its
/// construction ([`Pointer::session_theorem_parameter`]).
type TheoremParameterPointerKey = (
    ProgramType,
    i64,
    Variable,
    Option<crate::kernel::effective_type::CAccessClass>,
    bool,
);

thread_local! {
    /// One value per theorem pointer parameter shape in this verification
    /// session, so theorems with the same parameters share their pointers.
    /// Cleared when a session starts or restores its tables.
    static THEOREM_PARAMETER_POINTERS: std::cell::RefCell<
        HashMap<TheoremParameterPointerKey, Pointer>,
    > = Default::default();

    /// A source literal has two character views. An authored cast, a
    /// parameter conversion and the same cast read back from an expanded
    /// proof must all name the same producer. Key by the complete source
    /// handle, never the bytes, address or logical pointer equality.
    static LITERAL_CHARACTER_VIEWS: std::cell::RefCell<
        HashMap<SharedPointer, SharedPointer>,
    > = Default::default();
}

impl Pointer {
    /// Rename the symbolic block throughout a declaration while retaining
    /// its type and access evidence. Only a slice's paired count follows
    /// the block. A separately bound length keeps its own name.
    pub(in crate::kernel) fn renamed_binding(&self, variable: Variable) -> Self {
        let (old, replacement) = match &self.address().base {
            AddressBase::Symbolic(name) => (*name, AddressBase::Symbolic(variable)),
            AddressBase::FunctionSymbolic(name) => (*name, AddressBase::FunctionSymbolic(variable)),
            _ => unreachable!("symbolic pointer declaration"),
        };
        self.map_pointers(
            |address| {
                let mut renamed = address.clone();
                if renamed.base == self.address().base {
                    renamed.set_base(replacement.clone());
                }
                renamed
            },
            |count| match count.node() {
                KernelTermNode::Variable(v) if v.counted_slice() == Some(old) => {
                    KernelTerm::variable(count.ty().clone(), variable.element_count())
                }
                _ => count.clone(),
            },
        )
    }

    /// The pointer value of a theorem parameter, built once per session for
    /// each `(type, element width, pointer variable, object class, generic)`,
    /// the whole input of `build`.
    ///
    /// Two theorems over the same parameters name the same variables, so
    /// their pointer values are equal; built twice they would be two
    /// allocations of one value, and a term interned while one theorem was
    /// checked would not be the term the other lowers. The table holds one
    /// entry per distinct parameter shape of the verified program.
    pub fn session_theorem_parameter(
        program_type: ProgramType,
        element_width: i64,
        variable: Variable,
        class: Option<crate::kernel::effective_type::CAccessClass>,
        generic: bool,
        build: impl FnOnce() -> Pointer,
    ) -> Pointer {
        let key = (program_type, element_width, variable, class, generic);
        if let Some(pointer) =
            THEOREM_PARAMETER_POINTERS.with(|pointers| pointers.borrow().get(&key).cloned())
        {
            return pointer;
        }
        let pointer = build();
        THEOREM_PARAMETER_POINTERS
            .with(|pointers| pointers.borrow_mut().insert(key, pointer.clone()));
        pointer
    }

    pub(crate) fn clear_session_pointers() {
        THEOREM_PARAMETER_POINTERS.with(|pointers| pointers.borrow_mut().clear());
        LITERAL_CHARACTER_VIEWS.with(|views| views.borrow_mut().clear());
    }
}

impl KernelPointer {
    fn same_metadata_payload(&self, other: &Self) -> bool {
        match (&self.metadata, &other.metadata) {
            (None, None) => true,
            (Some(a), Some(b)) => Arc::ptr_eq(a, b) || a.same_payload(b),
            _ => false,
        }
    }
}

/// Exact producer handle. Logical equality is a separate checker operation;
/// it must not discard qualifiers or proof evidence from this payload.
#[derive(Clone)]
/// The second field is the pointer's creation number
/// ([`crate::kernel::creation_sequence`]): equality compares the allocation,
/// and hashing writes the creation number, which does not change between runs.
pub struct SharedPointer(Arc<KernelPointer>, u64);
impl std::fmt::Debug for SharedPointer {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("SharedPointer")
            .field(&Arc::as_ptr(&self.0))
            .finish()
    }
}
impl PartialEq for SharedPointer {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for SharedPointer {}
impl Hash for SharedPointer {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.1.hash(state);
    }
}
impl SharedPointer {
    pub(crate) fn new(value: KernelPointer) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        Self::numbered(Arc::new(value))
    }
    pub(super) fn numbered(value: Arc<KernelPointer>) -> Self {
        Self(value, crate::kernel::creation_sequence::next())
    }
    pub fn node(&self) -> &KernelPointer {
        &self.0
    }
    /// [`Pointer::supports_object_class`], read in place: a null pointer,
    /// or checked evidence of `class` for the designated object.
    pub(in crate::kernel) fn supports_object_class(
        &self,
        class: &crate::kernel::effective_type::CAccessClass,
    ) -> bool {
        let value = self.node();
        value.address.is_null()
            || value
                .qualifiers
                .as_deref()
                .and_then(|qualifiers| qualifiers.object_type_evidence.as_ref())
                .is_some_and(|evidence| evidence.checked && evidence.has_class(class))
    }
    pub(in crate::kernel) fn retained_nonaddress_metadata(&self) -> RetainedPointerMetadata<'_> {
        let value = self.node();
        let qualifiers = value.qualifiers.as_deref();
        RetainedPointerMetadata {
            program_type: value.program_type,
            bounds_known: value.array.is_known(),
            declared_class: qualifiers.and_then(|q| q.object_class.as_ref()),
            evidence: qualifiers.and_then(|q| q.object_type_evidence.as_ref()),
        }
    }
    /// Rebind only the declaration's type. Expression children and evidence
    /// remain shared, including default qualifier shape.
    pub(crate) fn with_binding_type(&self, program_type: ProgramType) -> Self {
        let old = self.node();
        if old.program_type == program_type {
            return self.clone();
        }
        written::check_retyping(old.program_type, program_type);
        let mut value = old.clone();
        value.program_type = program_type;
        Self::new(value)
    }
    pub(in crate::kernel) fn with_subobject_width(&self, width: u32) -> Self {
        let mut value = self.node().clone();
        let bounds =
            KernelSubobjectBounds::new(value.address.clone(), KernelTerm::int32_literal(width));
        value.array = value.array.with_bounds(Some(bounds));
        Self::new(value)
    }
    /// Whether an existing source binding retains this complete payload.
    /// This is deliberately separate from pointer equality: no address aliases,
    /// ignored qualifiers, or equivalent-but-different evidence select a name.
    /// Children use their retained identities and premises are never re-walked.
    pub fn same_source_payload(&self, other: &Self) -> bool {
        crate::instrumentation::record_deterministic_work(1);
        if self == other {
            return true;
        }
        let (a, b) = (self.node(), other.node());
        if a.address != b.address
            || a.provenance != b.provenance
            || !a.array.same_payload(&b.array)
            || a.program_type != b.program_type
            || !a.same_metadata_payload(b)
        {
            return false;
        }
        let (a, b) = match (&a.qualifiers, &b.qualifiers) {
            (None, None) => return true,
            (Some(a), Some(b)) => (a, b),
            _ => return false,
        };
        let evidence_matches = match (&a.object_type_evidence, &b.object_type_evidence) {
            (None, None) => true,
            (Some(a), Some(b)) => {
                a.class == b.class
                    && a.checked == b.checked
                    && a.premise_fingerprint == b.premise_fingerprint
                    && a.premises.ptr_eq(&b.premises)
            }
            _ => false,
        };
        a.object_class == b.object_class && evidence_matches && a.member_cast == b.member_cast
    }

    pub(in crate::kernel) fn with_member_cast(&self, source: &Arc<MemberCastSpelling>) -> Self {
        let mut value = self.node().clone();
        let qualifiers = Arc::make_mut(value.qualifiers.get_or_insert_with(Default::default));
        qualifiers.member_cast = Some(source.clone());
        Self::new(value)
    }
    /// A wide pointer's element count (`s.len()`), read from the value
    /// itself: no fact, state or class is consulted. `None` when thin.
    pub fn len(&self) -> Option<&KernelTerm> {
        self.node()
            .metadata
            .as_deref()
            .map(KernelPointerMetadata::count)
    }

    /// The wide pointer with this thin part and element count
    /// (`slice::from_raw_parts(p, n)` as a value).
    /// The thin part keeps its address, provenance, array object, type and qualifiers.
    pub fn with_element_count(&self, count: KernelTerm) -> Self {
        assert!(
            self.node().metadata.is_none(),
            "internal error: a wide pointer is built from a thin pointer"
        );
        let mut value = self.node().clone();
        value.program_type = written::widened_type(value.program_type);
        value.metadata = Some(Arc::new(KernelPointerMetadata::element_count(count)));
        Self::new(value)
    }

    /// The thin part (`s.as_ptr()`): the same address, provenance and array
    /// object with no metadata. A thin pointer is its own thin part.
    pub(crate) fn as_ptr(&self) -> Self {
        if self.node().metadata.is_none() {
            return self.clone();
        }
        let mut value = self.node().clone();
        value.program_type = written::thin_part_type(value.program_type);
        value.metadata = None;
        Self::new(value)
    }

    /// Same address roles as Pointer::pointers. Widths remain separate
    /// numeric payloads; each reader retains its existing metadata policy.
    pub(crate) fn addresses(&self) -> impl Iterator<Item = &SharedAddress> {
        let value = self.node();
        std::iter::once(&value.address)
            .chain(std::iter::once(&value.provenance))
            .chain(value.array.owner())
            .chain(value.array.bounds().map(|bounds| &bounds.start))
    }
}

impl KernelTerm {
    pub fn shared_pointer_value(value: SharedPointer) -> Self {
        Self::intern(
            KernelType::Program(value.node().program_type),
            KernelTermNode::Pointer(value),
        )
    }

    pub(crate) fn shared_pointer_call(call: KernelTerm, value: SharedPointer) -> Self {
        Self::intern(
            KernelType::Program(value.node().program_type),
            KernelTermNode::PointerCall { call, value },
        )
    }

    pub fn shared_pointer_arithmetic(
        operation: MachineBinaryOp,
        byte_width: u32,
        operands: [KernelTerm; 2],
        value: SharedPointer,
    ) -> Self {
        Self::intern(
            KernelType::Program(value.node().program_type),
            KernelTermNode::PointerArithmetic {
                operation,
                byte_width,
                operands,
                value,
            },
        )
    }

    /// An unresolved pointer has a type and two complete producers, but
    /// no single address that can be exported to a native argument.
    pub fn pointer_choice_type(&self) -> Option<ProgramType> {
        match self.ty() {
            KernelType::Program(ty)
                if ty.is_pointer() && matches!(self.node(), KernelTermNode::If { .. }) =>
            {
                Some(*ty)
            }
            _ => None,
        }
    }

    pub fn pointer_payload(&self) -> Option<&SharedPointer> {
        match self.node() {
            KernelTermNode::Pointer(value)
            | KernelTermNode::PointerRead { value, .. }
            | KernelTermNode::PointerArithmetic { value, .. }
            | KernelTermNode::PointerCall { value, .. } => Some(value),
            KernelTermNode::ObservedPointer(value) => value.source().pointer_payload(),
            // A logical variable carries exactly the symbolic value of its
            // binder domain. Keep one payload per typed name, including the
            // count for a slice and the function address for a callback.
            KernelTermNode::Variable(name)
                if let KernelType::Program(ty) = self.ty()
                    && ty.is_pointer() =>
            {
                let slot = self.0.argument_leaf.get_or_init(|| {
                    let value = ty.symbolic_binding(*name).expect("pointer domain");
                    Box::new(PureFunctionArgument::from(value))
                });
                match slot.program_input()? {
                    ProgramValue::Pointer(p) => Some(p.shared()),
                    _ => unreachable!("pointer binding"),
                }
            }
            _ => None,
        }
    }

    /// Explicit native output. Ordinary handoffs retain the root.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub fn old_pointer_value(&self) -> Option<&ProgramValue> {
        let crate::kernel::program_argument!(value) = self.old_pointer_argument()? else {
            return None;
        };
        Some(value)
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn old_pointer_argument(&self) -> Option<&PureFunctionArgument> {
        if let KernelTermNode::ObservedPointer(value) = self.node() {
            return value.source().old_pointer_argument();
        }
        if let KernelTermNode::ArrayReference { point, pointer } = self.node() {
            let convert = crate::omt_census::deferred("old_array_reference");
            return Some(self.0.argument_leaf.get_or_init(|| {
                let _conversion = convert();
                Box::new(PureFunctionArgument::ArrayRef {
                    point: point.clone(),
                    pointer: pointer.old_pointer_value().expect("array pointer").clone(),
                    element_type: self.ty().array_reference_element().expect("array argument"),
                })
            }));
        }
        let value = self.pointer_payload()?;
        let convert = crate::omt_census::deferred("old_pointer_value");
        Some(self.0.argument_leaf.get_or_init(|| {
            let _conversion = convert();
            Box::new(PureFunctionArgument::from(ProgramValue::Pointer(
                value.export().expect("retained pointer result"),
            )))
        }))
    }

    /// Form the reference from an address and the element selected at the
    /// function boundary. Null views have no point. A typed non-null
    /// address must already be converted to the selected cell domain.
    pub fn shared_array_reference(
        point: Option<ProgramPoint>,
        pointer: KernelTerm,
        element_type: ProgramType,
    ) -> Option<Self> {
        let KernelType::Program(source) = pointer.ty() else {
            return None;
        };
        let slice = source.is_slice_pointer();
        if !source.is_object_pointer() && !slice {
            return None;
        }
        let ty = if slice {
            // A slice is viewed only at its own type, so nothing converts.
            KernelType::slice_reference(element_type)
                .filter(|_| source.pointee() == Some(element_type))
        } else {
            KernelType::array_reference(element_type)
        }?;
        // A null array views no memory, so the state it was formed at would
        // only tell otherwise equal arguments apart. It is formed at no state.
        // Read the retained address in place; no native copy is made.
        let address = &pointer.pointer_payload()?.node().address;
        let null = matches!(address.atom(), AddressBase::Concrete(name) if name == "null")
            && matches!(address.offset().node(), KernelAddressOffset::Constant(0));
        if !null
            && !slice
            && source.pointee_type() != Some(element_type)
            && !source.pointer_types_compatible(element_type.ptr())
        {
            return None;
        }
        let point = point.filter(|_| !null);
        Some(Self::intern(
            ty,
            KernelTermNode::ArrayReference { point, pointer },
        ))
    }

    /// Keep the producer structure when existing object-argument checking
    /// refines only its complete pointer payload.
    pub(crate) fn refined_pointer_argument(&self, pointer: &Pointer) -> Self {
        if let KernelTermNode::ArrayReference {
            point,
            pointer: source,
        } = self.node()
        {
            return Self::shared_array_reference(
                point.clone(),
                source.refined_pointer_argument(pointer),
                self.ty().array_reference_element().expect("array argument"),
            )
            .expect("refinement preserves an array reference");
        }
        self.with_pointer_payload(pointer.shared().clone())
    }

    pub(crate) fn with_pointer_payload(&self, value: SharedPointer) -> Self {
        if let Some(old) = self.pointer_payload() {
            if old.same_source_payload(&value) {
                return self.clone();
            }
            // A changed address or type is a newly formed value, not the
            // original call/read/arithmetic expression with another result.
            if old.node().address != value.node().address
                || old.node().program_type != value.node().program_type
            {
                return Self::shared_pointer_value(value);
            }
        }
        use super::structure::{Head, Payload, PointerSource as Source};
        let Head::Input(Payload::Pointer(_, source)) = self.node().layer().head else {
            return Self::shared_pointer_value(value);
        };
        match source {
            Source::Value => Self::shared_pointer_value(value),
            Source::Call(call) => Self::shared_pointer_call(call.clone(), value),
            Source::Read { point, address } => {
                Self::shared_pointer_read(value, point.clone(), address.clone())
            }
            Source::Arithmetic {
                operation,
                byte_width,
                operands,
            } => Self::shared_pointer_arithmetic(operation, byte_width, operands.clone(), value),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::written::PointerMetadata;
    use super::*;
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    pub(super) fn complete_source() -> Pointer {
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let mut pointer = Pointer::from_parts(
            Address::symbolic(Variable(1000001)),
            Address::symbolic(Variable(1000002)),
            ArrayObject::from_parts(
                true,
                Some(SubobjectBounds::new(
                    Address::symbolic(Variable(1000004)),
                    &crate::kernel::test_terms::int32_var(Variable(1000005)),
                )),
                Some(Address::symbolic(Variable(1000003))),
            ),
            ProgramType::Void.ptr(),
        );
        let qualifiers = pointer.qualifiers_mut();
        qualifiers.object_class = Some(class.clone());
        qualifiers.object_type_evidence =
            Some(ObjectTypeEvidence::parameter(class, 3, 1000006, false));
        pointer
    }
    /// [`complete_source`] at an element pointer type, the thin part a
    /// slice is built from (`int32*`, widened to `[int32]`).
    pub(super) fn element_source() -> Pointer {
        complete_source().with_type(ProgramType::Int32.ptr())
    }
    fn evidence_source(base: Variable) -> Pointer {
        let address = Address::symbolic(base);
        Pointer::from_parts(
            address.clone(),
            address.clone(),
            ArrayObject::opaque(Some(address)),
            ProgramType::Int32.ptr(),
        )
    }

    /// Evidence is proof metadata beside the producer: attaching the same
    /// evidence to one pointer twice yields one allocation and one term,
    /// while different evidence is a different producer and the source keeps
    /// its own payload.
    #[test]
    fn attaching_the_same_evidence_twice_yields_one_term() {
        let source = evidence_source(Variable(1000020));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let evidence = ObjectTypeEvidence::from(class.clone());
        let first = source
            .clone()
            .with_object_type_evidence(Some(evidence.clone()));
        let second = source.clone().with_object_type_evidence(Some(evidence));
        assert!(first.shared() == second.shared());
        assert_eq!(
            KernelTerm::shared_pointer_value(first.shared().clone()),
            KernelTerm::shared_pointer_value(second.shared().clone())
        );
        let other = source
            .clone()
            .with_object_type_evidence(Some(ObjectTypeEvidence::parameter(
                class, 0, 1000021, false,
            )));
        assert!(other.shared() != first.shared());
        assert!(source.object_type_evidence().is_none());
        assert!(first.object_type_evidence().is_some());
    }

    /// A Click call over an evidence-qualified pointer, lowered twice in one
    /// state, is one Integer identity, whether or not its pointer names a
    /// binder.
    #[test]
    fn a_pointer_carrying_call_lowered_twice_is_one_identity() {
        use crate::kernel::{
            DeclaredResultType, MachineIntegerType, ProgramValue, PureFunctionArgument,
            SharedMachineIntegerTerm,
        };
        let class = CAccessClass::Scalar(CScalarClass::Int);
        for base in [
            Variable(1000022),
            Variable::produced(crate::kernel::Producer::AlgebraicBinder, 1),
        ] {
            let source = evidence_source(base);
            let lower = || {
                let argument = source
                    .clone()
                    .with_object_type_evidence(Some(ObjectTypeEvidence::from(class.clone())));
                let root = crate::kernel::test_terms::click_call(
                    "pointer_weight",
                    vec![PureFunctionArgument::from(ProgramValue::Pointer(argument))],
                    DeclaredResultType::int32(),
                );
                SharedMachineIntegerTerm::observe_call_root(MachineIntegerType::Int32, root)
                    .unwrap()
            };
            let first = lower();
            let second = lower();
            assert_eq!(first.id(), second.id(), "base={base:?}");
            let producer = first.shared_operand().expect("retained pointer call");
            assert_eq!(producer.declared_result(), &DeclaredResultType::int32());
            assert_eq!(producer.children().len(), 1);
            assert_eq!(
                first.shared_operand(),
                second.shared_operand(),
                "base={base:?}"
            );
        }
    }

    /// A setter given the value the pointer already holds keeps its handle,
    /// so a rewrite that changes nothing yields the same term.
    #[test]
    fn a_setter_that_changes_nothing_keeps_the_handle() {
        let pointer = complete_source();
        let same = |other: &Pointer| other.shared() == pointer.shared();
        assert!(same(
            &pointer
                .clone()
                .with_provenance(pointer.provenance().clone())
        ));
        assert!(same(
            &pointer.clone().with_address(pointer.address().clone())
        ));
        assert!(same(
            &pointer
                .clone()
                .with_array_object(pointer.array_object().clone())
        ));
        let moved = pointer
            .clone()
            .with_provenance(Address::symbolic(Variable(1000007)));
        assert!(!same(&moved));
        assert_eq!(moved.provenance(), &Address::symbolic(Variable(1000007)));
        assert_eq!(moved.address(), pointer.address());
    }
    /// A written pointer is its kernel handle: the kernel reads the same
    /// payload, and exporting it back shares the handle.
    #[test]
    fn complete_payload_is_the_written_pointers_handle() {
        let source = complete_source();
        let shared = source.shared().clone();
        let output = shared.export().unwrap();
        let root = KernelTerm::shared_pointer_value(shared.clone());
        let before = crate::omt_census::conversion_count();
        let first = root.old_pointer_value().unwrap();
        let filled = crate::omt_census::conversion_count();
        assert!(filled > before);
        assert!(std::ptr::eq(first, root.old_pointer_value().unwrap()));
        assert_eq!(crate::omt_census::conversion_count(), filled);
        assert_eq!(first, &ProgramValue::Pointer(source.clone()));
        assert_eq!(output.shared(), source.shared());
        assert_eq!(source, output);
        assert!(shared.node().array.owner().is_some());
        let bounds = shared.node().array.bounds().unwrap();
        assert_eq!(
            bounds.width(),
            &crate::kernel::test_terms::int32_variable(1000005)
        );
        let qualifiers = shared.node().qualifiers.as_ref().unwrap();
        assert_eq!(
            qualifiers.object_class,
            Some(CAccessClass::Scalar(CScalarClass::Int))
        );
        assert!(!qualifiers.object_type_evidence.as_ref().unwrap().checked);
        assert_eq!(shared.clone(), shared);
    }
    #[test]
    fn subobject_bounds_use_the_exact_start_and_width_for_equality_order_and_hash() {
        use std::hash::{Hash, Hasher};
        let _session = crate::kernel::VerificationSession::enter();
        let hash = |bounds: &crate::kernel::SubobjectBounds| {
            let mut state = std::collections::hash_map::DefaultHasher::new();
            bounds.hash(&mut state);
            state.finish()
        };
        let start = Address::symbolic(Variable(1_000_300));
        let variable = crate::kernel::test_terms::int32_variable(1_000_301);
        let symbolic = crate::kernel::SubobjectBounds::new(start.clone(), &variable);
        let same = crate::kernel::SubobjectBounds::new(start.clone(), &variable);
        let moved = crate::kernel::SubobjectBounds::new(start.offset_by_bytes(1), &variable);
        assert_eq!(symbolic.width(), &variable);
        assert_eq!(symbolic, same);
        assert_eq!(symbolic.cmp(&same), std::cmp::Ordering::Equal);
        assert_eq!(hash(&symbolic), hash(&same));
        assert_ne!(symbolic, moved);
        let literal =
            crate::kernel::SubobjectBounds::new(start.clone(), &KernelTerm::int32_literal(4));
        let four = crate::kernel::SubobjectBounds::constant(start.clone(), 4);
        let eight = crate::kernel::SubobjectBounds::constant(start, 8);
        assert_eq!(literal, four);
        assert_eq!(hash(&literal), hash(&four));
        assert_ne!(symbolic, four);
        assert_ne!(four, eight);
        assert_ne!(four.cmp(&eight), std::cmp::Ordering::Equal);
    }
    /// Exporting the pointer keeps the width of its subobject.
    #[test]
    fn kernel_bounds_keep_their_width_on_pointer_export() {
        let source = complete_source();
        let value = source.shared().node();
        let start = value.array.bounds().unwrap().start.clone();
        let width = KernelTerm::int32_literal(4);
        let built = SharedPointer::new(KernelPointer {
            array: KernelArrayObject::from_parts(
                true,
                Some(KernelSubobjectBounds::new(start, width)),
                None,
            ),
            ..value.clone()
        });
        let written = built.export().unwrap();
        assert_eq!(written.shared(), &built);
        assert_eq!(
            written.bounds().unwrap().width(),
            &KernelTerm::written_machine_literal(MachineIntegerType::Int32, 4)
        );
        assert_eq!(
            written,
            source.with_bounds(Some(SubobjectBounds::constant(
                Address::symbolic(Variable(1000004)),
                4
            )))
        );
    }
    #[test]
    fn logical_equality_does_not_coalesce_distinct_complete_payloads() {
        let a = complete_source();
        let mut b = a.clone();
        let q = b.qualifiers_mut();
        q.object_class = Some(CAccessClass::Scalar(CScalarClass::Char));
        q.object_type_evidence = None;
        b = b.with_bounds_owner(None); // Ignored by logical equality when bounds_known.
        assert_eq!(a, b);
        let left = a.shared().clone();
        let right = b.shared().clone();
        assert_ne!(left, right);
        assert_eq!(
            a.qualifiers().unwrap().object_class,
            Some(CAccessClass::Scalar(CScalarClass::Int))
        );
        assert!(b.qualifiers().unwrap().object_class.is_some());
        assert!(left.node().array.owner().is_some());
        assert!(right.node().array.owner().is_none());
    }
    #[test]
    fn source_payload_names_do_not_inherit_logical_equality_omissions() {
        let source = complete_source();
        let retained = source.shared().clone();
        assert!(retained.same_source_payload(source.shared()));
        let mut variants = Vec::new();
        variants.push(source.clone().with_bounds_owner(None));
        let mut changed = source.clone();
        changed.qualifiers_mut().object_class = None;
        variants.push(changed);
        let mut changed = source.clone();
        changed
            .qualifiers_mut()
            .object_type_evidence
            .as_mut()
            .unwrap()
            .checked = true;
        variants.push(changed);
        for different in variants {
            assert_eq!(
                source, different,
                "these distinctions are not logical pointer identity"
            );
            assert!(!retained.same_source_payload(different.shared()));
        }
        // Changing a copy never changes the handle it was copied from.
        assert!(retained.same_source_payload(source.shared()));
        assert!(
            retained
                .node()
                .qualifiers
                .as_ref()
                .unwrap()
                .object_class
                .is_some()
        );
    }

    fn count_root(id: u64) -> KernelTerm {
        crate::kernel::test_terms::uint64_var(Variable(id))
    }
    fn hash_of(value: &impl Hash) -> u64 {
        let mut state = std::collections::hash_map::DefaultHasher::new();
        value.hash(&mut state);
        state.finish()
    }

    /// Fact-set treap priorities are content hashes, so a thin pointer's
    /// hash stream, order and equality are the identity tuple's as before
    /// metadata existed.
    #[test]
    fn thin_pointer_identity_stream_is_unchanged() {
        let thin = complete_source();
        let array = thin.array_object();
        let tuple = (
            thin.address(),
            thin.provenance(),
            array.is_known(),
            array.opaque_owner(),
            array.bounds(),
        );
        assert_eq!(hash_of(&thin), hash_of(&tuple));
        assert!(thin.metadata().is_none() && thin.len().is_none());
        assert!(!format!("{thin:?}").contains("metadata"));
        let other = thin
            .clone()
            .with_address(Address::symbolic(Variable(1000101)));
        let other_tuple = (
            other.address(),
            other.provenance(),
            array.is_known(),
            array.opaque_owner(),
            array.bounds(),
        );
        assert_eq!(thin.cmp(&other), tuple.cmp(&other_tuple));
        assert_eq!(thin.as_ptr(), thin);
        assert!(thin.as_ptr().shared() == thin.shared());
    }

    #[test]
    fn wide_pointer_identity_adds_the_element_count() {
        let thin = element_source();
        let wide = |id| thin.clone().with_element_count(count_root(id));
        let (a, same, b) = (wide(1000102), wide(1000102), wide(1000103));
        assert_eq!(a, same);
        assert_eq!(hash_of(&a), hash_of(&same));
        assert_ne!(a, b);
        assert_ne!(a, thin);
        assert_ne!(hash_of(&a), hash_of(&thin));
        assert_ne!(hash_of(&a), hash_of(&b));
        assert_eq!(thin.cmp(&a), std::cmp::Ordering::Less);
        assert_eq!(
            a.cmp(&b),
            count_root(1000102)
                .scalar_storage_key()
                .cmp(&count_root(1000103).scalar_storage_key())
        );
        // The provenance is unchanged; only the metadata tells them apart.
        assert!(a.same_provenance_as(&b) && !a.same_metadata_as(&b));
        assert!(format!("{a:?}").contains("metadata"));
    }

    #[test]
    fn counted_pointer_keys_keep_written_order_hash_and_debug_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let thin = element_source();
        let application = |id| {
            SharedPureApplication::intern(
                "bytes_of".into(),
                vec![PureFunctionArgument::from(
                    crate::kernel::test_terms::int32_variable_value(id),
                )],
            )
        };
        let calls = [
            application(1000102),
            application(1000102),
            application(1000103),
        ];
        assert_ne!(calls[0].payload_id(), calls[1].payload_id());
        let slices = calls
            .each_ref()
            .map(|call| thin.clone().with_application_count(call));
        use crate::kernel::execution_value::storage_keys::ScalarAtom;
        let scalar = thin.clone().with_element_count(count_root(1000104));
        let exports = KernelTermExport::machine_export_count();
        for (slice, call) in slices.iter().zip(&calls) {
            let metadata = slice.metadata().unwrap();
            assert_eq!(
                hash_of(&metadata),
                hash_of(&ScalarAtom::ApplicationCount(call.identity()))
            );
            assert_eq!(
                format!("{metadata:?}"),
                format!("ElementCount(PureApplicationCount({call:?}))")
            );
            assert_eq!(scalar.cmp(slice), std::cmp::Ordering::Less);
            for (other, other_call) in slices.iter().zip(&calls) {
                assert_eq!(slice.cmp(other), call.cmp(other_call));
                assert_eq!(slice == other, call == other_call);
                if slice == other {
                    assert_eq!(hash_of(slice), hash_of(other));
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn count_read_identity_keeps_the_selected_spelling_out_of_logical_keys() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(1000105));
        let thin = element_source();
        let [exact, indexed] = [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ]
        .map(|site| {
            let count = crate::kernel::test_terms::machine_read(
                MachineIntegerType::UInt64,
                site,
                address.clone(),
                crate::kernel::LoadKind::Bits64,
            );
            thin.clone().with_element_count(count)
        });
        let exports = KernelTermExport::machine_export_count();
        assert_ne!(exact.element_count(), indexed.element_count());
        assert!(!exact.same_written_slice_components(&indexed));
        assert_eq!(exact, indexed);
        assert_eq!(exact.cmp(&indexed), std::cmp::Ordering::Equal);
        assert_eq!(hash_of(&exact), hash_of(&indexed));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// `s.as_ptr()` and `s.len()` are components of the value: read from it
    /// without any fact, and the thin part is the pointer it was built from.
    #[test]
    fn wide_pointer_components_read_in_place() {
        let _session = crate::kernel::VerificationSession::enter();
        let thin = element_source();
        let wide = thin.clone().with_element_count(count_root(1000104));
        assert_eq!(
            wide.shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared)
                .unwrap()
                .variable(),
            Some(&Variable(1000104))
        );
        assert_eq!(
            wide.metadata(),
            Some(PointerMetadata::ElementCount(&count_root(1000104)))
        );
        assert_eq!(wide.as_ptr(), thin);
        assert_eq!(wide.address(), thin.address());
        assert_eq!(wide.provenance(), thin.provenance());
        assert_eq!(wide.array_object(), thin.array_object());
        assert!(wide.qualifiers().is_some());
        // Kernel construction from the thin handle and a usize term.
        let n = count_root(1000104);
        let built = thin.shared().with_element_count(n.clone());
        assert_eq!(built.len(), Some(&n));
        assert_eq!(wide.shared().len(), Some(&n));
        assert!(built.as_ptr().len().is_none());
        assert!(built.as_ptr().same_source_payload(thin.shared()));
        let exported = built.export().unwrap();
        assert_eq!(exported, wide);
        assert!(built.same_source_payload(wide.shared()));
        let other = thin.shared().with_element_count(count_root(1000105));
        assert!(!built.same_source_payload(&other));
        assert!(!built.same_source_payload(thin.shared()));
    }

    /// A count named by a variable is stored as that variable's kernel root:
    /// both walkers see the same selected operand.
    #[test]
    fn a_variable_count_is_retained_as_its_kernel_root() {
        let variable = Variable(1_000_108);
        let wide = element_source().with_element_count_variable(variable);
        assert_eq!(
            wide.element_count(),
            Some(&crate::kernel::test_terms::uint64_var(variable))
        );
    }

    #[test]
    #[should_panic(expected = "a wide pointer is built from a thin pointer")]
    fn a_wide_pointer_is_not_widened_again() {
        let wide = element_source().with_element_count(count_root(1000106));
        let _ = wide.with_element_count(count_root(1000107));
    }

    /// Substitution and variable collection reach the count term, through
    /// the written view and the kernel rewrite alike.
    #[test]
    fn substitution_and_collection_reach_the_element_count() {
        let _session = crate::kernel::VerificationSession::enter();
        let (from, to) = (Variable(1000110), Variable(1000111));
        let wide = element_source().with_element_count(count_root(from.0));
        let source = count_root(from.0);
        let replacement = count_root(to.0);
        let mut rewrite =
            crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source, &replacement);
        let substituted = wide.map_pointers(Address::clone, |term| {
            rewrite.shared_machine_operand(term).expect("a count root")
        });
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(
            substituted
                .shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared)
                .unwrap()
                .variable(),
            Some(&Variable(to.0))
        );
        assert_eq!(substituted.as_ptr(), wide.as_ptr());
        let mut thin_calls = 0;
        let thin = complete_source().map_pointers(Address::clone, |term| {
            thin_calls += 1;
            term.clone()
        });
        assert_eq!((thin_calls, thin), (0, complete_source()));
        assert!(
            wide.try_map_pointers(|address| Some(address.clone()), |_| None)
                .is_none(),
            "a refused count refuses the value"
        );
        // Respelling physical addresses keeps the provenance; the count is
        // respelled by the caller's machine-term map, as the scalars beside
        // the value are (canonical reads, an address-equality rewrite), and
        // a thin pointer never calls it.
        assert_eq!(wide.map_addresses(Address::clone, KernelTerm::clone), wide);
        let respelled = wide.map_addresses(Address::clone, |_| count_root(to.0));
        assert_eq!(
            respelled
                .shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared)
                .unwrap()
                .variable(),
            Some(&Variable(to.0))
        );
        assert_eq!(respelled.as_ptr(), wide.as_ptr());
        assert_eq!(respelled.program_type(), wide.program_type());
        let mut thin_respellings = 0;
        complete_source().map_addresses(Address::clone, |term| {
            thin_respellings += 1;
            term.clone()
        });
        assert_eq!(thin_respellings, 0);
        let mut variables = std::collections::BTreeSet::new();
        crate::kernel::reasoning::collect_program_value_bitvector_variables(
            &ProgramValue::Pointer(wide.clone()),
            &mut variables,
        );
        assert!(variables.contains(&from), "{variables:?}");
        struct Numeric(KernelTerm, KernelTerm);
        impl PointerRewrite for Numeric {
            type Error = ();
            fn numeric(&mut self, value: &KernelTerm) -> Result<KernelTerm, ()> {
                Ok(if value == &self.0 {
                    self.1.clone()
                } else {
                    value.clone()
                })
            }
        }
        let kernel = count_root;
        let rewritten = wide
            .shared()
            .try_rewrite(&mut Numeric(kernel(from.0), kernel(to.0)))
            .unwrap();
        assert_eq!(rewritten.len(), Some(&kernel(to.0)));
        assert_eq!(rewritten.export().unwrap(), substituted);
        let unchanged = wide
            .shared()
            .try_rewrite(&mut Numeric(kernel(to.0), kernel(from.0)))
            .unwrap();
        assert_eq!(
            &unchanged,
            wide.shared(),
            "an unchanged count keeps the handle"
        );
    }

    #[test]
    fn absent_and_present_default_qualifiers_stay_distinct() {
        let source = complete_source();
        let absent = Pointer::from_parts(
            source.address().clone(),
            source.provenance().clone(),
            source.array_object().clone(),
            source.program_type(),
        );
        let mut present = absent.clone();
        present.qualifiers_mut();
        assert!(absent.qualifiers().is_none());
        assert!(present.qualifiers().is_some());
        assert!(!absent.shared().same_source_payload(present.shared()));
        assert_eq!(absent, present);
    }
}
#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/pointers.rs");
}

impl KernelTermImport {
    pub fn pointer_call(
        &mut self,
        application: &SharedPureApplication,
        retained: Vec<Option<KernelTerm>>,
        value: SharedPointer,
    ) -> KernelTerm {
        assert_eq!(
            application.arity(),
            retained.len(),
            "one producer slot per argument"
        );
        let arguments = retained
            .into_iter()
            .enumerate()
            .map(|(index, retained)| {
                retained.unwrap_or_else(|| {
                    if let Some(root) = application.common_argument(index) {
                        root
                    } else {
                        KernelTerm::written_call_argument(application, index)
                    }
                })
            })
            .collect();
        let call = KernelTerm::logical_call(
            KernelType::Program(value.node().program_type),
            application.name().into(),
            arguments,
        );
        KernelTerm::shared_pointer_call(call, value)
    }
}
