//! Shared typed expression nodes. Typed input leaves preserve exact written
//! inputs at the native API boundary.
//! No constructor consults facts, evaluates arithmetic, or unfolds a call.
use super::integer::{IntegerIdentity, IntegerRangeIdentity, IntegerShallowKey};
use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::execution_value::{WrittenOperandLeaf, storage_keys::ScalarStorageKey};
mod boolean;
pub(crate) use boolean::BooleanOperandView;
pub use boolean::KernelPointerEquality;
pub use boolean::RetainedBool;
pub use pointer_observations::KernelObservedPointer;
// Scoped payloads shared by evaluation, checking, and Surface synthesis.
mod folds;
pub use folds::KernelFold;
pub(crate) use folds::KernelFoldIndex;
mod algebraic;
mod algebraic_call;
mod algebraic_if;
mod algebraic_read;
pub(crate) use algebraic_call::KernelAlgebraicCall;
mod algebraic_equality;
mod float;
mod machine;
mod written_binary;
pub use written_binary::StoredBinaryOperand;
mod written_unary;
pub use written_unary::StoredMachineUnary;
mod written_key;
mod written_word;
pub(crate) use float::FloatOperandView;
pub use float::{KernelFloatCall, KernelFloatType, RetainedFloat, StoredFloatArithmetic};
pub(in crate::kernel::primitives) use written_word::ExactWrittenKey;
pub(in crate::kernel) use written_word::PredicateWord;
use written_word::WrittenWordInput;
pub(crate) use written_word::{WrittenCompoundPart, WrittenMixedCall, WrittenWordSlot};
mod matches;
pub(crate) use matches::KernelMatchArm;
pub(crate) use matches::{KernelConstructor, KernelMatch};
mod pointer_observations;
mod reads;
pub(crate) use reads::IntegerReadForm;
pub use reads::KernelMemoryRead;
// Pointer descriptors retain address, offset, and producer syntax.
mod addresses;
mod offsets;
mod pointers;
pub use addresses::{Address, AddressParts};
pub(crate) use addresses::{AddressBlock, SharedAddress, SharedAddressBase};
pub use machine::KernelMachineLiteral;
pub(super) use machine::wrap_read;
pub(in crate::kernel) use machine::wrap_root as wrap_machine_root;
use num_bigint::BigInt;
pub use offsets::AddressOffset;
pub(crate) use offsets::{KernelAddressOffset, OffsetTree, OffsetView, SharedAddressOffset};
pub(in crate::kernel) use pointers::{ArrayObject, PointerMetadata};
pub(crate) use pointers::{
    KernelArrayObject, KernelMemberArray, KernelPointerMetadata, KernelSubobjectBounds,
    PointerMetadataKey, PointerRewrite, PointerRewriteError, SharedPointer,
};
pub use pointers::{Pointer, SubobjectBounds};
use std::collections::{HashMap, VecDeque};
use std::sync::{Mutex, Weak};

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum KernelType {
    Bool,
    Integer,
    Program(ProgramType),
    Algebraic(AlgebraicType),
    ArrayRef(ProgramType),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum KernelIntegerOperator {
    Negate,
    Add,
    Subtract,
    Multiply,
    TruncatingQuotient,
    TruncatingRemainder,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub enum KernelTermNode {
    ThreadHandle(ThreadHandleId),
    /// The usize length of the slice returned by this exact application.
    ApplicationCount(KernelApplicationCount),
    /// Scoped range iteration. Only the body is under its two binders.
    Fold(KernelFold),
    Match(KernelMatch),
    Constructor(KernelConstructor),
    AlgebraicCall(KernelAlgebraicCall),
    FloatCall(KernelFloatCall),
    /// A Bool guard and two values of the result type. Definedness
    /// obligations for each arm remain guarded by the evaluator.
    If {
        arguments: [KernelTerm; 3],
    },
    BoolLiteral(bool),
    AlgebraicRead(KernelMemoryRead),
    FloatRead(KernelMemoryRead),
    FloatCompare {
        format: KernelFloatType,
        operator: ComparisonOperator,
        arguments: [KernelTerm; 2],
    },
    FloatClassify {
        format: KernelFloatType,
        classification: FloatClassification,
        operand: KernelTerm,
    },
    BoolCast {
        destination: MachineIntegerType,
        operand: KernelTerm,
    },
    BoolOverflow {
        format: MachineIntegerType,
        operation: OverflowOperation,
        arguments: [KernelTerm; 2],
    },
    BoolCompare {
        format: MachineIntegerType,
        relation: CompareRelation,
        arguments: [KernelTerm; 2],
    },
    /// Pointer equality before both operands have a single pointer payload.
    /// Keep the operand order and guards for raising and substitution.
    PointerTermEqual {
        arguments: [KernelTerm; 2],
    },
    PointerEqual(KernelPointerEquality),
    AddressEqual {
        arguments: [SharedAddress; 2],
        /// The operands keep their block payloads alive. Observation keys use
        /// the semantic block identities already present in the arguments.
        block_payloads: [Option<std::num::NonZeroUsize>; 2],
    },
    AddressOffsetEqual {
        arguments: [SharedAddressOffset; 2],
    },
    IntegerCompare {
        operator: IntegerComparisonOperator,
        arguments: [KernelTerm; 2],
    },
    AlgebraicEqual {
        arguments: [KernelTerm; 2],
    },
    BoolEqual {
        arguments: [KernelTerm; 2],
    },
    IntegerLiteral(BigInt),
    MachineLiteral(KernelMachineLiteral),
    /// A program-carried abstract value, distinct from a logical algebraic argument.
    ProgramParameter {
        operand: KernelTerm,
    },
    FloatConvert {
        source: ProgramType,
        destination: ProgramType,
        operand: KernelTerm,
    },
    FloatNegate {
        operand: KernelTerm,
    },
    FloatBinary {
        operator: FloatBinaryOperator,
        arguments: [KernelTerm; 2],
    },
    FloatLiteral {
        carrier: MachineIntegerType,
        bits: u128,
    },
    IntegerToMachine {
        destination: MachineIntegerType,
        operand: KernelTerm,
    },
    /// Exact scalar read descriptor. The read is made at `point`;
    /// observation origins and access evidence are not part of this node.
    /// Native addresses remain an explicit input boundary during migration.
    MemoryLoad {
        point: ProgramPoint,
        address: SharedAddress,
        /// Producer terms retain the selected site even for memory-named reads.
        written_point: bool,
        /// The written block payload. Numeric observations omit the declaration.
        block_payload: Option<std::num::NonZeroUsize>,
        kind: LoadKind,
    },
    /// Complete formed pointer value with prepared address and metadata children.
    Pointer(SharedPointer),
    /// Semantic observation of a pointer or array argument. The exact
    /// source remains available for raising and explicit output.
    ObservedPointer(KernelObservedPointer),
    /// A pointer argument with the point its array is read at, or none for
    /// an array formed at no state: a null array, or an argument of a pure
    /// function that reads no memory.
    ArrayReference {
        point: Option<ProgramPoint>,
        pointer: KernelTerm,
        element_type: ProgramType,
    },
    /// Generic call structure plus the complete checked pointer result.
    PointerCall {
        call: KernelTerm,
        value: SharedPointer,
    },
    /// Pointer arithmetic keeps its exact input roots beside the complete
    /// checked result payload. Formation evidence stays on the execution path.
    PointerArithmetic {
        operation: MachineBinaryOp,
        byte_width: u32,
        operands: [KernelTerm; 2],
        value: SharedPointer,
    },
    /// Complete pointer read result and its producer-retained definition.
    /// Access authority and read-over-write evidence remain outside the term.
    PointerRead {
        value: SharedPointer,
        point: ProgramPoint,
        address: SharedAddress,
    },
    /// Address observation retains its exact prepared address and object annotation.
    IntegerAddress {
        address: SharedAddress,
        block_payload: Option<std::num::NonZeroUsize>,
        object_class: Option<crate::kernel::effective_type::CAccessClass>,
    },
    MachineObservation {
        format: MachineIntegerType,
        operand: KernelTerm,
    },
    /// An explicitly supplied machine expression outside the structural fragment.
    WrittenMachine(KernelWrittenMachine),
    /// An exact scalar input outside its checked structural fragment.
    ImportedScalar(KernelImportedScalar),
    /// An already retained observation whose written carrier has no shared root.
    /// Numeric arguments use the observation identity directly. An exact
    /// Integer producer keeps its own spelling when read as a machine operand.
    MachineObservationInput {
        format: MachineIntegerType,
        observation: SharedMachineIntegerTerm,
        exact: bool,
    },
    MachineBinary {
        format: MachineIntegerType,
        operator: MachineBinaryOp,
        arguments: [KernelTerm; 2],
    },
    MachineUnary {
        format: MachineIntegerType,
        operator: MachineUnaryOp,
        operand: KernelTerm,
    },
    MachineCast {
        encoding: MachineCastSpelling,
        source: MachineIntegerType,
        destination: MachineIntegerType,
        operand: KernelTerm,
    },
    Variable(Variable),
    IntegerOperation {
        operator: KernelIntegerOperator,
        arguments: Vec<KernelTerm>,
    },
    /// A pure bitvector call. Each operand retains its written machine format.
    /// Click calls with mixed-sort descriptors have a different producer.
    MachineWordCall {
        name: String,
        arguments: Vec<KernelTerm>,
    },
    Call {
        name: String,
        arguments: Vec<KernelTerm>,
    },
    /// An exact foreign argument carried by its producer's call descriptor.
    CallArgument(KernelCallArgument),
    /// An exact C record or a descriptor refused by the structural importer.
    NativeDescriptor(KernelNativeDescriptor),
    /// Semantic identity of a selected exact call or descriptor input.
    ObservedArgument(KernelObservedArgument),
    FloatIdentity {
        format: KernelFloatType,
        arguments: [KernelTerm; 2],
    },
}

/// The written application owns its argument descriptors. Distinct producers
/// can share a logical application ID while retaining different descriptors.
#[derive(Clone, Debug)]
pub struct KernelApplicationCount {
    pub(crate) application: SharedPureApplication,
    observed: bool,
}

impl KernelApplicationCount {
    fn key(&self) -> (bool, u64) {
        let identity = if self.observed {
            self.application.id()
        } else {
            self.application.payload_id() as u64
        };
        (self.observed, identity)
    }
}

impl PartialEq for KernelApplicationCount {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for KernelApplicationCount {}
impl Hash for KernelApplicationCount {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

/// A supplied scalar with its original carrier and producer identity.
#[derive(Clone, Debug)]
pub struct KernelImportedScalar {
    carrier: ProgramType,
    source: ExactWordInput,
    /// Exact fields keep the supplied allocation. An observation retains that
    /// same input and compares its scalar key, prepared before interning.
    observed_key: Option<ScalarStorageKey>,
}

/// An exact imported word and its creation number
/// ([`crate::kernel::creation_sequence`]). Equality compares the allocation;
/// hashing writes the creation number, which does not change between runs.
#[derive(Clone)]
struct ExactWordInput {
    creation: u64,
    input: Arc<WrittenWordInput>,
}

impl ExactWordInput {
    fn new(input: WrittenWordInput) -> Self {
        Self {
            creation: crate::kernel::creation_sequence::next(),
            input: Arc::new(input),
        }
    }
}

impl std::fmt::Debug for ExactWordInput {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.input.fmt(formatter)
    }
}

impl std::ops::Deref for ExactWordInput {
    type Target = WrittenWordInput;
    fn deref(&self) -> &WrittenWordInput {
        &self.input
    }
}

impl KernelImportedScalar {
    pub(crate) fn carrier(&self) -> ProgramType {
        self.carrier
    }

    /// Borrow an owned exact read with its outer machine carrier. The read
    /// still owns its original point, cell and load kind.
    pub(in crate::kernel) fn exact_machine_read(
        &self,
    ) -> Option<(MachineIntegerType, &WrittenMachineRead)> {
        if !self.is_exact() {
            return None;
        }
        let WrittenWordInput::Word(WrittenWordSlot::Read(read, _)) = self.source.input.as_ref()
        else {
            return None;
        };
        Some((MachineIntegerType::from_program_type(self.carrier)?, read))
    }

    #[cfg(test)]
    pub(in crate::kernel) fn has_cached_exact_read_argument(&self) -> bool {
        self.is_exact()
            && matches!(self.source.input.as_ref(),
            WrittenWordInput::Word(WrittenWordSlot::Read(_, word)) if word.get().is_some())
    }

    /// Open a typed operand, retaining the original argument slots of a
    /// call. Its numerical value can be read without materializing the
    /// imported word or changing the identity of the exact input.
    pub(in crate::kernel) fn machine_value(&self) -> Option<ProgramValue> {
        let (format, root) = self.machine_root()?;
        machine::wrap_root(format, &root)
    }

    pub(in crate::kernel) fn machine_root(&self) -> Option<(MachineIntegerType, KernelTerm)> {
        let format = MachineIntegerType::from_program_type(self.carrier)?;
        let root = match self.source.input.as_ref() {
            WrittenWordInput::Call(_)
            | WrittenWordInput::Word(WrittenWordSlot::MixedCall(_) | WrittenWordSlot::Call(_)) => {
                self.retained_word_at(format)
            }
            WrittenWordInput::Word(slot) => slot.opened(format),
        };
        Some((format, root))
    }

    /// Observe the original slots at a word width without opening a new
    /// producer or changing the spelling of the input.
    pub(in crate::kernel) fn retained_word_at(&self, format: MachineIntegerType) -> KernelTerm {
        KernelTerm::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::WrittenMachine(KernelWrittenMachine {
                format,
                source: self.source.input.clone(),
            }),
        )
    }

    pub(in crate::kernel) fn stored_word_key(&self) -> ScalarStorageKey {
        if let Some(key) = &self.observed_key {
            return key.clone();
        }
        match self.source.input.as_ref() {
            WrittenWordInput::Word(slot) => ScalarStorageKey::for_written_slot(slot),
            WrittenWordInput::Call(call) => {
                let (name, slots) = call.parts();
                ScalarStorageKey::for_written_call(name, slots)
            }
        }
    }

    fn is_exact(&self) -> bool {
        self.observed_key.is_none()
    }
}

impl PartialEq for KernelImportedScalar {
    fn eq(&self, other: &Self) -> bool {
        if self.carrier != other.carrier {
            return false;
        }
        match (&self.observed_key, &other.observed_key) {
            (Some(left), Some(right)) => left == right,
            (None, None) => Arc::ptr_eq(&self.source.input, &other.source.input),
            _ => false,
        }
    }
}
impl Eq for KernelImportedScalar {}
impl Hash for KernelImportedScalar {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.carrier.hash(state);
        self.is_exact().hash(state);
        match &self.observed_key {
            Some(key) => key.hash(state),
            None => self.source.creation.hash(state),
        }
    }
}

fn hash_written_observation(value: &impl Hash, state: &mut impl Hasher) {
    struct Charged<'a, H>(&'a mut H);
    impl<H: Hasher> Hasher for Charged<'_, H> {
        fn finish(&self) -> u64 {
            self.0.finish()
        }
        fn write(&mut self, bytes: &[u8]) {
            crate::instrumentation::record_deterministic_work(bytes.len().div_ceil(8));
            self.0.write(bytes);
        }
    }
    value.hash(&mut Charged(state));
}

/// Exact native input to the typed machine operand API. Retagging and
/// reading the operand can reuse the provided syntax by reference.
#[derive(Clone, Debug)]
pub struct KernelWrittenMachine {
    format: MachineIntegerType,
    source: Arc<WrittenWordInput>,
}

impl KernelWrittenMachine {
    fn expression(format: MachineIntegerType, value: WrittenWordInput) -> Self {
        Self {
            format,
            source: Arc::new(value),
        }
    }

    pub(crate) fn format(&self) -> MachineIntegerType {
        self.format
    }
}
/// A written leaf is identified by its own parts
/// ([`written_key::LeafKey`]): two leaves with one key are one term,
/// whichever lowering built them.
impl PartialEq for KernelWrittenMachine {
    fn eq(&self, other: &Self) -> bool {
        self.format == other.format
            && (Arc::ptr_eq(&self.source, &other.source)
                || written_key::LeafKey::of(&self.source)
                    == written_key::LeafKey::of(&other.source))
    }
}
impl Eq for KernelWrittenMachine {}
impl Hash for KernelWrittenMachine {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.format.hash(state);
        written_key::LeafKey::of(&self.source).hash(state);
    }
}

/// Reference to the written slot of a particular call. Pure applications
/// compare by semantic identity, but exact call arguments retain their producer.
#[derive(Clone, Debug)]
pub struct KernelCallArgument {
    application: SharedPureApplication,
    index: usize,
}

impl KernelCallArgument {
    pub fn value(&self) -> &PureFunctionArgument {
        self.application.argument(self.index)
    }
}

impl PartialEq for KernelCallArgument {
    fn eq(&self, other: &Self) -> bool {
        self.application.payload_id() == other.application.payload_id() && self.index == other.index
    }
}

impl Eq for KernelCallArgument {}

impl Hash for KernelCallArgument {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // Equality compares the producer's allocation; the hash writes its
        // creation number, which does not change between runs.
        self.application.payload_creation().hash(state);
        self.index.hash(state);
    }
}

/// Opaque descriptors whose native envelopes carry identity or refusal data.
#[derive(Clone, Debug)]
pub struct KernelNativeDescriptor(Arc<PureFunctionArgument>, u64);

impl PartialEq for KernelNativeDescriptor {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}
impl Eq for KernelNativeDescriptor {}
impl Hash for KernelNativeDescriptor {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // Equality compares the allocation; the hash writes the descriptor's
        // creation number, which does not change between runs.
        self.1.hash(state);
    }
}

#[derive(Clone, Debug)]
pub struct KernelObservedArgument(KernelTerm);
impl KernelObservedArgument {
    pub fn value(&self) -> &PureFunctionArgument {
        self.0
            .written_argument()
            .expect("observation of an exact argument")
    }
}
impl PartialEq for KernelObservedArgument {
    fn eq(&self, other: &Self) -> bool {
        self.value() == other.value()
    }
}
impl Eq for KernelObservedArgument {}
impl Hash for KernelObservedArgument {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_written_observation(self.value(), state);
    }
}

/// A term can retain one producer-specific payload, such as a call's
/// supplied application or a read's selected descriptor.
#[derive(Default)]
struct MachineLeafCache(std::sync::OnceLock<MachineLeaf>);
enum MachineLeaf {
    #[cfg(test)]
    Old(OldMachineTerm),
    Address(Address),
    Read(WrittenMachineRead),
    Application(SharedPureApplication),
    BooleanApplication(Arc<PureApplicationIdentity>),
}
impl MachineLeafCache {
    #[cfg(test)]
    fn get_or_init(&self, build: impl FnOnce() -> OldMachineTerm) -> &OldMachineTerm {
        match self.0.get_or_init(|| MachineLeaf::Old(build())) {
            MachineLeaf::Old(value) => value,
            MachineLeaf::Application(application) => application.native_call(),
            MachineLeaf::BooleanApplication(_) | MachineLeaf::Read(_) | MachineLeaf::Address(_) => {
                unreachable!("written leaf")
            }
        }
    }
    fn select_read(&self, build: impl FnOnce() -> WrittenMachineRead) -> &WrittenMachineRead {
        let MachineLeaf::Read(read) = self.0.get_or_init(|| MachineLeaf::Read(build())) else {
            unreachable!("an integer read holds a read descriptor")
        };
        read
    }

    #[cfg(test)]
    fn has_export(&self) -> bool {
        matches!(self.0.get(), Some(MachineLeaf::Old(_)))
    }
    fn retain_application(&self, application: &SharedPureApplication) {
        crate::instrumentation::record_deterministic_work(1);
        self.0
            .get_or_init(|| MachineLeaf::Application(application.clone()));
    }
}

#[cfg(test)]
pub(crate) struct WeakKernelTerm(Weak<TermData>);
#[cfg(test)]
impl WeakKernelTerm {
    pub(crate) fn upgrade(&self) -> Option<KernelTerm> {
        self.0.upgrade().map(KernelTerm)
    }
}

struct TermData {
    id: u64,
    key: NodeKey,
    integer_identity: OnceLock<Arc<IntegerIdentity>>,
    integer_reading: OnceLock<Option<SharedIntegerTerm>>,
    machine_leaf: MachineLeafCache,
    #[cfg(test)]
    boxed_machine_output: OnceLock<()>,
    integer_output: OnceLock<Box<IntegerTerm>>,
    argument_leaf: std::sync::OnceLock<Box<PureFunctionArgument>>,
}

thread_local! {
    // Keys of dropped terms whose release an outer drop on this thread will
    // perform. `None` outside any term drop.
    static RELEASED_KEYS: std::cell::RefCell<Option<Vec<NodeKey>>> =
        const { std::cell::RefCell::new(None) };
}

/// Dropping a term releases its key, and with it the key's children, in a
/// loop: a dropped child queues its own key instead of recursing, so freeing
/// a deep term needs a bounded stack.
impl Drop for TermData {
    fn drop(&mut self) {
        let key = std::mem::replace(&mut self.key, NodeKey::released());
        let outermost = RELEASED_KEYS.try_with(|released| {
            let mut released = released.borrow_mut();
            match released.as_mut() {
                Some(queue) => {
                    queue.push(key);
                    None
                }
                None => {
                    *released = Some(Vec::new());
                    Some(key)
                }
            }
        });
        let Ok(Some(key)) = outermost else {
            return;
        };
        drop(key);
        while let Some(key) =
            RELEASED_KEYS.with(|released| released.borrow_mut().as_mut().and_then(Vec::pop))
        {
            drop(key);
        }
        RELEASED_KEYS.with(|released| *released.borrow_mut() = None);
    }
}

struct NodeKeyData {
    fingerprint: u64,
    ty: KernelType,
    node: KernelTermNode,
    shared_machine_operand: bool,
    known_machine_output: bool,
    plain_word_depth: Option<std::num::NonZeroU32>,
    written_arithmetic: written_unary::WrittenArithmetic,
    mathematical_integer: bool,
    integer_observation_arithmetic: bool,
    literal_integer_arithmetic: bool,
    opaque_observation_boundary: bool,
    machine_conversions: bool,
    machine_reads: bool,
    conditional_machine_rewrites: bool,
    machine_conditionals: bool,
    machine_folds: bool,
    machine_matches: bool,
    plain_machine_without_binders: bool,
    /// Whether a quantifier, match arm, fold or algebraic binder variable
    /// occurs below this node, through its immediate operands only.
    mentions_binder: bool,
    machine_constant: OnceLock<Option<KernelMachineLiteral>>,
    /// A Click call's application identity over its argument roots, built
    /// at most once per node (`call_application_identity`).
    call_identity: OnceLock<Option<Arc<crate::kernel::PureApplicationIdentity>>>,
    /// The memory arena an address observation belongs to. A machine
    /// observation of an address is interned per arena
    /// (`MachineIntegerKey::address`), and the observation nodes above an
    /// `IntegerAddress` cache it; sharing the address node with another
    /// live session would hand that session the first arena's observation
    /// identity instead of its own.
    arena: Option<u32>,
    /// A call's callee-declared result type. It is part of the key: the
    /// interner is process-wide, so a leaf on this node must hold only what
    /// the key determines, never a first producer's declaration.
    declared: crate::kernel::DeclaredResultType,
}
#[derive(Clone)]
struct NodeKey(Arc<NodeKeyData>);
impl PartialEq for NodeKey {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
            || (self.0.arena == other.0.arena
                && self.0.declared.get() == other.0.declared.get()
                && self.0.ty == other.0.ty
                // Logical type identity omits the schemas used for constructor checks
                // and declared field classes. A stored root must reproduce both.
                && match (&self.0.ty, &other.0.ty) {
                    (KernelType::Algebraic(a), KernelType::Algebraic(b)) =>
                        Arc::ptr_eq(&a.schemas, &b.schemas) || a.schemas == b.schemas,
                    _ => true,
                }
                && match (&self.0.node, &other.0.node) {
                    (
                        KernelTermNode::MemoryLoad {
                            point: a,
                            address: p,
                            kind: k,
                            written_point: first_written,
                            block_payload: x,
                        },
                        KernelTermNode::MemoryLoad {
                            point: b,
                            address: q,
                            kind: l,
                            written_point: second_written,
                            block_payload: y,
                        },
                    ) => {
                        // The interner is process-wide; states belong to arenas.
                        // Comparing their contents across arenas would walk unrelated
                        // memory while registering one selected read.
                        a.read_key() == b.read_key() && p == q && k == l && x == y
                            && first_written == second_written
                            && (!*first_written || a.written_read_key() == b.written_read_key())
                    }
                    (
                        KernelTermNode::PointerRead {
                            value: a,
                            point: m,
                            address: p,
                        },
                        KernelTermNode::PointerRead {
                            value: b,
                            point: n,
                            address: q,
                        },
                    ) => m.read_key() == n.read_key() && a == b && p == q,
                    (
                        KernelTermNode::ArrayReference { point: a, pointer: p, element_type: x },
                        KernelTermNode::ArrayReference { point: b, pointer: q, element_type: y },
                    ) => a.as_ref().map(ProgramPoint::written_read_key)
                        == b.as_ref().map(ProgramPoint::written_read_key) && p == q && x == y,
                    (
                        KernelTermNode::MachineObservationInput {
                            format: a_format, observation: a, exact: true,
                        },
                        KernelTermNode::MachineObservationInput {
                            format: b_format, observation: b, exact: true,
                        },
                    ) => {
                        // A mixed call's numeric key can share an array argument
                        // across different written read selections.
                        a_format == b_format && a == b
                            && a.captured_machine_application().map(SharedPureApplication::payload_id)
                                == b.captured_machine_application().map(SharedPureApplication::payload_id)
                    }
                    (KernelTermNode::Match(a), KernelTermNode::Match(b)) => {
                        a == b && a.arms.iter().zip(&b.arms).all(|(a, b)| {
                            a.binding_names.spellings().eq(b.binding_names.spellings())
                        })
                    }
                    (a, b) => a == b,
                })
    }
}
impl Eq for NodeKey {}
impl Hash for NodeKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}
/// In debug builds, a machine-word call node is interned with its callee's
/// declared result type: a producer that has the call but not the
/// declaration lost it, and its node would key apart from the declared one.
#[cfg(debug_assertions)]
#[track_caller]
fn assert_declared_machine_call(
    ty: &KernelType,
    node: &KernelTermNode,
    declared: &crate::kernel::DeclaredResultType,
) {
    if let KernelTermNode::Call { name, .. } = node
        && let KernelType::Program(program) = ty
        && MachineIntegerType::from_program_type(*program).is_some()
    {
        assert!(
            declared.get().is_some(),
            "the machine call `{name}` was interned without its declared result type"
        );
    }
}

impl NodeKey {
    /// The childless key a dropped term holds once its own key is released.
    fn released() -> Self {
        static RELEASED: std::sync::OnceLock<NodeKey> = std::sync::OnceLock::new();
        RELEASED
            .get_or_init(|| Self::new(KernelType::Bool, KernelTermNode::BoolLiteral(true)))
            .clone()
    }
    fn new(ty: KernelType, node: KernelTermNode) -> Self {
        #[cfg(debug_assertions)]
        assert_declared_machine_call(&ty, &node, &crate::kernel::DeclaredResultType::none());
        Self::new_declared(ty, node, crate::kernel::DeclaredResultType::none())
    }
    /// The content fingerprint the key `(ty, node, declared)` would have: a
    /// fixed-key hash of the type and the node over its children's own
    /// fingerprints.
    fn content_fingerprint(
        ty: &KernelType,
        node: &KernelTermNode,
        declared: &crate::kernel::DeclaredResultType,
    ) -> u64 {
        let mut hash = crate::id_hash::FingerprintHasher::default();
        ty.hash(&mut hash);
        // Only a declared call hashes its declaration, so every other node
        // keeps its fingerprint.
        if let Some(declared) = declared.get() {
            declared.hash(&mut hash);
        }
        // The arena token is an allocation counter: equality compares it, the
        // fingerprint does not.
        matches!(node, KernelTermNode::IntegerAddress { .. }).hash(&mut hash);
        if let KernelTermNode::MemoryLoad { point, .. }
        | KernelTermNode::PointerRead { point, .. } = node
        {
            point.read_key().hash(&mut hash);
        }
        if let KernelTermNode::ArrayReference { point, .. } = node {
            point
                .as_ref()
                .map(ProgramPoint::written_read_key)
                .hash(&mut hash);
        }
        if let KernelTermNode::Match(matched) = node {
            for arm in &matched.arms {
                let names = arm.binding_names.spellings();
                names.len().hash(&mut hash);
                for name in names {
                    name.hash(&mut hash);
                }
            }
        }
        if let KernelTermNode::MemoryLoad {
            point,
            written_point: true,
            ..
        } = node
        {
            point.written_read_key().hash(&mut hash);
        }
        if let KernelTermNode::MachineObservationInput {
            observation,
            exact: true,
            ..
        } = node
            && let Some(application) = observation.captured_machine_application()
        {
            // Equality compares the producer's allocation; the fingerprint
            // hashes its creation number, which does not change between runs.
            application.payload_creation().hash(&mut hash);
        }
        node.hash(&mut hash);
        hash.finish()
    }
    /// A call key, with the declared result type it is interned under; the
    /// debug check that a machine call has one is the caller's.
    fn new_declared(
        ty: KernelType,
        node: KernelTermNode,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        let fingerprint = Self::content_fingerprint(&ty, &node, &declared);
        let arena =
            matches!(node, KernelTermNode::IntegerAddress { .. }).then(super::memory_arena_token);
        // Numeric observations may need to normalize selected reads inside a
        // shared operand. Preserve that information independently of whether
        // the operand itself can be retained.
        // Inspect immediate children only; retain the result across growing DAGs.
        let opaque_observation_boundary = match &node {
            KernelTermNode::Constructor(constructor) => constructor
                .fields
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            KernelTermNode::Match(matched) => {
                matched
                    .arms
                    .iter()
                    .any(|arm| arm.binding_names.spellings().len() != 0)
                    || (matches!(ty, KernelType::Program(_) | KernelType::Algebraic(_))
                        && matched
                            .arguments
                            .iter()
                            .chain(matched.arms.iter().flat_map(|arm| &arm.bindings))
                            .any(KernelTerm::has_opaque_observation_boundary))
            }
            KernelTermNode::Fold(fold) if matches!(ty, KernelType::Program(_)) => fold
                .arguments
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            KernelTermNode::Pointer(_)
            | KernelTermNode::PointerRead { .. }
            | KernelTermNode::PointerArithmetic { .. }
            | KernelTermNode::PointerCall { .. }
            | KernelTermNode::ArrayReference { .. }
            | KernelTermNode::MemoryLoad { .. }
            | KernelTermNode::IntegerAddress { .. }
            | KernelTermNode::AddressOffsetEqual { .. }
            | KernelTermNode::AddressEqual { .. }
            | KernelTermNode::PointerTermEqual { .. }
            | KernelTermNode::PointerEqual(_)
            | KernelTermNode::AlgebraicRead(_)
            | KernelTermNode::FloatRead(_) => true,
            KernelTermNode::MachineObservationInput { exact, .. } => *exact,
            KernelTermNode::ApplicationCount(count) => !count.observed,
            KernelTermNode::WrittenMachine(_) | KernelTermNode::CallArgument(_) => true,
            KernelTermNode::ImportedScalar(input) => input.is_exact(),
            KernelTermNode::NativeDescriptor(_) => true,
            KernelTermNode::Call { .. } if matches!(ty, KernelType::Program(ty) if MachineIntegerType::from_program_type(ty).is_some()) => {
                true
            }
            KernelTermNode::FloatCall(call) => call
                .arguments
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            KernelTermNode::AlgebraicCall(call) => call
                .arguments
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            KernelTermNode::MachineWordCall { arguments, .. }
            | KernelTermNode::Call { arguments, .. }
            | KernelTermNode::IntegerOperation { arguments, .. } => arguments
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            KernelTermNode::MachineBinary { arguments, .. }
            | KernelTermNode::FloatBinary { arguments, .. }
            | KernelTermNode::FloatIdentity { arguments, .. }
            | KernelTermNode::FloatCompare { arguments, .. }
            | KernelTermNode::BoolOverflow { arguments, .. }
            | KernelTermNode::BoolCompare { arguments, .. }
            | KernelTermNode::IntegerCompare { arguments, .. }
            | KernelTermNode::AlgebraicEqual { arguments }
            | KernelTermNode::BoolEqual { arguments } => arguments
                .iter()
                .any(KernelTerm::has_opaque_observation_boundary),
            // Integer observations visit both branches with their source width.
            KernelTermNode::If { arguments } => {
                ty != KernelType::Integer
                    && arguments
                        .iter()
                        .any(KernelTerm::has_opaque_observation_boundary)
            }
            KernelTermNode::BoolCast { operand, .. }
            | KernelTermNode::ProgramParameter { operand }
            | KernelTermNode::FloatConvert { operand, .. }
            | KernelTermNode::FloatNegate { operand }
            | KernelTermNode::FloatClassify { operand, .. }
            | KernelTermNode::IntegerToMachine { operand, .. }
            | KernelTermNode::MachineObservation { operand, .. }
            | KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => {
                operand.has_opaque_observation_boundary()
            }
            _ => false,
        };
        // This migration fragment has exact structural identities all the way
        // to its leaves, including explicit conversion roots. Opaque payloads
        // keep their old storage; inspect immediate children only.
        let machine_result = matches!(&ty, KernelType::Program(c) if MachineIntegerType::from_program_type(*c).is_some());
        let shared_machine_operand = match &node {
            KernelTermNode::Match(matched) => {
                matches!(&ty, KernelType::Program(c) if MachineIntegerType::from_program_type(*c).is_some())
                    && matched.arguments[1..]
                        .iter()
                        .all(KernelTerm::is_shared_machine_operand)
            }
            KernelTermNode::Fold(fold) => {
                matches!(ty, KernelType::Program(_))
                    && fold
                        .arguments
                        .iter()
                        .all(KernelTerm::is_shared_machine_operand)
            }
            KernelTermNode::Call { .. } | KernelTermNode::MachineWordCall { .. } => {
                matches!(&ty, KernelType::Program(c) if MachineIntegerType::from_program_type(*c).is_some())
            }
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::MemoryLoad { .. }
            | KernelTermNode::IntegerAddress { .. } => true,
            KernelTermNode::FloatConvert { destination, .. } => {
                MachineIntegerType::from_program_type(*destination).is_some()
            }
            KernelTermNode::BoolCast { .. }
            | KernelTermNode::IntegerToMachine { .. }
            | KernelTermNode::ApplicationCount(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_) => true,
            KernelTermNode::Variable(_) => {
                matches!(&ty, KernelType::Program(c) if MachineIntegerType::from_program_type(*c).is_some())
            }
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().all(KernelTerm::is_shared_machine_operand)
            }
            KernelTermNode::If { arguments } if machine_result => arguments[1..]
                .iter()
                .all(KernelTerm::is_shared_machine_operand),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.is_shared_machine_operand(),
            _ => false,
        };
        // These machine spellings can always be returned by the native output API.
        // Other families keep their own checked conversions.
        let known_machine_output = match &node {
            KernelTermNode::Variable(_)
            | KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::ApplicationCount(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_) => true,
            KernelTermNode::MachineBinary { arguments, .. } => arguments
                .iter()
                .all(|word| word.0.key.0.known_machine_output),
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.0.key.0.known_machine_output,
            _ => false,
        };
        let machine_conversions = match &node {
            KernelTermNode::MachineWordCall { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_conversions)
            }
            KernelTermNode::IntegerAddress { .. } => true,
            KernelTermNode::Fold(_) | KernelTermNode::Match(_) => shared_machine_operand,
            KernelTermNode::Call { .. } => shared_machine_operand,
            KernelTermNode::If { .. } if machine_result => true,
            KernelTermNode::FloatConvert { .. } => shared_machine_operand,
            KernelTermNode::IntegerToMachine { .. } | KernelTermNode::BoolCast { .. } => true,
            KernelTermNode::ApplicationCount(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_) => true,
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_conversions)
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.has_machine_conversions(),
            _ => false,
        };
        let machine_reads = match &node {
            // An opaque pure function can hide a read even with no arguments.
            KernelTermNode::MachineWordCall { .. } => true,
            KernelTermNode::If { .. } if machine_result => true,
            KernelTermNode::MemoryLoad { .. } => true,
            node @ KernelTermNode::WrittenMachine(_) => {
                matches!(node.written_word_slot(), Some(WrittenWordSlot::Read(..)))
            }
            KernelTermNode::ImportedScalar(input) => input.exact_machine_read().is_some(),
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_reads)
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.has_machine_reads(),
            _ => false,
        };
        // Conditional rewriting leaves ordinary arithmetic untouched. Retain
        // this syntax summary so each query skips unchanged shared prefixes.
        let conditional_machine_rewrites = match &node {
            KernelTermNode::MachineWordCall { arguments, .. } => arguments
                .iter()
                .any(KernelTerm::has_conditional_machine_rewrites),
            KernelTermNode::Fold(_) | KernelTermNode::Match(_) => shared_machine_operand,
            KernelTermNode::Call { .. } | KernelTermNode::FloatConvert { .. } => {
                shared_machine_operand
            }
            KernelTermNode::If { .. } if machine_result => true,
            KernelTermNode::IntegerToMachine { .. }
            | KernelTermNode::MachineCast { .. }
            | KernelTermNode::BoolCast { .. } => true,
            KernelTermNode::MachineBinary {
                operator,
                arguments,
                ..
            } => {
                *operator == MachineBinaryOp::Remainder
                    || arguments
                        .iter()
                        .any(KernelTerm::has_conditional_machine_rewrites)
            }
            KernelTermNode::MachineUnary { operand, .. } => {
                operand.has_conditional_machine_rewrites()
            }
            // Opaque domain leaves can contain conditions (If, folds, calls).
            // Their native walker owns those payloads; do not skip it merely
            // because the surrounding arithmetic now has shared parents.
            KernelTermNode::ApplicationCount(_)
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_) => true,
            _ => false,
        };
        let machine_conditionals = match &node {
            KernelTermNode::MachineWordCall { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_conditionals)
            }
            KernelTermNode::If { .. } if machine_result => true,
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_conditionals)
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.has_machine_conditionals(),
            _ => false,
        };
        let machine_folds = match &node {
            KernelTermNode::MachineWordCall { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_folds)
            }
            KernelTermNode::Match(matched) => matched.arguments[1..]
                .iter()
                .any(KernelTerm::has_machine_folds),
            KernelTermNode::Fold(_) => shared_machine_operand,
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_folds)
            }
            KernelTermNode::If { arguments } if machine_result => {
                arguments[1..].iter().any(KernelTerm::has_machine_folds)
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.has_machine_folds(),
            _ => false,
        };
        let machine_matches = match &node {
            KernelTermNode::MachineWordCall { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_matches)
            }
            KernelTermNode::Match(_) => shared_machine_operand,
            KernelTermNode::Fold(fold) => {
                fold.arguments.iter().any(KernelTerm::has_machine_matches)
            }
            KernelTermNode::MachineBinary { arguments, .. } => {
                arguments.iter().any(KernelTerm::has_machine_matches)
            }
            KernelTermNode::If { arguments } if machine_result => {
                arguments[1..].iter().any(KernelTerm::has_machine_matches)
            }
            KernelTermNode::MachineUnary { operand, .. }
            | KernelTermNode::MachineCast { operand, .. } => operand.has_machine_matches(),
            _ => false,
        };
        let plain_machine_without_binders = shared_machine_operand
            && match &node {
                KernelTermNode::Variable(_)
                | KernelTermNode::MachineLiteral(_)
                | KernelTermNode::ThreadHandle(_) => true,
                KernelTermNode::MemoryLoad { address, .. } => {
                    !matches!(
                        address.atom(),
                        AddressBase::Load(_)
                            | AddressBase::SliceData(_)
                            | AddressBase::PureFunctionApplication(_)
                    ) && address
                        .written()
                        .is_ok_and(|parts| parts.offset.as_const().is_some())
                }
                KernelTermNode::MachineBinary { arguments, .. } => arguments
                    .iter()
                    .all(KernelTerm::is_plain_machine_without_binders),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => {
                    operand.is_plain_machine_without_binders()
                }
                _ => false,
            };
        let mathematical_integer = ty == KernelType::Integer
            && match &node {
                KernelTermNode::IntegerLiteral(_) | KernelTermNode::Variable(_) => true,
                KernelTermNode::IntegerOperation { arguments, .. } => {
                    arguments.iter().all(KernelTerm::is_mathematical_integer)
                }
                KernelTermNode::Fold(fold) => {
                    fold.index == KernelFoldIndex::Integer
                        && fold
                            .arguments
                            .iter()
                            .all(KernelTerm::is_mathematical_integer)
                }
                _ => false,
            };
        let integer_observation_arithmetic = ty == KernelType::Integer
            && match &node {
                KernelTermNode::IntegerLiteral(_) | KernelTermNode::Variable(_) => true,
                KernelTermNode::IntegerOperation { arguments, .. } => arguments
                    .iter()
                    .all(KernelTerm::is_integer_observation_arithmetic),
                KernelTermNode::MachineObservation { operand, .. } => {
                    operand.is_shared_machine_operand()
                }
                _ => false,
            };
        let literal_integer_arithmetic = match &node {
            KernelTermNode::IntegerLiteral(_) => true,
            KernelTermNode::MachineObservation { format, operand } => {
                MachineOperandView::Shared(operand)
                    .checked_literal_integer_conversion()
                    .is_some_and(|(destination, _)| destination == *format)
            }
            KernelTermNode::IntegerOperation { arguments, .. } => arguments
                .iter()
                .all(KernelTerm::is_literal_integer_arithmetic),
            _ => false,
        };
        // Generic arguments can own a native tree. Read it only when this
        // descriptor is actually used as a machine operand.
        let machine_constant = match &node {
            // An exact read is never a constant. A cast can query this
            // metadata without opening the selected word's native cache.
            _ if matches!(node.written_word_slot(), Some(WrittenWordSlot::Read(..))) => {
                OnceLock::from(None)
            }
            _ if let Some(WrittenWordSlot::Leaf(leaf, ..)) = node.written_word_slot() => {
                OnceLock::from(leaf.argument().1.written_literal())
            }
            _ if node.written_word_slots().is_some() => OnceLock::from(None),
            _ if node.written_word_slot().is_some() => OnceLock::new(),
            KernelTermNode::ImportedScalar(_)
            | KernelTermNode::ObservedArgument(_)
            | KernelTermNode::CallArgument(_) => OnceLock::new(),
            _ => OnceLock::from(machine::constant_reading(&node)),
        };
        let mentions_binder = matches!(&node, KernelTermNode::Variable(variable) if variable.is_binder())
            || payload_mentions_binder(&node)
            || node_children(&node).iter().any(KernelTerm::mentions_binder);
        Self(Arc::new(NodeKeyData {
            mentions_binder,
            machine_constant,
            call_identity: OnceLock::new(),
            arena,
            declared,
            mathematical_integer,
            integer_observation_arithmetic,
            literal_integer_arithmetic,
            fingerprint,
            shared_machine_operand,
            known_machine_output,
            plain_word_depth: match &node {
                KernelTermNode::Variable(name) if !crate::kernel::is_load_variable(name) => {
                    std::num::NonZeroU32::new(1)
                }
                KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => {
                    std::num::NonZeroU32::new(1)
                }
                KernelTermNode::MachineUnary { operand, .. } => operand
                    .0
                    .key
                    .0
                    .plain_word_depth
                    .and_then(|n| n.checked_add(1)),
                KernelTermNode::MachineBinary {
                    arguments: [a, b], ..
                } => {
                    a.0.key
                        .0
                        .plain_word_depth
                        .zip(b.0.key.0.plain_word_depth)
                        .and_then(|(a, b)| a.max(b).checked_add(1))
                }
                _ => None,
            },
            written_arithmetic: written_unary::WrittenArithmetic::for_node(&node),
            opaque_observation_boundary,
            machine_conversions,
            machine_reads,
            conditional_machine_rewrites,
            machine_conditionals,
            machine_folds,
            machine_matches,
            plain_machine_without_binders,
            ty,
            node,
        }))
    }
}

/// Immediate expression operands; unmigrated leaves remain opaque.
/// Whether a leaf's native payload names a binder. Each answer reads the
/// payload's own construction-time flag (an address, its offset, or an
/// application identity), so this reads only the node being interned.
// TODO(M5): written machine, imported scalar and native descriptor payloads
// are native trees with no construction-time flag; a binder in them is not
// seen here. They go away with the native machine type.
fn payload_mentions_binder(node: &KernelTermNode) -> bool {
    let pointer = |value: &SharedPointer| {
        let value = value.node();
        value.address.mentions_binder()
            || value.provenance.mentions_binder()
            || matches!(&value.array, KernelArrayObject::Opaque(Some(array)) if array.mentions_binder())
    };
    match node {
        KernelTermNode::Pointer(value) => pointer(value),
        KernelTermNode::PointerCall { value, .. }
        | KernelTermNode::PointerArithmetic { value, .. } => pointer(value),
        KernelTermNode::PointerRead { value, address, .. } => {
            pointer(value) || address.mentions_binder()
        }
        KernelTermNode::MemoryLoad { address, .. }
        | KernelTermNode::IntegerAddress { address, .. } => address.mentions_binder(),
        KernelTermNode::CallArgument(argument) => argument.application.mentions_binder(),
        KernelTermNode::ObservedArgument(observed) => observed.0.mentions_binder(),
        _ => false,
    }
}

fn node_children(node: &KernelTermNode) -> &[KernelTerm] {
    match node {
        KernelTermNode::ObservedPointer(value) => std::slice::from_ref(value.source()),
        KernelTermNode::Fold(fold) => &fold.arguments,
        KernelTermNode::Match(matched) => &matched.arguments,
        KernelTermNode::Constructor(constructor) => &constructor.fields,
        KernelTermNode::AlgebraicCall(call) => &call.arguments,
        KernelTermNode::FloatCall(call) => &call.arguments,
        KernelTermNode::IntegerOperation { arguments, .. }
        | KernelTermNode::MachineWordCall { arguments, .. }
        | KernelTermNode::Call { arguments, .. } => arguments,
        KernelTermNode::MachineBinary { arguments, .. }
        | KernelTermNode::FloatBinary { arguments, .. }
        | KernelTermNode::FloatIdentity { arguments, .. }
        | KernelTermNode::FloatCompare { arguments, .. }
        | KernelTermNode::BoolOverflow { arguments, .. }
        | KernelTermNode::BoolCompare { arguments, .. }
        | KernelTermNode::IntegerCompare { arguments, .. }
        | KernelTermNode::PointerTermEqual { arguments }
        | KernelTermNode::AlgebraicEqual { arguments }
        | KernelTermNode::BoolEqual { arguments } => arguments,
        KernelTermNode::If { arguments } => arguments,
        KernelTermNode::BoolCast { operand, .. }
        | KernelTermNode::ProgramParameter { operand }
        | KernelTermNode::FloatConvert { operand, .. }
        | KernelTermNode::FloatNegate { operand }
        | KernelTermNode::FloatClassify { operand, .. }
        | KernelTermNode::IntegerToMachine { operand, .. }
        | KernelTermNode::MachineObservation { operand, .. }
        | KernelTermNode::MachineUnary { operand, .. }
        | KernelTermNode::MachineCast { operand, .. } => std::slice::from_ref(operand),
        _ => &[],
    }
}

/// Immutable typed term. Identity is structural, never an equality-class id.
/// Migrated children are handles, so hashing and comparing an arithmetic or
/// call node do not walk its DAG. Exact payload costs remain explicit input.
#[derive(Clone)]
pub struct KernelTerm(Arc<TermData>);

thread_local! {
    /// The depth of terms printed with their content, while
    /// [`KernelTerm::with_content_debug`] runs.
    static CONTENT_DEBUG_DEPTH: std::cell::Cell<Option<u32>> = const { std::cell::Cell::new(None) };
}

/// How many nested terms print their content; deeper terms print only
/// their id and type, so a shared DAG prints in bounded size.
const CONTENT_DEBUG_LIMIT: u32 = 8;

impl KernelTerm {
    /// Runs `print` with each term's `Debug` showing its node, to
    /// [`CONTENT_DEBUG_LIMIT`] levels, as well as its id and type. A report
    /// that compares two printed terms (`kernel::fact_stability`) needs
    /// their content: the id is an allocation counter.
    pub(crate) fn with_content_debug<R>(print: impl FnOnce() -> R) -> R {
        struct Restore(Option<u32>);
        impl Drop for Restore {
            fn drop(&mut self) {
                CONTENT_DEBUG_DEPTH.with(|depth| depth.set(self.0));
            }
        }
        let _restore = Restore(CONTENT_DEBUG_DEPTH.with(|depth| depth.replace(Some(0))));
        print()
    }
}

impl std::fmt::Debug for KernelTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let depth = CONTENT_DEBUG_DEPTH.with(std::cell::Cell::get);
        let mut out = f.debug_struct("KernelTerm");
        out.field("id", &self.0.id).field("type", &self.0.key.0.ty);
        if let Some(depth) = depth.filter(|depth| *depth < CONTENT_DEBUG_LIMIT) {
            CONTENT_DEBUG_DEPTH.with(|cell| cell.set(Some(depth + 1)));
            out.field("node", &self.0.key.0.node);
            CONTENT_DEBUG_DEPTH.with(|cell| cell.set(Some(depth)));
        }
        out.finish()
    }
}
impl PartialEq for KernelTerm {
    fn eq(&self, other: &Self) -> bool {
        self.0.id == other.0.id
    }
}
impl Eq for KernelTerm {}
/// Hashing writes the key's stored fingerprint, not the id. The id is an
/// allocation counter that depends on what the process interned before; the
/// fingerprint is a fixed-key hash of the node over its children's own
/// fingerprints, so every hash over terms depends only on their content.
/// Equal ids share one key, so this agrees with equality.
impl Hash for KernelTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.key.0.fingerprint.hash(state);
    }
}

/// A machine-integer root's identity up to its signedness: the node at a
/// fixed format of the root's width. Two roots of one width whose same-width
/// readings ([`KernelTerm::with_machine_observation_type`]) intern to one
/// term have one erased root, so an observation keyed by it needs no typed
/// twin. Conditionals and matches retype their arms and keep the twin.
#[derive(Clone)]
pub(crate) struct ErasedRoot(Arc<ErasedRootData>);

struct ErasedRootData {
    id: u64,
    key: NodeKey,
}

impl ErasedRoot {
    /// The erased root's creation number, unique among live erased roots.
    pub(crate) fn id(&self) -> u64 {
        self.0.id
    }
}

#[derive(Default)]
struct ErasedRootInterner {
    roots: crate::id_hash::U64Map<Vec<std::sync::Weak<ErasedRootData>>>,
    cleanup: VecDeque<(u64, usize)>,
    next_id: u64,
}

impl ErasedRootInterner {
    fn intern(&mut self, key: NodeKey) -> ErasedRoot {
        // Bounded upkeep of dead weak entries, as the term interner does.
        for _ in 0..self.cleanup.len().min(8) {
            let (fingerprint, pointer) = self.cleanup.pop_front().unwrap();
            let Some(bucket) = self.roots.get_mut(&fingerprint) else {
                continue;
            };
            let Some(index) = bucket
                .iter()
                .position(|entry| entry.as_ptr() as usize == pointer)
            else {
                continue;
            };
            if bucket[index].strong_count() > 0 {
                self.cleanup.push_back((fingerprint, pointer));
                continue;
            }
            bucket.swap_remove(index);
            if bucket.is_empty() {
                self.roots.remove(&fingerprint);
            }
        }
        let fingerprint = key.0.fingerprint;
        let bucket = self.roots.entry(fingerprint).or_default();
        if let Some(existing) = bucket
            .iter()
            .filter_map(std::sync::Weak::upgrade)
            .find(|existing| existing.key == key)
        {
            return ErasedRoot(existing);
        }
        let id = self.next_id;
        self.next_id += 1;
        let value = Arc::new(ErasedRootData { id, key });
        let weak = Arc::downgrade(&value);
        self.cleanup
            .push_back((fingerprint, weak.as_ptr() as usize));
        bucket.push(weak);
        ErasedRoot(value)
    }
}

#[derive(Default)]
struct Interner {
    // Buckets by the key's precomputed fingerprint. An entry holds only a weak
    // handle: a dead term's key, and with it every child handle and cached
    // reading, is freed when its last handle drops. A later verification run
    // therefore never meets a term, or a cache, that an earlier run produced
    // and that no live handle retains.
    terms: crate::id_hash::U64Map<Vec<Weak<TermData>>>,
    cleanup: VecDeque<(u64, usize)>,
    next_id: u64,
}
impl Interner {
    fn intern(&mut self, key: NodeKey) -> KernelTerm {
        // Bounded upkeep of dead weak entries; no whole interner scan.
        for _ in 0..self.cleanup.len().min(8) {
            let (fingerprint, pointer) = self.cleanup.pop_front().unwrap();
            let Some(bucket) = self.terms.get_mut(&fingerprint) else {
                continue;
            };
            let Some(index) = bucket
                .iter()
                .position(|entry| entry.as_ptr() as usize == pointer)
            else {
                continue;
            };
            if bucket[index].strong_count() > 0 {
                self.cleanup.push_back((fingerprint, pointer));
                continue;
            }
            bucket.swap_remove(index);
            if bucket.is_empty() {
                self.terms.remove(&fingerprint);
            }
        }
        let fingerprint = key.0.fingerprint;
        let bucket = self.terms.entry(fingerprint).or_default();
        if let Some(existing) = bucket
            .iter()
            .filter_map(Weak::upgrade)
            .find(|existing| existing.key == key)
        {
            return KernelTerm(existing);
        }
        let id = self.next_id;
        self.next_id = id
            .checked_add(1)
            .filter(|id| *id < (1 << 63))
            .expect("kernel term identity exhausted");
        let value = Arc::new(TermData {
            id,
            key,
            integer_identity: Default::default(),
            integer_reading: Default::default(),
            machine_leaf: Default::default(),
            #[cfg(test)]
            boxed_machine_output: Default::default(),
            argument_leaf: Default::default(),
            integer_output: Default::default(),
        });
        let weak = Arc::downgrade(&value);
        self.cleanup
            .push_back((fingerprint, weak.as_ptr() as usize));
        bucket.push(weak);
        KernelTerm(value)
    }
}

impl KernelTerm {
    /// The content fingerprint [`Hash`] writes: computed once when the key is
    /// built, from the node and its children's fingerprints.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0.key.0.fingerprint
    }

    /// A captured mixed-sort call lends its name and indexed descriptors via
    /// the original producer, even before its first whole-word output.
    pub(in crate::kernel) fn captured_machine_application(&self) -> Option<&SharedPureApplication> {
        match self.0.machine_leaf.0.get()? {
            MachineLeaf::Application(application) => Some(application),
            _ => None,
        }
    }

    /// Keep a Click call's supplied application on its call root, so the
    /// root lends its producer wherever it is observed. Builds no output.
    pub(in crate::kernel::primitives) fn retain_call_application(
        &self,
        application: &SharedPureApplication,
    ) {
        self.0.machine_leaf.retain_application(application);
    }

    /// Whether this root's compatibility machine leaf was built.
    #[cfg(test)]
    pub(crate) fn has_machine_leaf_output(&self) -> bool {
        self.0.machine_leaf.0.get().is_some()
    }

    #[cfg(test)]
    pub(crate) fn downgrade(&self) -> WeakKernelTerm {
        WeakKernelTerm(Arc::downgrade(&self.0))
    }

    pub(in crate::kernel) fn scalar_storage_key(
        &self,
    ) -> crate::kernel::execution_value::storage_keys::ScalarStorageKey {
        crate::kernel::execution_value::storage_keys::scalar_for_root(self)
    }
    pub(in crate::kernel) fn condition_storage_key(
        &self,
    ) -> crate::kernel::execution_value::storage_keys::ConditionStorageKey {
        crate::kernel::execution_value::storage_keys::condition_for_root(self)
    }
    /// Selected native program-value output for stored argument/state readers.
    /// Reuse the existing root-owned compatibility slot; cloning or retaining
    /// the stored value never requests this reading.
    /// Borrow an existing descriptor or return a fresh program value to its owner.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn program_value_output(&self) -> Option<std::borrow::Cow<'_, ProgramValue>> {
        use std::borrow::Cow;
        if self.is_machine_variable()
            || matches!(
                self.node(),
                KernelTermNode::ThreadHandle(_) | KernelTermNode::MachineLiteral(_)
            )
        {
            // An output word retains this root. Its owner provides the cache.
            return None;
        }
        if let Some(value) = self.written_program_argument() {
            return Some(Cow::Borrowed(value));
        }
        if let Some(value) = self
            .old_pointer_value()
            .or_else(|| self.old_boolean_value())
        {
            return Some(Cow::Borrowed(value));
        }
        // Outside a closure, so the census names this view's caller.
        if let Some(value) = self.algebraic_native_value() {
            return Some(Cow::Borrowed(value));
        }
        // The enclosing descriptor handles floats and unsigned 64-bit values directly.
        if FloatOperandView::from_shared(self).is_some()
            || !matches!(self.ty(), KernelType::Program(ty) if *ty != ProgramType::UInt64)
        {
            return None;
        }
        // A retained number can own this very root. Return it to the caller
        // so that only the enclosing value can cache it.
        let _conversion = crate::omt_census::enter("program_value_native_compat");
        let value = match self.node() {
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                if self.0.key.0.known_machine_output
                    && let KernelType::Program(ty) = self.ty()
                    && let Some(format) = MachineIntegerType::from_program_type(*ty) =>
            {
                machine::wrap_root(format, self)?
            }
            KernelTermNode::MachineObservationInput { format, .. } => {
                machine::wrap_root(*format, self)?
            }
            KernelTermNode::ImportedScalar(input) => input.machine_value()?,
            KernelTermNode::WrittenMachine(input) => machine::wrap_root(input.format(), self)?,
            _ => crate::kernel::ExecutionValue::Shared(self.clone()).into_native(),
        };
        Some(Cow::Owned(value))
    }

    /// Borrow the selected native Integer output from the existing root slot.
    /// Storage and producer handoffs never request this compatibility reading.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn integer_native_compat(&self) -> Option<&IntegerTerm> {
        if self.ty() != &KernelType::Integer {
            return None;
        }
        let _conversion = crate::omt_census::enter_if(
            self.0.integer_output.get().is_none(),
            "integer_native_compat",
        );
        Some(self.0.integer_output.get_or_init(|| {
            Box::new(
                self.shallow_integer_output()
                    .expect("Integer compatibility output"),
            )
        }))
    }

    fn shallow_integer_output(&self) -> Result<IntegerTerm, &'static str> {
        let child = |root: &KernelTerm| SharedIntegerTerm::from_root(root.clone());
        let mut export = KernelTermExport::default();
        Ok(match self.node() {
            KernelTermNode::IntegerLiteral(value) => IntegerTerm::Constant(value.clone()),
            KernelTermNode::Variable(variable) => IntegerTerm::Variable(*variable),
            KernelTermNode::IntegerOperation {
                operator,
                arguments,
            } => {
                let left = child(&arguments[0]);
                use KernelIntegerOperator as Op;
                match operator {
                    Op::Negate => IntegerTerm::Negate(left),
                    Op::Add => IntegerTerm::Add(left, child(&arguments[1])),
                    Op::Subtract => IntegerTerm::Subtract(left, child(&arguments[1])),
                    Op::Multiply => IntegerTerm::Multiply(left, child(&arguments[1])),
                    Op::TruncatingQuotient => {
                        IntegerTerm::TruncatingQuotient(left, child(&arguments[1]))
                    }
                    Op::TruncatingRemainder => {
                        IntegerTerm::TruncatingRemainder(left, child(&arguments[1]))
                    }
                }
            }
            KernelTermNode::MachineObservation { .. } => IntegerTerm::Machine(
                self.exact_shared_integer_observation()
                    .ok_or("Integer observation operand")?,
            ),
            KernelTermNode::If {
                arguments: [guard, yes, no],
            } => IntegerTerm::If {
                condition: StoredConditionTerm::from_root(guard.clone())
                    .expect("Integer conditional guard"),
                then_term: child(yes),
                else_term: child(no),
            },
            KernelTermNode::Fold(fold) => fold.integer_compatibility(&mut export)?,
            KernelTermNode::Match(matched) => matched.export_integer(&mut export)?,
            KernelTermNode::Call { .. } => IntegerTerm::PureFunctionApplication(
                self.integer_application()
                    .ok_or("Integer application arguments")?,
            ),
            _ => return Err("expected an Integer term"),
        })
    }

    pub(in crate::kernel) fn integer_application(&self) -> Option<SharedPureApplication> {
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        if let Some(MachineLeaf::Application(application)) = self.0.machine_leaf.0.get() {
            return Some(application.clone());
        }
        let mut export = KernelTermExport::default();
        let arguments = arguments
            .iter()
            .map(|arg| export.argument(arg))
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        let application = SharedPureApplication::intern_carried(
            name.clone(),
            arguments,
            self.declared_result().clone(),
        );
        self.0.machine_leaf.retain_application(&application);
        Some(application)
    }

    pub(super) fn integer_reading(&self) -> &OnceLock<Option<SharedIntegerTerm>> {
        &self.0.integer_reading
    }

    #[cfg(test)]
    pub(in crate::kernel) fn record_boxed_machine_output(&self) {
        KernelTermExport::record_machine_output();
        self.record_cached_machine_output();
    }

    // The owner can box a descriptor directly around its retained root.
    // Record the cache fill even when it needs no machine export. The root
    // keeps only this marker, since the descriptor itself owns the root.
    #[cfg(test)]
    pub(in crate::kernel) fn record_cached_machine_output(&self) {
        let _ = self.0.boxed_machine_output.set(());
    }

    #[cfg(test)]
    pub(in crate::kernel) fn has_boxed_machine_output(&self) -> bool {
        self.0.boxed_machine_output.get().is_some()
    }

    #[cfg(test)]
    pub(crate) fn has_cached_native_argument(&self) -> bool {
        self.0.argument_leaf.get().is_some() || self.0.integer_output.get().is_some()
    }

    pub(crate) fn id(&self) -> u64 {
        self.0.id
    }

    /// The application identity of a Click call root, from its argument
    /// roots; computed once per node.
    pub(in crate::kernel) fn call_application_identity(
        &self,
    ) -> Option<&Arc<crate::kernel::PureApplicationIdentity>> {
        self.call_identity_with_inputs(None)
    }

    fn call_identity_with_inputs(
        &self,
        inputs: Option<&HashMap<&KernelTerm, PureFunctionArgument>>,
    ) -> Option<&Arc<crate::kernel::PureApplicationIdentity>> {
        let KernelTermNode::Call { name, arguments } = self.node() else {
            return None;
        };
        self.0
            .key
            .0
            .call_identity
            .get_or_init(|| SharedPureApplication::identity_for_call(name, arguments, inputs))
            .as_ref()
    }

    pub(crate) fn machine_constant_reading(&self) -> Option<&KernelMachineLiteral> {
        self.0
            .key
            .0
            .machine_constant
            .get_or_init(|| {
                if let Some(producer) = self.written_machine_slot() {
                    return producer
                        .written_operand_root()?
                        .machine_constant_reading()
                        .cloned();
                }
                self.node().written_word_slot()?.constant_reading()
            })
            .as_ref()
    }

    pub(crate) fn has_opaque_observation_boundary(&self) -> bool {
        self.0.key.0.opaque_observation_boundary
    }

    /// Height of arithmetic built exclusively from literals, threads and unreserved names.
    pub(in crate::kernel) fn plain_word_depth(&self) -> Option<usize> {
        self.0
            .key
            .0
            .plain_word_depth
            .map(|depth| depth.get() as usize)
    }

    /// Reads in the machine arithmetic fragment. Integer conversion payloads
    /// are separate carrier leaves and retain their own scoped traversal.
    pub(crate) fn has_machine_reads(&self) -> bool {
        self.0.key.0.machine_reads
    }

    pub(crate) fn has_machine_conversions(&self) -> bool {
        self.0.key.0.machine_conversions
    }

    pub(crate) fn has_conditional_machine_rewrites(&self) -> bool {
        self.0.key.0.conditional_machine_rewrites
    }

    pub(crate) fn has_machine_conditionals(&self) -> bool {
        self.0.key.0.machine_conditionals
    }

    /// Intrinsic syntax summary, independent of facts and registry state.
    pub(crate) fn has_machine_folds(&self) -> bool {
        self.0.key.0.machine_folds
    }

    pub(crate) fn has_machine_matches(&self) -> bool {
        self.0.key.0.machine_matches
    }

    /// Whether this shared machine operand consists solely of machine
    /// arithmetic, casts, literals, variables, and constant-offset reads of
    /// atomic blocks, containing no Integer subterms or binders.
    pub(crate) fn is_plain_machine_without_binders(&self) -> bool {
        self.0.key.0.plain_machine_without_binders
    }

    pub(crate) fn has_machine_control_terms(&self) -> bool {
        self.has_machine_conditionals() || self.has_machine_folds() || self.has_machine_matches()
    }

    pub(crate) fn is_shared_machine_operand(&self) -> bool {
        self.0.key.0.shared_machine_operand
    }

    /// This Integer uses only literals, variables, arithmetic, and
    /// mathematical folds. Its exact identity needs no native carrier.
    pub(crate) fn is_mathematical_integer(&self) -> bool {
        self.0.key.0.mathematical_integer
    }

    /// Arithmetic with typed shared machine observations and no internal binders.
    pub(crate) fn is_integer_observation_arithmetic(&self) -> bool {
        self.0.key.0.integer_observation_arithmetic
    }

    pub(super) fn integer_exact_key(&self) -> Option<IntegerShallowKey> {
        if self.is_mathematical_integer() {
            return Some(IntegerShallowKey::mathematical(self));
        }
        if self.ty() != &KernelType::Integer {
            return None;
        }
        Some(self.mixed_integer_identity().key.clone())
    }

    pub(super) fn retained_integer_exact_id(&self) -> Option<u64> {
        if self.is_mathematical_integer() {
            return Some(SharedIntegerTerm::mathematical_id(self));
        }
        if self.ty() != &KernelType::Integer {
            return None;
        }
        Some(self.mixed_integer_identity().id)
    }

    pub(super) fn retained_integer_fingerprint(&self) -> Option<u64> {
        if self.is_mathematical_integer() {
            return Some(self.fingerprint());
        }
        if self.ty() != &KernelType::Integer {
            return None;
        }
        Some(self.mixed_integer_identity().fingerprint)
    }

    pub(super) fn remember_integer_identity(&self, term: &IntegerTerm) {
        if self.is_mathematical_integer() {
            return;
        }
        self.0.integer_identity.get_or_init(|| {
            let observation = match term {
                IntegerTerm::Machine(observation) => Some(observation.clone()),
                _ => None,
            };
            let key = term.shallow_key();
            let content = key.content_fingerprint(&term.slot_fingerprints());
            IntegerIdentity::retained(key, content, observation)
        });
    }

    fn mixed_integer_identity(&self) -> &IntegerIdentity {
        if let Some(identity) = self.0.integer_identity.get() {
            return identity;
        }
        let child_id =
            |child: &KernelTerm| child.retained_integer_exact_id().expect("Integer child");
        let child_fingerprint =
            |child: &KernelTerm| child.retained_integer_fingerprint().expect("Integer child");
        let mut pending = vec![(self, false)];
        while let Some((root, expanded)) = pending.pop() {
            if root.ty() != &KernelType::Integer
                || root.is_mathematical_integer()
                || root.0.integer_identity.get().is_some()
            {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            if !expanded {
                let children = match root.node() {
                    KernelTermNode::IntegerOperation { arguments, .. } => arguments.as_slice(),
                    KernelTermNode::If { arguments } => &arguments[1..],
                    KernelTermNode::Fold(fold) => fold.arguments.as_slice(),
                    KernelTermNode::Match(matched) => &matched.arguments[1..],
                    KernelTermNode::Call { arguments, .. } => arguments.as_slice(),
                    _ => &[],
                };
                if !children.is_empty() {
                    pending.push((root, true));
                    pending.extend(children.iter().rev().map(|child| (child, false)));
                    continue;
                }
            }
            let (key, slots, observation) = match root.node() {
                KernelTermNode::MachineObservation { .. } => {
                    let observation = root
                        .exact_shared_integer_observation()
                        .expect("retained Integer observation");
                    (
                        IntegerShallowKey::Machine(observation.id()),
                        vec![observation.fingerprint()],
                        Some(observation),
                    )
                }
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments,
                } => (
                    IntegerShallowKey::operation(
                        *operator,
                        child_id(&arguments[0]),
                        arguments.get(1).map(child_id),
                    ),
                    arguments.iter().map(child_fingerprint).collect(),
                    None,
                ),
                KernelTermNode::If {
                    arguments: [condition, yes, no],
                } => {
                    let condition =
                        crate::kernel::StoredConditionTerm::from_root(condition.clone())
                            .expect("Integer guard");
                    (
                        IntegerShallowKey::If(condition, child_id(yes), child_id(no)),
                        vec![child_fingerprint(yes), child_fingerprint(no)],
                        None,
                    )
                }
                KernelTermNode::Fold(fold) if fold.index == KernelFoldIndex::Integer => {
                    let [start, end, initial, body] = &fold.arguments;
                    (
                        IntegerShallowKey::RangeFold(
                            IntegerRangeIdentity::Integer(child_id(start), child_id(end)),
                            child_id(initial),
                            fold.accumulator,
                            fold.item,
                            child_id(body),
                        ),
                        [start, end, initial, body]
                            .into_iter()
                            .map(child_fingerprint)
                            .collect(),
                        None,
                    )
                }
                _ => {
                    let term = root.integer_native_compat().expect("Integer identity");
                    (term.shallow_key(), term.slot_fingerprints(), None)
                }
            };
            let content = key.content_fingerprint(&slots);
            root.0
                .integer_identity
                .get_or_init(|| IntegerIdentity::retained(key, content, observation));
        }
        self.0
            .integer_identity
            .get()
            .expect("registered Integer identity")
    }

    /// Exact observation used by Integer identity and rule W.
    pub(crate) fn exact_shared_integer_observation(&self) -> Option<SharedMachineIntegerTerm> {
        let KernelTermNode::MachineObservation { format, operand } = self.node() else {
            return None;
        };
        if let KernelTermNode::MachineObservationInput {
            observation,
            exact: true,
            ..
        } = operand.node()
        {
            return Some(observation.clone());
        }
        if let Some(observation) = self
            .0
            .integer_identity
            .get()
            .and_then(|identity| identity.observation.as_ref())
            && observation.shared_operand() == Some(operand)
        {
            return Some(observation.clone());
        }
        if matches!(
            operand.node(),
            KernelTermNode::MemoryLoad {
                written_point: true,
                ..
            }
        ) {
            return SharedMachineIntegerTerm::from_selected_read_root(*format, operand.clone());
        }
        if matches!(operand.node(), KernelTermNode::IntegerAddress { .. }) {
            return SharedMachineIntegerTerm::from_selected_address_root(*format, operand);
        }
        if operand.is_shared_machine_operand()
            && operand.ty() == &KernelType::Program(format.program_type())
        {
            SharedMachineIntegerTerm::from_shared(*format, operand.clone())
        } else {
            SharedMachineIntegerTerm::from_retained_input(*format, operand)
        }
    }

    pub(super) fn retained_range_endpoint(&self) -> Option<SharedMachineIntegerTerm> {
        match self.node() {
            KernelTermNode::MachineObservationInput {
                observation,
                exact: false,
                ..
            } => Some(observation.clone()),
            _ => None,
        }
    }

    pub(in crate::kernel) fn is_literal_integer_arithmetic(&self) -> bool {
        self.0.key.0.literal_integer_arithmetic
    }

    pub(in crate::kernel::primitives) fn intern(ty: KernelType, node: KernelTermNode) -> Self {
        crate::instrumentation::record_deterministic_work(match &node {
            KernelTermNode::IntegerOperation { arguments, .. } => arguments.len() + 1,
            KernelTermNode::MachineWordCall { name, arguments }
            | KernelTermNode::Call { name, arguments } => name.len() + arguments.len() + 1,
            KernelTermNode::IntegerLiteral(value) => value.bits() as usize + 1,
            _ => 1,
        });
        Self::intern_node(ty, node)
    }

    // Native Integer interning is a shallow identity lookup. Its callers
    // charge the operation or literal they construct, as before.
    pub(super) fn intern_native_integer(node: KernelTermNode) -> Self {
        Self::intern_node(KernelType::Integer, node)
    }

    fn intern_node(ty: KernelType, node: KernelTermNode) -> Self {
        Self::from_node_key(NodeKey::new(ty, node))
    }

    /// Intern a call node under its callee's declared result type.
    fn intern_call_node(
        ty: KernelType,
        name: String,
        arguments: Vec<Self>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        let node = KernelTermNode::Call { name, arguments };
        #[cfg(debug_assertions)]
        assert_declared_machine_call(&ty, &node, &declared);
        Self::from_node_key(NodeKey::new_declared(ty, node, declared))
    }

    /// [`Self::intern_call_node`], charged as an ordinary node intern.
    pub(in crate::kernel::primitives) fn charged_call_node(
        ty: KernelType,
        name: String,
        arguments: Vec<Self>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(name.len() + arguments.len() + 1);
        Self::intern_call_node(ty, name, arguments, declared)
    }

    /// A test fixture's call, whose callee declares a machine result at the
    /// call's own type.
    #[cfg(test)]
    pub(crate) fn fixture_call(ty: KernelType, name: String, arguments: Vec<Self>) -> Self {
        let declared = match &ty {
            KernelType::Program(program)
                if MachineIntegerType::from_program_type(*program).is_some() =>
            {
                crate::kernel::DeclaredResultType::declared(ty.clone())
            }
            _ => crate::kernel::DeclaredResultType::none(),
        };
        Self::charged_call_node(ty, name, arguments, declared)
    }

    /// The signed-arithmetic atom key of a call read at `int32`: a key in
    /// that context's format, not a call of the callee's declaration, so it
    /// is interned with none (the one exempt machine call constructor).
    pub(crate) fn signed_atom_key_call(name: String, arguments: Vec<Self>) -> Self {
        crate::instrumentation::record_deterministic_work(name.len() + arguments.len() + 1);
        Self::from_node_key(NodeKey::new_declared(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            KernelTermNode::Call { name, arguments },
            crate::kernel::DeclaredResultType::none(),
        ))
    }

    /// The result type this call's callee declares; none for other nodes.
    pub(crate) fn declared_result(&self) -> &crate::kernel::DeclaredResultType {
        &self.0.key.0.declared
    }

    fn from_node_key(key: NodeKey) -> Self {
        static INTERNER: OnceLock<Mutex<Interner>> = OnceLock::new();
        INTERNER
            .get_or_init(Default::default)
            .lock()
            .expect("kernel term interner poisoned")
            .intern(key)
    }
    /// The fingerprint this term's reading at `format` has, built or not:
    /// [`Self::with_machine_observation_type`] of a root that is not a
    /// conditional or match interns this term's node at `format`.
    pub(crate) fn fingerprint_at(&self, format: MachineIntegerType) -> u64 {
        if self.ty() == &KernelType::Program(format.program_type()) {
            return self.fingerprint();
        }
        NodeKey::content_fingerprint(
            &KernelType::Program(format.program_type()),
            self.node(),
            self.declared_result(),
        )
    }

    /// This root's [`ErasedRoot`]: its node at the signed format of its width,
    /// looked up in the erased-root interner by one shallow key. Nothing is
    /// stored on the term; a holder of the result keeps its id alive. `None`
    /// for a non-machine-integer root, a conditional or match (whose readings
    /// retype their arms), and an address observation (whose key carries the
    /// arena its reading is interned in).
    pub(crate) fn erased_root(&self) -> Option<ErasedRoot> {
        let KernelType::Program(program) = self.ty() else {
            return None;
        };
        let format = MachineIntegerType::from_program_type(*program)?;
        if matches!(
            self.node(),
            KernelTermNode::If { .. }
                | KernelTermNode::Match(_)
                | KernelTermNode::IntegerAddress { .. }
        ) {
            return None;
        }
        let canonical = KernelType::Program(format.signed_of_width().program_type());
        let key = if self.ty() == &canonical {
            self.0.key.clone()
        } else {
            NodeKey::new_declared(
                canonical,
                self.node().clone(),
                self.declared_result().clone(),
            )
        };
        static ROOTS: OnceLock<Mutex<ErasedRootInterner>> = OnceLock::new();
        Some(
            ROOTS
                .get_or_init(Default::default)
                .lock()
                .expect("erased root interner poisoned")
                .intern(key),
        )
    }

    pub fn ty(&self) -> &KernelType {
        &self.0.key.0.ty
    }
    pub fn node(&self) -> &KernelTermNode {
        &self.0.key.0.node
    }
    /// Immediate expression operands; unmigrated leaves remain opaque.
    pub fn children(&self) -> &[Self] {
        node_children(self.node())
    }

    /// Whether a binder variable occurs among this term's operands
    /// (see [`Self::children`]); cached on the node.
    pub(crate) fn mentions_binder(&self) -> bool {
        self.0.key.0.mentions_binder
    }

    pub(crate) fn bool_cast(
        destination: MachineIntegerType,
        operand: KernelTerm,
    ) -> Result<Self, &'static str> {
        if operand.ty() != &KernelType::Bool {
            return Err("Boolean conversion requires a Bool operand");
        }
        Ok(Self::intern(
            KernelType::Program(destination.program_type()),
            KernelTermNode::BoolCast {
                destination,
                operand,
            },
        ))
    }

    pub(crate) fn integer_to_machine(
        destination: MachineIntegerType,
        operand: KernelTerm,
    ) -> Result<Self, &'static str> {
        if operand.ty() != &KernelType::Integer {
            return Err("machine conversion requires an Integer operand");
        }
        Ok(Self::intern(
            KernelType::Program(destination.program_type()),
            KernelTermNode::IntegerToMachine {
                destination,
                operand,
            },
        ))
    }

    pub fn integer_literal(value: BigInt) -> Self {
        Self::intern(KernelType::Integer, KernelTermNode::IntegerLiteral(value))
    }
    pub fn variable(ty: KernelType, variable: Variable) -> Self {
        Self::intern(ty, KernelTermNode::Variable(variable))
    }
    /// Select a decided branch and collapse redundant choices using the
    /// result sort's own notion of syntax. Callers retaining an exact rewrite
    /// can keep equal arms. A pointer choice may collapse only if the complete
    /// producers agree, including their provenance and access metadata.
    pub(in crate::kernel) fn conditional(
        ty: KernelType,
        [guard, yes, no]: [Self; 3],
        preserve_equal_arms: bool,
    ) -> Self {
        if let KernelTermNode::BoolLiteral(value) = guard.node() {
            return if *value { yes } else { no };
        }
        if !preserve_equal_arms {
            let same = match &ty {
                KernelType::Bool => {
                    BooleanOperandView::Shared(&yes).syntax_equal(BooleanOperandView::Shared(&no))
                }
                KernelType::Integer => yes.integer_native_syntax_equal(&no),
                KernelType::Algebraic(_) => yes.algebraic_syntax_equal(&no),
                KernelType::Program(program)
                    if MachineIntegerType::from_program_type(*program).is_some() =>
                {
                    crate::kernel::shared_machine_syntax_equal(&yes, &no)
                }
                _ => yes == no,
            };
            if same {
                return yes;
            }
        }
        if ty == KernelType::Bool {
            return Self::boolean_choice([guard, yes, no]);
        }
        Self::conditional_raw(ty, [guard, yes, no])
    }

    /// Raw imports and exact rewrites preserve all three children.
    pub(crate) fn conditional_raw(ty: KernelType, arguments: [Self; 3]) -> Self {
        debug_assert_eq!(arguments[0].ty(), &KernelType::Bool);
        Self::intern(ty, KernelTermNode::If { arguments })
    }
    pub(crate) fn integer_if_raw(arguments: [Self; 3]) -> Self {
        Self::conditional_raw(KernelType::Integer, arguments)
    }
    pub fn integer_operation(
        operator: KernelIntegerOperator,
        arguments: Vec<Self>,
    ) -> Result<Self, &'static str> {
        let arity = if operator == KernelIntegerOperator::Negate {
            1
        } else {
            2
        };
        if arguments.len() != arity || arguments.iter().any(|arg| arg.ty() != &KernelType::Integer)
        {
            return Err("Integer operation requires Integer operands of the declared arity");
        }
        Ok(Self::intern(
            KernelType::Integer,
            KernelTermNode::IntegerOperation {
                operator,
                arguments,
            },
        ))
    }
    /// This node read at another machine format. A call keeps its callee's
    /// declared result type: reading the word differently does not change
    /// what the callee declares.
    pub(in crate::kernel::primitives) fn reread_at(&self, format: MachineIntegerType) -> Self {
        let ty = KernelType::Program(format.program_type());
        if let KernelTermNode::Call { name, arguments } = self.node() {
            return Self::charged_call_node(
                ty,
                name.clone(),
                arguments.clone(),
                self.declared_result().clone(),
            );
        }
        Self::intern(ty, self.node().clone())
    }
    /// This call with rewritten arguments. The callee, and so its declared
    /// result type, is unchanged.
    pub(crate) fn with_call_arguments(&self, arguments: Vec<Self>) -> Option<Self> {
        let KernelTermNode::Call { name, .. } = self.node() else {
            return None;
        };
        Some(Self::charged_call_node(
            self.ty().clone(),
            name.clone(),
            arguments,
            self.declared_result().clone(),
        ))
    }
    /// A call whose callee declares no machine result: a Boolean or other
    /// non-machine call, or a named synthetic key. Called after the existing
    /// declaration checker resolves the signature.
    pub(crate) fn checked_call(ty: KernelType, name: String, arguments: Vec<Self>) -> Self {
        Self::charged_call_node(
            ty,
            name,
            arguments,
            crate::kernel::DeclaredResultType::none(),
        )
    }

    /// A call made where its callee's declaration is in hand: `declared` is
    /// that declaration's result type, part of the node's key.
    pub(crate) fn declared_call(
        ty: KernelType,
        name: String,
        arguments: Vec<Self>,
        declared: KernelType,
    ) -> Self {
        Self::charged_call_node(
            ty,
            name,
            arguments,
            crate::kernel::DeclaredResultType::declared(declared),
        )
    }

    /// A call of `application`'s callee, keyed by its declared result type.
    pub(in crate::kernel::primitives) fn application_call(
        ty: KernelType,
        application: &SharedPureApplication,
        arguments: Vec<Self>,
    ) -> Self {
        Self::charged_call_node(
            ty,
            application.name().into(),
            arguments,
            application.declared().clone(),
        )
    }
    pub(crate) fn machine_word_call(
        format: MachineIntegerType,
        name: String,
        arguments: Vec<Self>,
    ) -> Self {
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineWordCall { name, arguments },
        )
    }
    /// Whether the producer can furnish its exact written machine syntax.
    pub(in crate::kernel::primitives) fn has_known_machine_output(&self) -> bool {
        self.0.key.0.known_machine_output
    }

    /// Retain an already-native opaque machine operand at a shared parent.
    /// The identity belongs to its explicit typed input, never to an export of
    /// a shared tree.
    pub(crate) fn retained_machine_operand(
        format: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> Self {
        Self::retained_machine_operand_in(&mut KernelTermImport::default(), format, operand)
    }

    pub(in crate::kernel) fn retained_machine_operand_in(
        import: &mut KernelTermImport,
        format: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> Self {
        match operand {
            MachineOperandView::Shared(root) => root.with_machine_observation_type(format),
            MachineOperandView::Old(OldMachineTerm::RetainedBinary {
                format: operator_format,
                op,
                left,
                right,
            }) => {
                let root = Self::from_stored_binary(format, *operator_format, *op, [left, right]);
                import.retained_operator_input(&root, format)
            }
            MachineOperandView::Old(OldMachineTerm::RetainedUnary(unary)) => {
                unary.root().with_machine_observation_type(format)
            }
            MachineOperandView::Old(_) if operand.cast().is_some() => {
                let (encoding, source, destination, child) = operand.cast().unwrap();
                Self::machine_cast_shared(
                    encoding,
                    source,
                    destination,
                    Self::retained_machine_operand_in(import, source, child),
                )
                .with_machine_observation_type(format)
            }
            MachineOperandView::Old(OldMachineTerm::If {
                condition,
                then_term,
                else_term,
            }) => Self::machine_if_shared(
                format,
                [
                    condition.kernel_operand(),
                    Self::retained_machine_operand_in(
                        import,
                        format,
                        MachineOperandView::Old(then_term),
                    ),
                    Self::retained_machine_operand_in(
                        import,
                        format,
                        MachineOperandView::Old(else_term),
                    ),
                ],
            ),
            MachineOperandView::Old(value) => import.retained_word(format, value),
        }
    }

    /// Import a complete operand for a numeric observation. Partial
    /// arithmetic admission is a checker predicate, not a choice of syntax.
    pub(crate) fn retained_native_machine_operand(
        format: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Self {
        KernelTermImport::default().retained_word(format, value)
    }

    /// Preserve the exact native operand for an output that must reproduce
    /// its written syntax. Compound inputs can carry distinct declaration
    /// metadata even when they compare equal.
    pub(in crate::kernel) fn written_machine_operand(
        format: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Self {
        Self::owned_written_machine_operand(format, value.clone())
    }

    /// Retain a written operand at a new parent without resolving a named read.
    pub(crate) fn written_machine_operand_view(
        format: MachineIntegerType,
        operand: MachineOperandView<'_>,
    ) -> Self {
        match operand {
            MachineOperandView::Shared(root) => root.with_machine_observation_type(format),
            MachineOperandView::Old(word) => Self::written_machine_operand(format, word),
        }
    }

    pub(in crate::kernel) fn owned_written_machine_operand(
        format: MachineIntegerType,
        value: OldMachineTerm,
    ) -> Self {
        if let OldMachineTerm::PureApplicationCount(application) = &value {
            return Self::count_for_observation(format, application, false);
        }
        if let OldMachineTerm::RetainedBinary {
            format: operator_format,
            op,
            left,
            right,
        } = &value
        {
            return Self::from_stored_binary(format, *operator_format, *op, [left, right]);
        }
        if let OldMachineTerm::RetainedUnary(unary) = &value {
            return unary.root().with_machine_observation_type(format);
        }
        if let Some(root) = Self::from_written_machine_leaf(format, &value) {
            return root;
        }
        if let OldMachineTerm::PureFunctionApplication { name, arguments } = value {
            return Self::written_word_call(
                format,
                name,
                arguments.into_iter().map(WrittenWordSlot::from),
            );
        }
        Self::from_written_word_slot(format, value.into())
    }

    pub(in crate::kernel) fn written_mixed_call(
        format: MachineIntegerType,
        name: String,
        arguments: Vec<PureFunctionArgument>,
        declared: DeclaredResultType,
    ) -> Self {
        let slot = WrittenWordSlot::mixed_call(name, arguments, declared);
        Self::from_written_word_slot(format, slot)
    }

    /// The call result has its own format. Each slot brings its own producer or raw word.
    pub(in crate::kernel) fn written_word_call(
        format: MachineIntegerType,
        name: String,
        slots: impl IntoIterator<Item = WrittenWordSlot>,
    ) -> Self {
        Self::from_written_word_input(format, WrittenWordInput::from_call(name, slots))
    }

    #[cfg(test)]
    pub(in crate::kernel::primitives) fn from_owned_machine_leaf(
        format: MachineIntegerType,
        leaf: WrittenOperandLeaf,
    ) -> Self {
        Self::from_written_word_slot(format, WrittenWordSlot::leaf_slot(leaf))
    }

    /// The formats whose owned reads are interned as typed descriptors, not
    /// written slots (P3: UInt64 in step 1, Int64 in step 3, the 32-bit formats in step 4, the 16- and 8-bit formats in step 5).
    pub(in crate::kernel) const fn owns_reads_as_descriptor(format: MachineIntegerType) -> bool {
        matches!(
            format,
            MachineIntegerType::UInt64
                | MachineIntegerType::Int64
                | MachineIntegerType::Int32
                | MachineIntegerType::UInt32
                | MachineIntegerType::Int16
                | MachineIntegerType::UInt16
                | MachineIntegerType::Int8
                | MachineIntegerType::UInt8
        )
    }

    pub(in crate::kernel) fn from_owned_machine_read(
        format: MachineIntegerType,
        read: WrittenMachineRead,
    ) -> Self {
        // An owned read of a descriptor format is its typed descriptor when
        // its load decodes that format, the form `owned_integer_read` names.
        // Another decoding of the cell, and an inline block whose export
        // re-interns it (`Load::at_shared`), keep the written slot.
        if let Some(descriptor) = Self::owned_read_descriptor(format, &read) {
            return descriptor;
        }
        Self::from_written_word_slot(format, WrittenWordSlot::Read(read, OnceLock::new()))
    }

    /// The typed descriptor of an owned read, when `format` owns its reads
    /// as descriptors and the read decodes that format.
    pub(in crate::kernel) fn owned_read_descriptor(
        format: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> Option<Self> {
        if !Self::owns_reads_as_descriptor(format)
            || LoadKind::of_type(format.program_type()) != Some(read.written_read_parts().2)
            || !read.written_read_parts().1.shared().export_keeps_handle()
        {
            return None;
        }
        Some(read.producer(format))
    }

    pub(in crate::kernel::primitives) fn exact_written_scalar_atom(
        &self,
    ) -> Option<ExactWrittenKey<'static>> {
        written_word::exact_atom_from_root(self)
    }

    pub(in crate::kernel) fn from_written_word_slot(
        format: MachineIntegerType,
        slot: WrittenWordSlot,
    ) -> Self {
        Self::from_written_word_input(format, WrittenWordInput::Word(slot))
    }

    fn from_written_word_input(format: MachineIntegerType, value: WrittenWordInput) -> Self {
        // A whole 64-bit address word is the address observation import
        // builds, so both producers of one word intern one node.
        if matches!(
            format,
            MachineIntegerType::Int64 | MachineIntegerType::UInt64
        ) && let WrittenWordInput::Word(WrittenWordSlot::Address(address, class, _)) = &value
        {
            return Self::numeric_address_term(format, address, class.clone());
        }
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::WrittenMachine(KernelWrittenMachine::expression(format, value)),
        )
    }

    /// An opaque address index already owns its exact producer syntax and
    /// semantic identity. Keep both through offset import and checked reads.
    /// The index retains its machine root, including the written root of
    /// a selected observation such as `(uint64)p`.
    pub(super) fn retain_address_index(index: &SharedMachineIntegerTerm) -> Self {
        index.producer().clone()
    }

    /// Numeric observation identity is distinct from a producer's exact payload
    /// identity. Only observation construction uses this leaf; address indices
    /// and stored results retain their original producer metadata.
    pub(crate) fn machine_observation_leaf(
        format: MachineIntegerType,
        observation: SharedMachineIntegerTerm,
    ) -> Self {
        Self::machine_observation_input(format, observation, false)
    }

    pub(super) fn machine_observation_input(
        format: MachineIntegerType,
        observation: SharedMachineIntegerTerm,
        exact: bool,
    ) -> Self {
        Self::intern(
            KernelType::Program(format.program_type()),
            KernelTermNode::MachineObservationInput {
                format,
                observation,
                exact,
            },
        )
    }

    /// Observe the selected written descriptor through its producer. Identity
    /// follows its native equality contract, and output borrows that same slot.
    pub(super) fn observe_written_argument(source: &Self) -> Self {
        debug_assert!(source.written_argument().is_some());
        Self::intern(
            source.ty().clone(),
            KernelTermNode::ObservedArgument(KernelObservedArgument(source.clone())),
        )
    }

    /// An observation of a written `argument`, as observation normalizes a
    /// native descriptor.
    #[cfg(test)]
    pub(crate) fn observed_written_argument_for_test(argument: PureFunctionArgument) -> Self {
        Self::observe_written_argument(&Self::native_descriptor(argument))
    }

    fn written_call_argument(application: &SharedPureApplication, index: usize) -> Self {
        let slot = KernelCallArgument {
            application: application.clone(),
            index,
        };
        let ty = match application.argument_slot(index).expect("written call slot") {
            ApplicationArgumentView::Scalar(producer) => {
                KernelType::Program(producer.program_type())
            }
            ApplicationArgumentView::Descriptor(argument) => Self::native_argument_type(argument),
        };
        Self::intern(ty, KernelTermNode::CallArgument(slot))
    }

    fn imported_scalar(ty: ProgramType, value: &OldMachineTerm) -> Self {
        Self::exact_scalar_input(ty, WrittenWordInput::new(value.clone()))
    }

    #[cfg(test)]
    pub(in crate::kernel) fn owned_imported_scalar(ty: ProgramType, slot: WrittenWordSlot) -> Self {
        Self::exact_scalar_input(ty, WrittenWordInput::Word(slot))
    }

    /// Keep an unrecognized floating signature opaque when a substitution
    /// changes its argument slots. Rebuilding it cannot change its signature.
    pub(in crate::kernel) fn opaque_float_call(
        format: KernelFloatType,
        name: String,
        arguments: Vec<WrittenWordSlot>,
    ) -> Self {
        Self::exact_scalar_input(
            format.program_type(),
            WrittenWordInput::from_call(name, arguments),
        )
    }

    /// An exact bit replacement of an opaque float signature keeps the
    /// written carrier of a literal and the producer of any opaque argument.
    pub(in crate::kernel) fn opaque_float_replacement(
        format: KernelFloatType,
        replacement: &KernelTerm,
    ) -> Option<Self> {
        Some(
            WrittenWordSlot::rewritten_argument(replacement.clone())?
                .numeric_operand(format.program_type()),
        )
    }

    fn exact_scalar_input(ty: ProgramType, input: WrittenWordInput) -> Self {
        Self::intern(
            KernelType::Program(ty),
            KernelTermNode::ImportedScalar(KernelImportedScalar {
                carrier: ty,
                observed_key: None,
                source: ExactWordInput::new(input),
            }),
        )
    }

    pub(super) fn observe_imported_scalar(&self, input: &KernelImportedScalar) -> Self {
        if !input.is_exact() {
            return self.clone();
        }
        Self::intern(
            self.ty().clone(),
            KernelTermNode::ImportedScalar(KernelImportedScalar {
                carrier: input.carrier,
                source: input.source.clone(),
                observed_key: Some(self.scalar_storage_key()),
            }),
        )
    }

    pub(crate) fn requires_native_argument_input(&self) -> bool {
        matches!(
            self.node(),
            KernelTermNode::NativeDescriptor(_)
                | KernelTermNode::ObservedArgument(_)
                | KernelTermNode::ImportedScalar(_)
        )
    }

    /// The selected C machine argument, including its exact result carrier.
    pub(in crate::kernel) fn written_machine_slot(
        &self,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let producer = self.written_scalar_slot()?;
        if producer.is_pointer_integer() {
            return None;
        }
        MachineIntegerType::from_program_type(producer.program_type())?;
        Some(producer)
    }

    pub(in crate::kernel) fn written_scalar_slot(
        &self,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let slot = match self.node() {
            KernelTermNode::CallArgument(argument) => argument,
            KernelTermNode::ObservedArgument(argument) => return argument.0.written_scalar_slot(),
            _ => return None,
        };
        slot.application.written_scalar_argument(slot.index)
    }

    /// Borrow an explicitly written argument or a still-native input.
    /// A program reader requests the value from its owner. The same slot
    /// can independently supply a machine argument without a program output.
    pub(crate) fn written_program_argument(&self) -> Option<&ProgramValue> {
        if let Some(slot) = self.written_scalar_slot() {
            return Some(slot.old_form());
        }
        match self.written_argument()? {
            PureFunctionArgument::Value(value) => Some(value),
            _ => None,
        }
    }

    pub(crate) fn written_argument(&self) -> Option<&PureFunctionArgument> {
        match self.node() {
            KernelTermNode::CallArgument(argument) => Some(argument.value()),
            KernelTermNode::ObservedArgument(argument) => Some(argument.value()),
            KernelTermNode::NativeDescriptor(descriptor) => Some(&descriptor.0),
            _ => None,
        }
    }

    pub(in crate::kernel::primitives) fn captured_machine_argument(
        &self,
    ) -> Option<&SharedMachineIntegerTerm> {
        if !matches!(
            self.node(),
            KernelTermNode::CallArgument(_) | KernelTermNode::ObservedArgument(_)
        ) || self.written_scalar_slot().is_some()
        {
            return None;
        }
        let PureFunctionArgument::SharedMachine(operand) = self.written_argument()? else {
            return None;
        };
        (self.ty() == &KernelType::Program(operand.ty().program_type())).then_some(operand)
    }

    fn native_descriptor(descriptor: PureFunctionArgument) -> Self {
        Self::intern(
            Self::native_argument_type(&descriptor),
            KernelTermNode::NativeDescriptor(KernelNativeDescriptor(
                Arc::new(descriptor),
                crate::kernel::creation_sequence::next(),
            )),
        )
    }

    fn native_argument_type(argument: &PureFunctionArgument) -> KernelType {
        match argument {
            PureFunctionArgument::Integer(_) => KernelType::Integer,
            PureFunctionArgument::Value(value) => KernelType::Program(value.program_type()),
            PureFunctionArgument::SharedMachine(value) => {
                KernelType::Program(value.ty().program_type())
            }
            PureFunctionArgument::Algebraic(value) => {
                KernelType::Algebraic(value.algebraic_type.clone())
            }
            PureFunctionArgument::ArrayRef { element_type, .. } => {
                KernelType::ArrayRef(*element_type)
            }
        }
    }
}

/// One conversion per shared source node, including shared call arguments.
/// This bridge is removed as producers construct KernelTerm directly.
#[derive(Default)]
pub(crate) struct KernelTermImport {
    // Stored native field inputs preserve argument carrier forms. Numeric
    // checking/producer imports keep their existing common-operand policy.
    exact_field_inputs: bool,
    // Index producers can retain their supplied native tree unless import
    // expanded a registered read.
    pub(super) machine_input_requires_export: bool,
}
impl KernelTermImport {
    pub(crate) fn for_exact_field_inputs() -> Self {
        Self {
            exact_field_inputs: true,
            ..Self::default()
        }
    }

    /// Ordinary integers already own their exact written root. Complete pointer
    /// words and other descriptors still need the current import context.
    pub(in crate::kernel) fn program_value(&mut self, value: &ProgramValue) -> KernelTerm {
        self.structural_program_value(value).unwrap_or_else(|| {
            KernelTerm::native_descriptor(PureFunctionArgument::from(value.clone()))
        })
    }

    /// Import a borrowed value directly. Only an opaque descriptor needs
    /// to own the supplied program value at the argument boundary.
    fn structural_program_value(&mut self, value: &ProgramValue) -> Option<KernelTerm> {
        Some(match value {
            integer_c_value!(_) => value
                .written_integer_root()
                .expect("machine producer")
                .1
                .clone(),
            ProgramValue::Float32(bits) => bits.root().clone(),
            ProgramValue::Float64(bits) => bits.root().clone(),
            ProgramValue::Bool(word) => {
                if let Some(bit) = word.bool_constant_value() {
                    KernelTerm::boolean_literal(bit)
                } else if let Some(variable) = word.written_variable() {
                    KernelTerm::variable(KernelType::Program(ProgramType::Bool), *variable)
                } else if let Some((MachineIntegerType::UInt8, condition)) = word.cast_operand()
                    && BooleanOperandView::Shared(condition).constant().is_none()
                {
                    condition.clone()
                } else if let MachineOperandView::Shared(root) = word.operand_view()
                    && matches!(root.node(), KernelTermNode::Match(_))
                {
                    root.clone()
                } else {
                    // Raw C words preserve their own width and syntax.
                    return None;
                }
            }
            ProgramValue::Parameter(value) => KernelTerm::program_parameter(self.algebraic(value)),
            ProgramValue::Pointer(value) => {
                KernelTerm::shared_pointer_value(value.shared().clone())
            }
            // Void has no expression. The complete pointer word must retain
            // the pointer record along with the numeric projection.
            ProgramValue::Void | ProgramValue::PointerInteger(_) => return None,
        })
    }

    pub(crate) fn argument(&mut self, argument: &PureFunctionArgument) -> KernelTerm {
        if let Some(root) = self.structural_argument(argument) {
            return root;
        }
        let descriptor = match argument {
            PureFunctionArgument::Value(
                ProgramValue::Void | ProgramValue::PointerInteger(_) | ProgramValue::Bool(_),
            )
            | PureFunctionArgument::ArrayRef { .. } => argument.clone(),
            _ => unreachable!("supported expression did not import"),
        };
        KernelTerm::native_descriptor(descriptor)
    }

    pub(super) fn structural_argument(
        &mut self,
        argument: &PureFunctionArgument,
    ) -> Option<KernelTerm> {
        let root = match argument {
            PureFunctionArgument::Algebraic(value) => match value.root() {
                Some(root) => root.clone(),
                None => self.algebraic(value),
            },
            PureFunctionArgument::Integer(value) => self.integer(value),
            PureFunctionArgument::SharedMachine(value) => match value.call_operand() {
                Some(root) => root,
                // Exact word calls keep their slots until the argument is
                // imported. Use this importer's read selection on those slots.
                None => self
                    .machine_operator_input(value.producer(), value.ty())
                    .expect("retained machine call argument"),
            },
            PureFunctionArgument::Value(value) => return self.structural_program_value(value),
            PureFunctionArgument::ArrayRef {
                point,
                pointer,
                element_type,
            } => match pointer {
                ProgramValue::Pointer(pointer) => KernelTerm::shared_array_reference(
                    point.clone(),
                    KernelTerm::shared_pointer_value(pointer.shared().clone()),
                    *element_type,
                ),
                // Preserve the existing refusal boundary for a non-pointer
                // descriptor rather than inventing an address for it.
                _ => return None,
            },
        };
        Some(root)
    }
    pub(crate) fn integer(&mut self, term: &SharedIntegerTerm) -> KernelTerm {
        term.root().clone()
    }

    pub(super) fn integer_input(&mut self, term: &IntegerTerm) -> KernelTerm {
        use KernelIntegerOperator as Op;
        match term {
            IntegerTerm::Constant(value) => KernelTerm::integer_literal(value.clone()),
            IntegerTerm::Variable(variable) => KernelTerm::variable(KernelType::Integer, *variable),
            IntegerTerm::Machine(machine) => {
                KernelTerm::intern_native_integer(KernelTermNode::MachineObservation {
                    format: machine.ty(),
                    operand: machine.producer().clone(),
                })
            }
            IntegerTerm::Negate(inner) => {
                KernelTerm::intern_native_integer(KernelTermNode::IntegerOperation {
                    operator: Op::Negate,
                    arguments: vec![self.integer(inner)],
                })
            }
            IntegerTerm::Add(a, b)
            | IntegerTerm::Subtract(a, b)
            | IntegerTerm::Multiply(a, b)
            | IntegerTerm::TruncatingQuotient(a, b)
            | IntegerTerm::TruncatingRemainder(a, b) => {
                let operator = match term {
                    IntegerTerm::Add(..) => Op::Add,
                    IntegerTerm::Subtract(..) => Op::Subtract,
                    IntegerTerm::Multiply(..) => Op::Multiply,
                    IntegerTerm::TruncatingQuotient(..) => Op::TruncatingQuotient,
                    _ => Op::TruncatingRemainder,
                };
                KernelTerm::intern_native_integer(KernelTermNode::IntegerOperation {
                    operator,
                    arguments: vec![self.integer(a), self.integer(b)],
                })
            }
            IntegerTerm::PureFunctionApplication(application) => {
                let arguments = (0..application.arity())
                    .map(|index| {
                        application.common_argument(index).unwrap_or_else(|| {
                            KernelTerm::written_call_argument(application, index)
                        })
                    })
                    .collect();
                let root = KernelTerm::intern_call_node(
                    KernelType::Integer,
                    application.name().into(),
                    arguments,
                    application.declared().clone(),
                );
                root.0
                    .machine_leaf
                    .0
                    .get_or_init(|| MachineLeaf::Application(application.clone()));
                root
            }
            IntegerTerm::If {
                condition,
                then_term,
                else_term,
            } => KernelTerm::intern_native_integer(KernelTermNode::If {
                arguments: [
                    self.stored_condition(condition),
                    self.integer(then_term),
                    self.integer(else_term),
                ],
            }),
            IntegerTerm::RangeFold { .. } => KernelFold::import_integer(self, term)
                .expect("Integer fold payload")
                .into_term(),
            IntegerTerm::AlgebraicMatch { .. } => KernelMatch::import_integer(self, term)
                .expect("Integer match payload")
                .into_term(),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms as roots;

    #[test]
    fn retained_integer_handles_have_constant_work_across_sessions() {
        use crate::instrumentation::measure_deterministic_work;
        let source: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(87654329)),
            then_term: IntegerTerm::constant_i64(17).into(),
            else_term: IntegerTerm::constant_i64(18).into(),
        }
        .into();
        let import = || {
            let _session = crate::kernel::VerificationSession::enter();
            let (term, cold) =
                measure_deterministic_work(|| KernelTermImport::default().integer(&source));
            let (again, warm) =
                measure_deterministic_work(|| KernelTermImport::default().integer(&source));
            assert_eq!(term, again);
            assert_eq!((cold, warm), (0, 0));
            (term, cold)
        };
        let first = import();
        let second = import();
        assert_eq!(
            first, second,
            "retained nodes must not change a later run's work or identity"
        );
        let export = || {
            let _session = crate::kernel::VerificationSession::enter();
            let (value, cold) = measure_deterministic_work(|| {
                KernelTermExport::default().integer(&first.0).unwrap()
            });
            let (again, warm) = measure_deterministic_work(|| {
                KernelTermExport::default().integer(&first.0).unwrap()
            });
            assert_eq!(value, again);
            assert_eq!(value, source);
            assert_eq!((cold, warm), (0, 0));
            cold
        };
        assert_eq!(export(), export());
    }

    #[test]
    fn a_stored_literal_lends_its_root_without_retaining_it_forever() {
        let bits = (1_u128 << 127) | 0xc3b9_004e_78a1;
        let format = MachineIntegerType::UInt128;
        let root = KernelTerm::machine_word(format, bits)
            .with_machine_observation_type(MachineIntegerType::Int128);
        let weak = root.downgrade();
        let borrowed = MachineOperandView::Shared(&root);
        assert!(std::ptr::eq(borrowed.literal_root().unwrap(), &root));
        assert_eq!(
            borrowed.direct_literal().unwrap().written_bits(),
            (format, bits)
        );
        let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let output = stored.operand_view();
        assert_eq!(output.written_literal_bits(), Some((format, bits)));
        assert!(std::ptr::eq(
            output.literal_root().unwrap(),
            stored.operand_root()
        ));
        assert_eq!(
            KernelTermImport::default()
                .machine_operator_input(stored.operand_root(), MachineIntegerType::Int128),
            Some(root.clone())
        );
        assert!(!root.has_cached_native_argument());
        assert!(!stored.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        drop(root);
        assert!(weak.upgrade().is_some());
        drop(stored);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn integer_handles_share_the_same_root_without_a_native_view() {
        let source: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(87654321)),
            then_term: IntegerTerm::constant_i64(19).into(),
            else_term: IntegerTerm::constant_i64(20).into(),
        }
        .into();
        let weak = source.downgrade();
        let common = KernelTermImport::default().integer(&source);
        drop(source);
        assert_eq!(weak.upgrade().as_ref(), Some(&common));
        assert_eq!(common.ty(), &KernelType::Integer);
        let reconstructed = KernelTermExport::default().integer(&common).unwrap();
        assert_eq!(reconstructed.root(), &common);
        assert!(!common.has_cached_native_argument());
        drop((reconstructed, common));
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn mathematical_integer_uses_common_identity_across_sessions() {
        use crate::instrumentation::measure_deterministic_work;
        let input = IntegerTerm::Add(
            IntegerTerm::Variable(Variable(87654327)).into(),
            IntegerTerm::constant_i64(21).into(),
        );
        let source = SharedIntegerTerm::intern(input.clone());
        let root = source.mathematical_root().unwrap();
        for _ in 0..2 {
            let _session = crate::kernel::VerificationSession::enter();
            let (imported, import_work) =
                measure_deterministic_work(|| KernelTermImport::default().integer(&source));
            let (exported, export_work) = measure_deterministic_work(|| {
                KernelTermExport::default().integer(&imported).unwrap()
            });
            assert_eq!(&imported, root);
            assert_eq!(exported, source);
            assert_eq!((import_work, export_work), (0, 0));
            assert!(!root.has_cached_native_argument());
        }
        assert_eq!(&input, source.as_ref());
        let weak = Arc::downgrade(&root.0);
        drop(source);
        assert!(weak.upgrade().is_none());
    }

    #[test]
    fn shared_observation_keeps_identity_across_lazy_boxing_and_source_drop() {
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let leaf = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(87654325),
            );
            let operand =
                KernelTerm::arithmetic_binary(format, MachineBinaryOp::Add, [leaf.clone(), leaf])
                    .unwrap();
            let observation =
                SharedMachineIntegerTerm::from_shared(format, operand.clone()).unwrap();
            assert!(!observation.has_boxed_operand());
            assert!(observation.value_reading().is_none());
            assert!(!observation.has_boxed_operand());
            let source: SharedIntegerTerm = IntegerTerm::Machine(observation.clone()).into();
            let common = KernelTermImport::default().integer(&source);
            assert_eq!(common.children()[0], operand);
            assert_eq!(source.root(), &common);
            assert!(!common.has_cached_native_argument());
            drop(source);
            super::super::integer::clear_machine_observation_memo();
            let restored = KernelTermExport::default().integer(&common).unwrap();
            let IntegerTerm::Machine(restored) = restored.as_ref() else {
                panic!("machine observation");
            };
            assert_eq!(restored.id(), observation.id());
            assert!(!observation.has_boxed_operand());
            let retained = crate::kernel::StoredProgramValue::from(
                crate::kernel::ExecutionValue::Shared(operand.clone()),
            );
            assert!(!observation.has_boxed_operand());
            assert!(!retained.retained().has_written_machine_output());
            let value = retained.old_form();
            assert!(retained.retained().has_written_machine_output());
            let (carrier, root) = value.written_integer_root().unwrap();
            assert_eq!(carrier, format);
            assert_eq!(root, &operand);
            let result = SharedMachineIntegerTerm::from_shared(carrier, root.clone()).unwrap();
            assert_eq!(result.id(), observation.id());
            assert_eq!(restored.producer(), root);
            assert!(std::ptr::eq(value, retained.old_form()));
            assert!(observation.has_boxed_operand());
            assert!(
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int8, operand).is_none()
            );
        }
    }

    #[test]
    fn atomic_shared_observation_needs_no_forward_integer_link() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let operand = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(87654326),
        );
        let observation = SharedMachineIntegerTerm::from_shared(format, operand).unwrap();
        let source: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
        let common = KernelTermImport::default().integer(&source);
        let restored = KernelTermExport::default().integer(&common).unwrap();
        assert_eq!(restored, source);
        assert_eq!(source.root(), &common);
        assert!(!common.has_cached_native_argument());
        assert_eq!(KernelTermImport::default().integer(&source), common);
    }

    #[test]
    fn integer_conversion_retains_the_root_across_an_opaque_call_argument() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let value = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "opaque_argument".into(),
            vec![PureFunctionArgument::from(
                crate::kernel::test_terms::int32_read_value(
                    ProgramPoint::at(&(crate::kernel::intern_memory(SymbolicMemory::new()))),
                    Address::symbolic(Variable(87654328)),
                ),
            )],
        ));
        let operand: SharedIntegerTerm = value.into();
        let root = crate::kernel::test_terms::integer_to_machine(format, operand.clone());
        assert!(root.has_opaque_observation_boundary());
        let exact = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
        let retained = MachineOperandView::Shared(&root).retain(format);
        assert_eq!(exact.shared_operand(), Some(&root));
        assert_eq!(retained.shared_operand(), Some(&root));
        assert!(!retained.has_boxed_operand());
        let conversion = MachineOperandView::Shared(&root)
            .integer_conversion()
            .unwrap();
        assert_eq!(conversion, (format, operand.root()));
        assert!(!operand.root().is_integer_observation_arithmetic());
        let retained = PureFunctionArgument::from(retained);
        let imported = KernelTermImport::default().argument(&retained);
        assert_eq!(imported.id(), root.id());
        assert_eq!(
            KernelTermExport::default().argument(&imported).unwrap(),
            retained
        );
        use crate::kernel::machine_integer::definedness::{
            integer_bounds_of_definedness, range_domain_query,
        };
        let one = crate::kernel::test_terms::int32_literal(1);
        let condition = StoredConditionTerm::written_overflow(
            format,
            OverflowOperation::Add,
            [&root, &one].map(MachineOperandView::Shared),
        );
        let shared = StoredConditionTerm::from_root(KernelTerm::boolean_overflow_raw(
            format,
            OverflowOperation::Add,
            [root, one],
        ))
        .unwrap();
        let source = Proposition::condition_is(condition, false);
        let shared = Proposition::condition_is(shared, false);
        let bounds = integer_bounds_of_definedness(&source);
        assert_eq!(bounds.len(), 2);
        assert_eq!(integer_bounds_of_definedness(&shared), bounds);
        assert_eq!(
            range_domain_query(&shared).unwrap().bounds().as_slice(),
            bounds
        );
    }

    #[test]
    fn observation_storage_shares_casts_but_keeps_opaque_compatibility_boundaries() {
        let format = MachineIntegerType::Int32;
        let exports = KernelTermExport::machine_export_count();
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int8,
            format,
            roots::machine_variable(MachineIntegerType::Int8, Variable(87654326)),
        );
        let term = KernelTermImport::default()
            .machine_operator_input(&cast, format)
            .unwrap();
        let shared = SharedMachineIntegerTerm::from_shared(format, term).unwrap();
        assert!(!shared.has_boxed_operand());
        assert!(shared.value_reading().is_some());
        assert!(!shared.has_boxed_operand());
        let observation = SharedMachineIntegerTerm::from_retained_input(format, &cast).unwrap();
        assert_eq!(observation.shared_operand(), Some(&cast));
        assert_eq!(observation.id(), shared.id());
        assert_eq!(observation.written_producer(), &cast);
        assert!(observation.value_reading().is_some());
        assert!(!cast.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        let opaque = KernelTerm::owned_imported_scalar(
            format.program_type(),
            WrittenWordSlot::rewritten_argument(roots::int32_variable(87654327)).unwrap(),
        );
        let parent =
            KernelTerm::arithmetic_binary(format, MachineBinaryOp::Add, [opaque.clone(), opaque])
                .unwrap();
        assert!(!parent.is_shared_machine_operand());
        assert!(SharedMachineIntegerTerm::from_shared(format, parent).is_none());
    }

    #[test]
    fn integer_observation_imports_generic_operands_once_before_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let variable = roots::int32_variable(87654330);
        let slot = KernelTerm::owned_imported_scalar(
            format.program_type(),
            WrittenWordSlot::rewritten_argument(variable.clone()).unwrap(),
        );
        let sum = |operand: KernelTerm| {
            KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [operand.clone(), operand],
            )
        };
        let expected = sum(variable);
        let input = sum(slot.clone());
        assert!(!input.is_shared_machine_operand());
        let exports = KernelTermExport::machine_export_count();
        let integer = KernelTerm::intern_native_integer(KernelTermNode::MachineObservation {
            format,
            operand: input,
        });
        let observation = integer.exact_shared_integer_observation().unwrap();
        assert_eq!(observation.shared_operand(), Some(&expected));
        assert_eq!(
            observation.id(),
            integer.exact_shared_integer_observation().unwrap().id()
        );
        let Some(WrittenWordSlot::Leaf(_, output)) = slot.node().written_word_slot() else {
            panic!("selected variable")
        };
        assert!(output.get().is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn graph_admission_replays_a_compound_with_generic_machine_slots() {
        use crate::kernel::{MachineOperandView as V, equality_graph::EqualityGraph};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, kind) in [
            (MachineIntegerType::Int32, LoadKind::Int32),
            (MachineIntegerType::Int64, LoadKind::Bits64),
        ] {
            let variable = roots::machine_variable(format, Variable(87654328));
            let slot = KernelTerm::owned_imported_scalar(
                format.program_type(),
                WrittenWordSlot::rewritten_argument(variable.clone()).unwrap(),
            );
            let binary = |op, a, b| KernelTerm::machine_binary_shared(format, op, [a, b]);
            let pair = binary(MachineBinaryOp::Add, slot.clone(), slot.clone());
            let root = binary(MachineBinaryOp::BitwiseXor, pair, slot.clone());
            let sum = binary(MachineBinaryOp::Add, variable.clone(), variable.clone());
            let plain = binary(MachineBinaryOp::BitwiseXor, sum, variable);
            assert!(!root.is_shared_machine_operand());
            assert!(plain.is_shared_machine_operand());
            let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
            let address = Address::symbolic(Variable(87654329));
            let read = KernelMemoryRead::at(point, &address).scalar_operand(format, kind);
            let mut graph = EqualityGraph::default();
            let checkpoint = graph.read_equality_checkpoint();
            let mut replay = graph.input_root();
            let sibling = replay.clone();
            let exports = KernelTermExport::machine_export_count();
            let equal = |graph: &EqualityGraph, operand| match kind {
                LoadKind::Int32 => graph.are_int32_equal(operand, &read),
                _ => graph.are_uint64_equal(operand, &read),
            };
            assert!(match kind {
                LoadKind::Int32 => graph.add_int32_equality(V::Shared(&root), &read),
                _ => graph.add_uint64_equality(V::Shared(&root), &read),
            });
            let facts = graph.read_equalities_since(&checkpoint);
            let [Proposition::ConditionIs(condition, true)] = facts.equalities.as_slice() else {
                panic!("expected the selected read equality");
            };
            let Some((_, CompareRelation::Equal, [V::Shared(cited), _])) =
                condition.producer_view().comparison()
            else {
                panic!("expected retained equality operand");
            };
            assert_eq!(cited, &root);
            assert!(replay.append_inputs_from(&graph));
            for operand in [V::Shared(&root), V::Shared(&plain)] {
                assert!(equal(&replay, operand));
                assert!(!equal(&sibling, operand));
            }
            let Some(WrittenWordSlot::Leaf(_, output)) = slot.node().written_word_slot() else {
                panic!("expected a generic variable slot");
            };
            assert!(output.get().is_none());
            assert!(!read.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn program_value_import_keeps_exact_integer_roots_and_complete_pointer_words() {
        use crate::kernel::test_terms::{int32_read_value, machine_literal_value};
        use MachineIntegerType::{
            Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128,
        };

        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_047_044));
        let reads = [
            int32_read_value(point.clone().for_exact_read(), cell.clone()),
            int32_read_value(point.for_indexed_cell_read(), cell.clone()),
        ];
        let complete = ProgramValue::uint64_literal(7).complete_word(cell);
        let exports = KernelTermExport::machine_export_count();
        for mut import in [
            KernelTermImport::default(),
            KernelTermImport::for_exact_field_inputs(),
        ] {
            for format in [
                Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
            ] {
                let value = machine_literal_value(format, 7);
                let root = import.program_value(&value);
                assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
                let (_, producer) = value.written_integer_root().unwrap();
                assert!(Arc::ptr_eq(&root.0, &producer.0));
            }
            for read in &reads {
                let ProgramValue::Int32(word) = read else {
                    unreachable!()
                };
                let root = import.program_value(read);
                assert!(Arc::ptr_eq(&root.0, &word.operand_root().0));
            }
            let pointer = Pointer::new(
                Address::symbolic(Variable(1_047_045)),
                ProgramType::Int32Pointer,
            );
            for value in [
                ProgramValue::bool_constant(false),
                ProgramValue::bool_constant(true),
                ProgramValue::Pointer(pointer),
                crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x8000_0000)),
                crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(
                    0x7ff8_0000_0000_0001,
                )),
            ] {
                let root = import.program_value(&value);
                let ty = match value {
                    ProgramValue::Bool(_) => KernelType::Bool,
                    _ => KernelType::Program(value.program_type()),
                };
                assert_eq!(root.ty(), &ty);
                assert_eq!(root, import.argument(&PureFunctionArgument::Value(value)));
                assert!(root.written_argument().is_none());
            }
            assert!(matches!(
                import.program_value(&ProgramValue::Void).written_argument(),
                Some(PureFunctionArgument::Value(ProgramValue::Void))
            ));
            let descriptor = import.program_value(&complete);
            assert!(matches!(descriptor.written_argument(),
                Some(PureFunctionArgument::Value(value @ ProgramValue::PointerInteger(_))) if value == &complete));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn structural_arguments_open_retained_calls_without_materializing_their_words() {
        let _session = crate::kernel::VerificationSession::enter();
        let result = MachineIntegerType::UInt64;
        let literal = crate::kernel::test_terms::int32_literal(17);
        let variable = Variable(1_047_044);
        let bare = crate::kernel::test_terms::int32_var(variable);
        for (child, typed) in [(literal.clone(), true), (bare, false)] {
            let call = KernelTerm::written_word_call(
                result,
                "carry".into(),
                [WrittenWordSlot::rewritten_argument(child).unwrap()],
            );
            let observation = SharedMachineIntegerTerm::from_retained_input(result, &call).unwrap();
            let producer = observation.producer().clone();
            let argument = PureFunctionArgument::from(observation);
            let exports = KernelTermExport::machine_export_count();
            for mut import in [
                KernelTermImport::default(),
                KernelTermImport::for_exact_field_inputs(),
            ] {
                let root = import.structural_argument(&argument).unwrap();
                assert_eq!(root.ty(), &KernelType::Program(result.program_type()));
                if typed {
                    assert_eq!(
                        root,
                        KernelTerm::machine_word_call(
                            result,
                            "carry".into(),
                            vec![literal.clone()]
                        )
                    );
                } else {
                    let (name, slots) = root.node().written_word_slots().expect("unsized argument");
                    assert_eq!(name, "carry");
                    let [slot] = slots else {
                        panic!("one retained argument")
                    };
                    let (width, arg) = slot.argument();
                    assert_eq!(width, None);
                    assert_eq!(arg.variable(), Some(&variable));
                }
                assert!(!producer.node().written_call_has_native_output());
                assert!(!call.node().written_call_has_native_output());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn boxed_uint64_import_keeps_selected_reads_and_refuses_pointer_projection() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let cell = Address::symbolic(Variable(1_047_043));
        let format = MachineIntegerType::UInt64;
        let exports = KernelTermExport::machine_export_count();
        let mut keys = Vec::new();

        for selected in [
            point.clone().for_exact_read(),
            point.for_indexed_cell_read(),
        ] {
            let read = WrittenMachineRead::named(
                selected.clone(),
                Box::new(cell.clone()),
                LoadKind::Bits64,
            );
            let payload = RetainedUInt64::from_read(read.clone()).expect("registered UInt64");
            let direct = PureFunctionArgument::from(ProgramValue::UInt64(payload.clone()));
            let application = SharedPureApplication::retained_slot_fixture(
                "read_argument".into(),
                &[crate::kernel::ApplicationSlot::scalar_fixture(
                    ProgramValue::UInt64(payload.clone()),
                )],
                crate::kernel::DeclaredResultType::none(),
            );
            let input = KernelTermImport::default()
                .structural_argument(&direct)
                .unwrap();
            let prepared = application.common_argument(0).unwrap();
            let slot = KernelTerm::written_call_argument(&application, 0);
            assert_eq!(input, *payload.operand_root());
            assert_eq!(prepared, input);
            assert!(matches!(slot.node(), KernelTermNode::CallArgument(_)));
            let (_, held) = slot
                .written_machine_slot()
                .unwrap()
                .written_machine_read()
                .unwrap();
            assert_eq!(held.identity(), read.identity());
            assert!(held.written_read_parts().0.written_read_key() == selected.written_read_key());
            assert!(prepared.scalar_storage_key().matches_written_read(&read));
            let call_key = |value| {
                KernelTerm::written_mixed_call(
                    MachineIntegerType::Int32,
                    "read_argument".into(),
                    vec![value],
                    DeclaredResultType::int32(),
                )
                .scalar_storage_key()
            };
            let key = ScalarStorageKey::captured_call(&application);
            assert_eq!(key, call_key(direct));
            let signed = crate::kernel::RetainedInt64::from_read(read).expect("registered Int64");
            assert_ne!(
                key,
                call_key(PureFunctionArgument::from(ProgramValue::Int64(signed)))
            );
            keys.push(key);
            assert!(!application.has_written_scalar_argument_output(0));
            assert!(
                matches!(
                    prepared.integer_read_form(),
                    Some(crate::kernel::IntegerReadForm::Descriptor { .. })
                ) && !prepared.has_cached_machine_leaf()
            );
            assert_eq!(prepared.ty(), &KernelType::Program(format.program_type()));
        }
        assert_eq!(keys[0], keys[1]);
        let complete = ProgramValue::uint64_literal(7).complete_word(cell);
        let complete = PureFunctionArgument::from(complete);
        assert!(
            KernelTermImport::default()
                .structural_argument(&complete)
                .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn scalar_slot_outputs_keep_the_same_producer_in_either_request_order() {
        use crate::kernel::RetainedProgramValue;
        use crate::kernel::primitives::integer::ApplicationSlot;
        use MachineIntegerType::{
            Int8, Int16, Int32, Int64, Int128, UInt8, UInt16, UInt32, UInt64, UInt128,
        };

        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
        ] {
            for program_first in [false, true] {
                let value = format.symbolic_value(Variable(1_047_046));
                let (_, expected) = value.written_integer_root().unwrap();
                let slot = |value| ApplicationSlot::Scalar {
                    producer: RetainedProgramValue::boxed_scalar(value),
                    output: Default::default(),
                };
                let application = SharedPureApplication::from_written_slots(
                    "selected_slot_output".into(),
                    &[
                        slot(value.clone()),
                        slot(format.symbolic_value(Variable(1_047_047))),
                    ],
                    DeclaredResultType::int32(),
                );
                let root = KernelTerm::written_call_argument(&application, 0);
                let producer = root.written_machine_slot().unwrap();
                let needs_output = !matches!(format, Int64 | UInt64);
                assert!(!producer.has_written_machine_output());
                if program_first {
                    assert_eq!(root.written_program_argument(), Some(&value));
                    assert_eq!(producer.has_written_machine_output(), needs_output);
                }
                assert!(!application.has_written_scalar_argument_output(0));
                let exports = KernelTermExport::machine_export_count();
                let typed = KernelTermExport::default().argument(&root).unwrap();
                let PureFunctionArgument::SharedMachine(argument) = &typed else {
                    panic!("expected a machine argument for {format:?}");
                };
                assert_eq!(argument.ty(), format);
                assert_eq!(argument.producer(), expected);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!application.has_written_scalar_argument_output(0));
                let selected = application.argument(0);
                assert_eq!(selected, &typed);
                let PureFunctionArgument::SharedMachine(selected) = selected else {
                    panic!("expected a selected producer for {format:?}");
                };
                assert_eq!(selected.ty(), format);
                assert_eq!(selected.producer(), expected);
                assert!(application.has_written_scalar_argument_output(0));
                if !program_first {
                    assert!(!producer.has_written_machine_output());
                }
                assert_eq!(root.written_program_argument(), Some(&value));
                assert_eq!(producer.has_written_machine_output(), needs_output);
                assert_eq!(argument.producer(), expected);
                assert_eq!(selected.producer(), expected);
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!application.has_written_scalar_argument_output(1));
                assert!(!application.has_native_call_output());
            }
        }
    }

    #[test]
    fn boxed_uint64_literal_keeps_its_slot_and_does_not_open_written_output() {
        let _session = crate::kernel::VerificationSession::enter();
        let payload = RetainedUInt64::literal(u64::MAX);
        let argument = PureFunctionArgument::from(ProgramValue::UInt64(payload.clone()));
        let numeric = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::UInt64,
            roots::uint64_literal(u64::MAX),
        )
        .unwrap();
        assert_eq!(argument.machine_identity(), Some(numeric));
        let app = SharedPureApplication::retained_slot_fixture(
            "literal_argument".into(),
            &[crate::kernel::ApplicationSlot::scalar_fixture(
                ProgramValue::UInt64(payload.clone()),
            )],
            crate::kernel::DeclaredResultType::none(),
        );
        let root = KernelTerm::written_call_argument(&app, 0);
        let exports = KernelTermExport::machine_export_count();
        for _ in 0..64 {
            let literal = root.machine_literal().expect("UInt64 literal slot");
            assert_eq!(literal.unsigned64(), Some(u64::MAX));
            assert!(matches!(root.node(), KernelTermNode::CallArgument(_)));
            let stored = root
                .written_machine_slot()
                .unwrap()
                .stored_native_value()
                .unwrap();
            assert!(std::ptr::eq(
                root.written_program_argument().unwrap(),
                stored
            ));
            assert!(matches!(stored, ProgramValue::UInt64(value) if value == &payload));
            assert!(!app.has_written_scalar_argument_output(0));
        }
        assert!(matches!(
            payload.operand_root().node(),
            KernelTermNode::MachineLiteral(_)
        ));
        assert!(!payload.operand_root().has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn closed_comparisons_read_literals_inside_producer_arguments() {
        let word = WrittenWordSlot::rewritten_argument(roots::int32_literal(u32::MAX)).unwrap();
        let application = SharedPureApplication::retained_slot_fixture(
            "closed_arguments".into(),
            &[
                crate::kernel::ApplicationSlot::scalar_fixture(crate::kernel::int32(u32::MAX)),
                crate::kernel::ApplicationSlot::new(PureFunctionArgument::Integer(
                    IntegerTerm::constant(0.into()).into(),
                )),
            ],
            crate::kernel::DeclaredResultType::none(),
        );
        let format = MachineIntegerType::Int32;
        let zero = KernelTerm::integer_to_machine(
            format,
            KernelTerm::written_call_argument(&application, 1),
        )
        .unwrap();
        let literal = KernelTerm::owned_imported_scalar(ProgramType::Int32, word);
        for left in [
            literal.clone(),
            KernelTerm::written_call_argument(&application, 0),
        ] {
            let comparison = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::LessThan,
                [left, zero.clone()],
            );
            assert_eq!(
                crate::kernel::machine_integer::comparison::closed_condition_value(
                    BooleanOperandView::Shared(&comparison)
                ),
                Some(true)
            );
            assert!(!comparison.has_cached_native_argument());
        }
        let Some(WrittenWordSlot::Leaf(_, output)) = literal.node().written_word_slot() else {
            panic!("expected a literal slot")
        };
        assert!(output.get().is_none());
    }

    #[test]
    fn closed_comparisons_check_imported_conversions_without_opening_call_output() {
        use crate::kernel::machine_integer::comparison::closed_condition_value;
        let format = MachineIntegerType::Int64;
        let check = |slot, expected| {
            let input = KernelTerm::owned_imported_scalar(ProgramType::Int64, slot);
            let comparison = KernelTerm::boolean_comparison_raw(
                format,
                CompareRelation::Equal,
                [input.clone(), roots::int64_literal(-1)],
            );
            assert_eq!(
                closed_condition_value(BooleanOperandView::Shared(&comparison)),
                expected
            );
            match input.node().written_word_slot().unwrap() {
                WrittenWordSlot::IntegerConversion(_, _, output) => assert!(output.get().is_none()),
                WrittenWordSlot::Call(call) => assert!(!call.has_native_output()),
                _ => panic!("expected a conversion or call"),
            }
        };
        for (destination, value, expected) in [
            (MachineIntegerType::UInt64, i128::from(u64::MAX), Some(true)),
            (MachineIntegerType::Int64, i128::from(u64::MAX), None),
            (MachineIntegerType::Int32, -1, None),
        ] {
            check(
                WrittenWordSlot::IntegerConversion(
                    IntegerTerm::constant(value.into()).into(),
                    destination,
                    std::sync::OnceLock::new(),
                ),
                expected,
            );
        }
        check(
            WrittenWordSlot::untyped_call(
                "no_literal".into(),
                [WrittenWordSlot::rewritten_argument(roots::int64_literal(-1)).unwrap()],
            ),
            None,
        );
    }

    #[test]
    fn wide_comparison_reads_wrapped_operands_with_their_written_literal_rules() {
        use MachineIntegerType::{Int32, Int64};
        let literal = roots::int32_literal(2);
        let computed = KernelTerm::machine_binary_shared(
            Int32,
            MachineBinaryOp::Add,
            [1, 1].map(roots::int32_literal),
        );
        let wide_sum = KernelTerm::machine_binary_shared(
            Int64,
            MachineBinaryOp::Add,
            [1, 1].map(roots::int64_literal),
        );
        let wide = roots::int64_literal;
        for (ty, input, shifted, widened) in [
            (Int32, literal, Some(true), Some(true)),
            (Int32, computed, None, None),
            (Int64, wide_sum, None, Some(true)),
        ] {
            let slot = WrittenWordSlot::rewritten_argument(input).unwrap();
            let wrapped = KernelTerm::owned_imported_scalar(ty.program_type(), slot);
            let shift = KernelTerm::machine_binary_shared(
                Int64,
                MachineBinaryOp::ShiftLeft,
                [wide(1), wrapped.clone()],
            );
            let cast = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Int64From32,
                Int32,
                Int64,
                wrapped,
            );
            for (term, rhs, expected) in [(shift, 4, shifted), (cast, 2, widened)] {
                let root = KernelTerm::boolean_comparison_raw(
                    Int64,
                    CompareRelation::Equal,
                    [term, wide(rhs)],
                );
                assert_eq!(
                    crate::kernel::machine_integer::comparison::closed_condition_value(
                        BooleanOperandView::Shared(&root)
                    ),
                    expected
                );
                assert!(!root.has_cached_native_argument());
            }
        }
    }

    #[test]
    fn machine_observation_retains_its_format_and_reconstructs_after_source_drop() {
        let mut observations = Vec::new();
        for format in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            let word = roots::machine_variable(format, Variable(87654322));
            let machine = SharedMachineIntegerTerm::from_shared(format, word).unwrap();
            let source: SharedIntegerTerm = IntegerTerm::Machine(machine.clone()).into();
            let common = KernelTermImport::default().integer(&source);
            assert!(
                matches!(common.node(), KernelTermNode::MachineObservation { format: actual, .. } if *actual == format)
            );
            assert_eq!(common.ty(), &KernelType::Integer);
            assert_eq!(
                common.children()[0].ty(),
                &KernelType::Program(format.program_type())
            );
            drop(source);
            let restored = KernelTermExport::default().integer(&common).unwrap();
            assert!(
                matches!(restored.as_ref(), IntegerTerm::Machine(actual) if actual.id() == machine.id())
            );
            observations.push(common);
        }
        assert_ne!(observations[0], observations[1]);
        assert_ne!(observations[2], observations[3]);
    }

    #[test]
    fn checker_bridge_preserves_calls_and_machine_types() {
        let input = PureFunctionArgument::from(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::variable(Variable(70)),
        ));
        let call = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "foo".into(),
            vec![input],
        ));
        let source: SharedIntegerTerm =
            IntegerTerm::Add(IntegerTerm::Variable(Variable(71)).into(), call.into()).into();
        let common = KernelTermImport::default().integer(&source);
        assert_eq!(common.children().len(), 2);
        assert!(matches!(
            common.children()[1].node(),
            KernelTermNode::Call { .. }
        ));
        assert_eq!(
            common.children()[1].children()[0].ty(),
            &KernelType::Program(ProgramType::UInt32)
        );
        assert_eq!(
            KernelTermExport::default().integer(&common).unwrap(),
            source
        );
    }

    #[test]
    fn integer_conditional_has_common_children_after_source_drop() {
        let _session = crate::kernel::VerificationSession::enter();
        let source: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(993402)),
            then_term: IntegerTerm::Variable(Variable(993403)).into(),
            else_term: IntegerTerm::constant_i64(-1).into(),
        }
        .into();
        let weak = source.downgrade();
        let common = KernelTermImport::default().integer(&source);
        assert!(matches!(common.node(), KernelTermNode::If { .. }));
        assert_eq!(common.children().len(), 3);
        assert_eq!(common.children()[0].ty(), &KernelType::Bool);
        drop(source);
        assert_eq!(weak.upgrade().as_ref(), Some(&common));
        assert!(!common.has_cached_native_argument());
        let restored = KernelTermExport::default().integer(&common).unwrap();
        assert_eq!(KernelTermImport::default().integer(&restored), common);
    }

    #[test]
    fn borrowed_integer_conditional_preserves_the_call_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "integer_guard".into(), vec![]);
        let yes: SharedIntegerTerm = IntegerTerm::constant_i64(3).into();
        let no: SharedIntegerTerm = IntegerTerm::constant_i64(4).into();
        let conditional =
            KernelTerm::integer_if_raw([call.clone(), yes.root().clone(), no.root().clone()]);
        let integer = SharedIntegerTerm::from_root(conditional);
        let IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } = integer.as_ref()
        else {
            panic!("expected an Integer conditional")
        };
        assert_eq!(condition.root(), Some(&call));
        assert_eq!((then_term, else_term), (&yes, &no));
    }

    #[test]
    fn machine_and_algebraic_conditional_outputs_keep_their_call_guard() {
        let _session = crate::kernel::VerificationSession::enter();
        let call = KernelTerm::checked_call(KernelType::Bool, "guard".into(), vec![]);
        let mut import = KernelTermImport::for_exact_field_inputs();
        let format = MachineIntegerType::Int32;
        let machine = KernelTerm::machine_if_shared(
            format,
            [
                call.clone(),
                crate::kernel::test_terms::int32_literal(3),
                crate::kernel::test_terms::int32_literal(4),
            ],
        );
        let output = KernelTermExport::default().argument(&machine).unwrap();
        let word = output.machine_input().expect("machine conditional");
        let KernelTermNode::If { arguments } = word.producer().node() else {
            panic!("machine conditional");
        };
        assert_eq!(arguments[0], call);
        assert_eq!(import.argument(&output), machine);
        let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
        let arm = |id| KernelTerm::variable(KernelType::Algebraic(ty.clone()), Variable(id));
        let algebraic = KernelTerm::algebraic_if_raw(ty.clone(), [call.clone(), arm(7), arm(8)]);
        let output = KernelTermExport::default().algebraic(&algebraic).unwrap();
        let AlgebraicTermNode::If { condition, .. } = &output.node else {
            panic!("algebraic conditional")
        };
        assert_eq!(condition.root(), Some(&call));
        assert_eq!(import.algebraic(&output), algebraic);
    }

    #[test]
    fn legacy_pointer_equality_does_not_discard_auxiliary_qualifiers() {
        let pointer = Pointer::new(Address::symbolic(Variable(76)), ProgramType::Int32Pointer);
        let constant = pointer.clone().with_declared_object_class(Some(
            crate::kernel::effective_type::CAccessClass::Scalar(
                crate::kernel::effective_type::CScalarClass::Int,
            ),
        ));
        assert_eq!(
            pointer, constant,
            "the declared class is auxiliary, not pointer identity"
        );
        let mut import = KernelTermImport::default();
        let plain = import.argument(&PureFunctionArgument::from(ProgramValue::Pointer(pointer)));
        let qualified =
            import.argument(&PureFunctionArgument::from(ProgramValue::Pointer(constant)));
        let PureFunctionArgument::Value(ProgramValue::Pointer(restored)) =
            KernelTermExport::default().argument(&qualified).unwrap()
        else {
            panic!("pointer")
        };
        assert!(restored.object_class().is_some());
        let PureFunctionArgument::Value(ProgramValue::Pointer(restored)) =
            KernelTermExport::default().argument(&plain).unwrap()
        else {
            panic!("pointer")
        };
        assert!(restored.object_class().is_none());
    }

    #[test]
    fn legacy_adapter_keeps_complete_pointers_and_scoped_integer_nodes() {
        let base = Address::symbolic(Variable(75));
        let root = Pointer::new(base.clone(), ProgramType::Int32Pointer);
        let member = root
            .clone()
            .with_bounds(Some(SubobjectBounds::constant(base, 4)));
        let mut import = KernelTermImport::default();
        let root = PureFunctionArgument::from(ProgramValue::Pointer(root));
        let member = PureFunctionArgument::from(ProgramValue::Pointer(member));
        let root_term = import.argument(&root);
        let member_term = import.argument(&member);
        assert_ne!(root_term, member_term);
        let mut export = KernelTermExport::default();
        assert_eq!(export.argument(&root_term).unwrap(), root);
        assert_eq!(export.argument(&member_term).unwrap(), member);
        let conditional: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::constant(true),
            then_term: IntegerTerm::constant_i64(1).into(),
            else_term: IntegerTerm::constant_i64(2).into(),
        }
        .into();
        assert_eq!(
            export.integer(&import.integer(&conditional)).unwrap(),
            conditional
        );
    }

    #[test]
    fn structural_identity_preserves_operations_types_and_call_arguments() {
        let a = KernelTerm::variable(KernelType::Integer, Variable(71));
        let b = KernelTerm::variable(KernelType::Integer, Variable(72));
        let call = KernelTerm::checked_call(KernelType::Integer, "foo".into(), vec![b.clone()]);
        let sum = KernelTerm::integer_operation(
            KernelIntegerOperator::Add,
            vec![a.clone(), call.clone()],
        )
        .unwrap();
        assert_eq!(
            sum,
            KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![a, call]).unwrap()
        );
        assert_ne!(
            b,
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(72))
        );
        let one = KernelTerm::integer_literal(1.into());
        assert_ne!(
            KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![one.clone(), one])
                .unwrap(),
            KernelTerm::integer_literal(2.into())
        );
        assert!(
            KernelTerm::integer_operation(
                KernelIntegerOperator::Negate,
                vec![KernelTerm::variable(
                    KernelType::Program(ProgramType::Int32),
                    Variable(72)
                )]
            )
            .is_err()
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/primitives/kernel_term.rs");
}

/// Lossless bridge back to the existing checker. No normalizing constructors.
#[derive(Default)]
pub(crate) struct KernelTermExport {
    values: HashMap<KernelTerm, PureFunctionArgument>,
}
#[cfg(test)]
thread_local! {
    static INTEGER_EXPORT_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl KernelTermExport {
    fn retained_wide_output<const SIGNED: bool>(
        term: &KernelTerm,
    ) -> Result<Option<RetainedWord64<SIGNED>>, &'static str> {
        let format = RetainedWord64::<SIGNED>::FORMAT;
        if let KernelTermNode::MemoryLoad {
            point,
            address,
            kind,
            ..
        } = term.node()
            && Some(*kind) == LoadKind::of_type(format.program_type())
            && point.is_entry_read()
            && point.read_version_id().is_some()
        {
            // Exposing an entry value has always named this read.
            // Indexed reads receive their Load from checked execution.
            let pointer = address.export()?;
            let read = KernelMemoryRead::at(point.clone(), &pointer).written_read(*kind);
            return Ok(RetainedWord64::from_read(read).ok());
        }
        Ok(RetainedWord64::from_exact_root(term))
    }

    /// Materialize the requested program result without constructing a pure
    /// call argument. A complete pointer word keeps its pointer evidence.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(in crate::kernel) fn machine_program_value(
        format: MachineIntegerType,
        term: &KernelTerm,
    ) -> Result<ProgramValue, &'static str> {
        debug_assert_eq!(term.ty(), &KernelType::Program(format.program_type()));
        if format == MachineIntegerType::UInt64
            && let Some(value @ ProgramValue::PointerInteger(_)) = term.written_program_argument()
        {
            let _conversion = crate::omt_census::enter("argument_pointer_word");
            return Ok(value.clone());
        }
        let _conversion = crate::omt_census::enter("argument");
        if format == MachineIntegerType::UInt64 {
            return Self::retained_wide_output::<false>(term)?
                .map(ProgramValue::UInt64)
                .ok_or("unsupported written UInt64 argument");
        }
        if format == MachineIntegerType::Int64
            && let Some(value) = Self::retained_wide_output::<true>(term)?
        {
            return Ok(ProgramValue::Int64(value));
        }
        if matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        ) && let Some(value) = term.written_program_argument()
        {
            return Ok(value.clone());
        }
        if let Some(value) =
            ProgramValue::from_word32_root(term).or_else(|| ProgramValue::from_wide_root(term))
        {
            return Ok(value);
        }
        match term.node() {
            KernelTermNode::WrittenMachine(input) => machine::wrap_root(input.format(), term)
                .ok_or("unsupported written machine argument"),
            KernelTermNode::MachineLiteral(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::Variable(_) => {
                machine::wrap_root(format, term).ok_or("unsupported written machine leaf")
            }
            KernelTermNode::ImportedScalar(input) => input
                .machine_value()
                .ok_or("unsupported imported scalar argument"),
            KernelTermNode::MachineObservationInput { format, .. } => {
                machine::wrap_root(*format, term).ok_or("unsupported written machine observation")
            }
            _ => {
                if let Some(value) = term.written_program_argument() {
                    return Ok(value.clone());
                }
                machine::wrap_root(format, term).ok_or("unsupported written machine output")
            }
        }
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn argument(
        &mut self,
        term: &KernelTerm,
    ) -> Result<PureFunctionArgument, &'static str> {
        if let KernelType::Program(ty) = term.ty()
            && let Some(format) = MachineIntegerType::from_program_type(*ty)
        {
            // Boolean calls retain opaque words on their descriptors.
            // Export the original carrier even when it has no call slot.
            // A request for a typed argument can borrow the selected slot.
            // The application still owns its original descriptor for readers
            // that explicitly request the written call.
            if let Some(slot) = term.written_machine_slot() {
                return PureFunctionArgument::retained_machine_input(format, slot)
                    .ok_or("unsupported retained machine argument");
            }
            if let KernelTermNode::NativeDescriptor(descriptor) = term.node()
                && let argument @ PureFunctionArgument::SharedMachine(_) = descriptor.0.as_ref()
            {
                return Ok(argument.clone());
            }
            if let Some(argument) = term.captured_machine_argument() {
                return Ok(PureFunctionArgument::from(argument.clone()));
            }
            // Keep the result admission checks (including UInt64 refusals)
            // before selecting the argument's producer.
            return Self::machine_program_value(format, term).map(PureFunctionArgument::from);
        }
        let _conversion =
            crate::omt_census::enter_if(FloatOperandView::from_shared(term).is_none(), "argument");
        if let KernelTermNode::ObservedPointer(value) = term.node() {
            return self.argument(value.source());
        }
        if let Some(argument) = term.written_argument() {
            return Ok(argument.clone());
        }
        if FloatOperandView::from_shared(term).is_some() {
            return Self::float(term).map(PureFunctionArgument::from);
        }
        if let Some(word) = RetainedBool::from_match(term) {
            return Ok(PureFunctionArgument::from(ProgramValue::Bool(word)));
        }
        if let Some(value) = term.boolean_value() {
            return Ok(PureFunctionArgument::from(value));
        }
        // A typed variable is already a complete native leaf descriptor.
        // Reading it does not invoke an expression-tree exporter.
        if let KernelTermNode::Variable(variable) = term.node()
            && let KernelType::Algebraic(ty) = term.ty()
        {
            crate::instrumentation::record_deterministic_work(1);
            return Ok(PureFunctionArgument::algebraic(AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Variable(*variable),
            }));
        }
        if term.ty() == &KernelType::Integer {
            return Ok(PureFunctionArgument::Integer(SharedIntegerTerm::from_root(
                term.clone(),
            )));
        }
        if matches!(term.ty(), KernelType::Algebraic(_))
            && matches!(
                term.node(),
                KernelTermNode::Match(_)
                    | KernelTermNode::AlgebraicCall(_)
                    | KernelTermNode::If { .. }
                    | KernelTermNode::AlgebraicRead(_)
                    | KernelTermNode::Constructor(_)
                    | KernelTermNode::Variable(_)
            )
        {
            return self.algebraic(term).map(PureFunctionArgument::algebraic);
        }
        if let Some(value) = self.values.get(term) {
            return Ok(value.clone());
        }
        crate::instrumentation::record_deterministic_work(match term.node() {
            KernelTermNode::IntegerLiteral(value) => value.bits() as usize + 1,
            KernelTermNode::IntegerOperation { arguments, .. } => arguments.len() + 1,
            KernelTermNode::Call { name, arguments } => name.len() + arguments.len() + 1,
            _ => 1,
        });
        let value = match term.node() {
            KernelTermNode::PointerRead { value, .. }
            | KernelTermNode::PointerArithmetic { value, .. }
            | KernelTermNode::PointerCall { value, .. }
            | KernelTermNode::Pointer(value) => {
                PureFunctionArgument::from(ProgramValue::Pointer(value.export()?))
            }
            KernelTermNode::ArrayReference { .. } => term.old_pointer_argument().unwrap().clone(),
            KernelTermNode::ProgramParameter { operand } => PureFunctionArgument::from(
                ProgramValue::Parameter(Box::new(self.algebraic(operand)?)),
            ),
            _ => return Err("kernel term sort has not migrated to the checker bridge"),
        };
        self.values.insert(term.clone(), value.clone());
        Ok(value)
    }
    #[cfg(test)]
    pub(crate) fn integer_export_count() -> usize {
        INTEGER_EXPORT_COUNT.with(std::cell::Cell::get)
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn integer(&mut self, term: &KernelTerm) -> Result<SharedIntegerTerm, &'static str> {
        // An Integer root is its own shared term. Only these node kinds can
        // reach an earlier branch of `argument` and return a carried value.
        if term.ty() == &KernelType::Integer
            && !matches!(
                term.node(),
                KernelTermNode::WrittenMachine(_)
                    | KernelTermNode::ObservedPointer(_)
                    | KernelTermNode::MachineLiteral(_)
                    | KernelTermNode::ThreadHandle(_)
                    | KernelTermNode::CallArgument(_)
                    | KernelTermNode::ImportedScalar(_)
                    | KernelTermNode::ObservedArgument(_)
                    | KernelTermNode::NativeDescriptor(_)
            )
        {
            return Ok(SharedIntegerTerm::from_root(term.clone()));
        }
        let _conversion = crate::omt_census::enter("integer");
        #[cfg(test)]
        INTEGER_EXPORT_COUNT.with(|count| count.set(count.get() + 1));
        match self.argument(term)? {
            PureFunctionArgument::Integer(value) => Ok(value),
            _ => Err("expected Integer kernel term"),
        }
    }
}

#[cfg(test)]
mod mixed_arguments;
