//! Exact mathematical integer terms.
//!
//! Mathematical integers have no C representation. A machine observation
//! keeps the width and signedness of the C value it observes.

use super::*;
#[cfg(test)]
use crate::kernel::MachineCastSpelling;
use crate::kernel::execution_value::storage_keys::{AddressKey, ArgumentKey, ScalarStorageKey};
mod machine_view;
mod operand_correspondence;
#[cfg(test)]
use crate::kernel::CompareRelation;
pub(crate) use machine_view::{
    MachineCallWords, MachineOperandView, WrittenMachineLeaf, clear_shared_machine_variable_cache,
    shared_machine_conversion_leaves, shared_machine_read_leaves, shared_machine_read_uses,
    shared_machine_syntax_variables,
};
use num_bigint::BigInt;
#[cfg(test)]
use num_traits::ToPrimitive;
use num_traits::{One, Zero};
pub(crate) use operand_correspondence::{
    machine_operand_syntax_cmp, shared_condition_operand_leaf_pairs, shared_machine_syntax_equal,
    shared_operand_leaf_pairs, shared_state_read_pairs,
};
use std::collections::{HashMap, VecDeque};
use std::fmt;
use std::hash::{Hash, Hasher};
use std::str::FromStr;
use std::sync::{Arc, Mutex, OnceLock, Weak};

fn charge_integer_bits(value: &BigInt) {
    // BigInt arithmetic and hashing scale with the magnitude, so account for
    // the encoded bit length rather than charging every numeral as a unit.
    crate::instrumentation::record_deterministic_work(value.bits() as usize + 1);
}

fn charge_binary_bits(left: &BigInt, right: &BigInt) {
    charge_integer_bits(left);
    charge_integer_bits(right);
}

fn charge_multiply_bits(left: &BigInt, right: &BigInt) {
    crate::instrumentation::record_deterministic_work(
        (left.bits() as usize + 1).saturating_mul(right.bits() as usize + 1),
    );
}

/// A symbolic, signed, unbounded mathematical integer.
///
/// The constructors below perform only root-local canonicalization.  Terms
/// are built bottom-up throughout the kernel, so looking through a complete
/// child tree here would make a long expression quadratic.  Public enum
/// variants remain useful for deserialization and test construction; callers
/// requiring canonical forms should use the constructors.
pub enum IntegerTerm {
    Constant(BigInt),
    Variable(Variable),
    Machine(SharedMachineIntegerTerm),
    Negate(SharedIntegerTerm),
    Add(SharedIntegerTerm, SharedIntegerTerm),
    Subtract(SharedIntegerTerm, SharedIntegerTerm),
    Multiply(SharedIntegerTerm, SharedIntegerTerm),
    /// Explicit truncation toward zero for guarded native machine division.
    /// A zero divisor stays opaque; this is not the surface Integer / policy.
    TruncatingQuotient(SharedIntegerTerm, SharedIntegerTerm),
    TruncatingRemainder(SharedIntegerTerm, SharedIntegerTerm),
    /// An opaque pure specification function application.  The body is
    /// exposed only by the checked `unfold` rule.
    PureFunctionApplication(SharedPureApplication),
    /// Exhaustive elimination of an algebraic value. Unknown scrutinees stay
    /// symbolic until a checked constructor value permits iota reduction.
    AlgebraicMatch {
        scrutinee: Box<AlgebraicTerm>,
        arms: Vec<AlgebraicIntegerMatchArm>,
    },
    /// A conditional Integer value. [`IntegerTerm::if_then_else`] simplifies
    /// constant conditions and identical branches at construction.
    If {
        condition: crate::kernel::StoredConditionTerm,
        then_term: SharedIntegerTerm,
        else_term: SharedIntegerTerm,
    },
    RangeFold {
        index: IntegerRangeFoldIndex,
        initial: SharedIntegerTerm,
        accumulator: Variable,
        item: Variable,
        body: SharedIntegerTerm,
    },
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub struct AlgebraicIntegerMatchArm {
    pub variant: String,
    pub bindings: Vec<AlgebraicValue>,
    pub body: SharedIntegerTerm,
    /// The written names of `bindings`, for printing only.
    pub binding_names: crate::kernel::BindingNames,
}

/// Canonical shallow node for an opaque pure function application.
/// Integer and pointer results share argument interning, but retain separate
/// value sorts; no pointer is interpreted as a numeric address.
#[derive(Clone)]
pub struct SharedPureApplication(Arc<SharedPureApplicationNode>);

/// The original name remains available for users of the Integer term API.
pub type SharedIntegerApplication = SharedPureApplication;

/// The semantic identity of a pure application. Equality and order are by
/// `id`, an allocation counter that depends on what the process interned
/// before; hashing writes `fingerprint`, the interner's hash of the name and
/// argument keys, so a hash over the identity depends only on its content.
#[derive(Debug)]
pub(crate) struct PureApplicationIdentity {
    pub(super) id: u64,
    fingerprint: u64,
    /// Whether an argument names a quantifier, match, fold or algebraic
    /// pattern binder, from each argument key's own construction-time flag.
    mentions_binder: bool,
}

impl PartialEq for PureApplicationIdentity {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id
    }
}
impl Eq for PureApplicationIdentity {}
impl PartialOrd for PureApplicationIdentity {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PureApplicationIdentity {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id.cmp(&other.id)
    }
}
impl Hash for PureApplicationIdentity {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.fingerprint.hash(state);
    }
}

struct SharedPureApplicationNode {
    identity: Arc<PureApplicationIdentity>,
    /// This payload's creation number ([`crate::kernel::creation_sequence`]).
    creation: u64,
    name: String,
    arguments: ApplicationArguments,
    /// The callee's declared result type: a payload, not part of `identity`.
    declared: crate::kernel::DeclaredResultType,
    #[cfg(test)]
    native_output: OnceLock<OldMachineTerm>,
    common_arguments: Mutex<Option<PreparedApplicationArguments>>,
}

enum ApplicationArguments {
    Descriptors(Vec<PureFunctionArgument>),
    Slots {
        slots: Vec<ApplicationSlot>,
        written: OnceLock<Vec<PureFunctionArgument>>,
        rebuilt: bool,
    },
}

/// One checked action for an argument at its original index.
pub(in crate::kernel) enum ApplicationSlotRewrite {
    Keep,
    BoxedMachine(KernelTerm),
    Descriptor(PureFunctionArgument),
}

/// One argument from the selected application, in its original slot.
/// Reading a slot never assembles the native argument or the complete call.
pub(crate) enum ApplicationArgumentView<'a> {
    Scalar(&'a crate::kernel::RetainedProgramValue),
    Descriptor(&'a PureFunctionArgument),
}

/// The selected argument sequence, before assembling any native outputs.
#[derive(Clone, Copy)]
enum ApplicationInputs<'a> {
    Slots(&'a [ApplicationSlot]),
    Descriptors(&'a [PureFunctionArgument]),
}

impl<'a> ApplicationInputs<'a> {
    fn len(self) -> usize {
        match self {
            Self::Slots(slots) => slots.len(),
            Self::Descriptors(arguments) => arguments.len(),
        }
    }

    fn get(self, index: usize) -> Option<ApplicationArgumentView<'a>> {
        Some(match self {
            Self::Descriptors(arguments) => {
                ApplicationArgumentView::Descriptor(arguments.get(index)?)
            }
            Self::Slots(slots) => slots.get(index)?.view(),
        })
    }

    fn iter(
        self,
    ) -> impl ExactSizeIterator<Item = ApplicationArgumentView<'a>> + DoubleEndedIterator {
        (0..self.len()).map(move |index| self.get(index).expect("index within call arity"))
    }
}

#[derive(Debug)]
pub(in crate::kernel) enum ApplicationSlot {
    Scalar {
        producer: crate::kernel::RetainedProgramValue,
        output: OnceLock<PureFunctionArgument>,
    },
    Input(PureFunctionArgument),
}

impl ApplicationSlot {
    #[cfg(test)]
    pub(in crate::kernel) fn scalar_fixture(value: ProgramValue) -> Self {
        Self::Scalar {
            producer: crate::kernel::RetainedProgramValue::boxed_scalar(value),
            output: OnceLock::new(),
        }
    }

    pub(in crate::kernel) fn view(&self) -> ApplicationArgumentView<'_> {
        match self {
            Self::Scalar { producer, .. } => ApplicationArgumentView::Scalar(producer),
            Self::Input(argument) => ApplicationArgumentView::Descriptor(argument),
        }
    }

    pub(in crate::kernel) fn new(argument: PureFunctionArgument) -> Self {
        match argument {
            PureFunctionArgument::Value(value) if Self::retains_scalar(&value) => Self::Scalar {
                producer: crate::kernel::RetainedProgramValue::boxed_scalar(value),
                output: OnceLock::new(),
            },
            other => Self::Input(other),
        }
    }

    fn retains_scalar(value: &ProgramValue) -> bool {
        matches!(
            value,
            integer_c_value!(_)
                | ProgramValue::Float32(_)
                | ProgramValue::Float64(_)
                | ProgramValue::PointerInteger(_)
        )
    }

    pub(in crate::kernel::primitives) fn retained_input(&self) -> Self {
        match self {
            Self::Input(argument) => Self::Input(argument.clone()),
            Self::Scalar { producer, .. } => Self::Scalar {
                producer: producer.clone(),
                output: OnceLock::new(),
            },
        }
    }

    pub(in crate::kernel) fn written(&self) -> &PureFunctionArgument {
        match self {
            Self::Scalar { producer, output } => output.get_or_init(|| {
                if !producer.is_pointer_integer()
                    && let Some(format) =
                        MachineIntegerType::from_program_type(producer.program_type())
                {
                    return PureFunctionArgument::retained_machine_input(format, producer)
                        .expect("admitted machine slot keeps its selected producer");
                }
                PureFunctionArgument::from(producer.old_form().clone())
            }),
            Self::Input(argument) => argument,
        }
    }

    fn scalar_producer(&self) -> Option<&crate::kernel::RetainedProgramValue> {
        match self {
            Self::Scalar { producer, .. } => Some(producer),
            Self::Input(_) => None,
        }
    }

    fn machine_producer(&self) -> Option<&crate::kernel::RetainedProgramValue> {
        let producer = self.scalar_producer()?;
        if producer.is_pointer_integer() {
            return None;
        }
        MachineIntegerType::from_program_type(producer.program_type())?;
        Some(producer)
    }

    fn retained_match_argument(&self) -> Option<&KernelTerm> {
        let root = self.machine_producer()?.root()?;
        matches!(root.node(), KernelTermNode::Match(_)).then_some(root)
    }

    /// A boxed argument already owns the written match arms or call slots.
    pub(in crate::kernel) fn retained_compound_machine_argument(&self) -> Option<&KernelTerm> {
        let root = self.machine_producer()?.root()?;
        (matches!(
            root.node(),
            KernelTermNode::Match(_) | KernelTermNode::MachineWordCall { .. }
        ) || root.node().written_word_slots().is_some())
        .then_some(root)
    }
}

struct PreparedApplicationArguments {
    thread: std::thread::ThreadId,
    generation: u64,
    values: HashMap<usize, Option<KernelTerm>>,
}

#[derive(Clone, Eq, PartialEq, Hash)]
enum PureApplicationArgumentKey {
    Machine(SharedMachineIntegerTerm),
    Float(
        ProgramType,
        crate::kernel::execution_value::storage_keys::ScalarStorageKey,
    ),
    AlgebraicVariable(AlgebraicType, Variable),
    Descriptor(ArgumentKey),
    BooleanCall(Arc<PureApplicationIdentity>),
    Array(crate::kernel::execution_value::storage_keys::ArrayArgumentKey),
}

impl PureApplicationArgumentKey {
    /// Whether this key names a binder. A machine root, an algebraic
    /// variable and a nested Boolean call answer from their own flags.
    // TODO(M5): a written descriptor, float or array storage key is a native
    // tree with no construction-time flag; such a binder is not seen here.
    fn mentions_binder(&self) -> bool {
        match self {
            Self::Machine(word) => word
                .shared_operand()
                .is_some_and(KernelTerm::mentions_binder),
            Self::AlgebraicVariable(_, variable) => variable.is_binder(),
            Self::BooleanCall(identity) => identity.mentions_binder,
            Self::Float(..) | Self::Descriptor(_) | Self::Array(_) => false,
        }
    }

    fn from_written_slot(slot: &ApplicationSlot) -> Self {
        slot.scalar_producer()
            .and_then(Self::from_scalar_producer)
            .unwrap_or_else(|| Self::from_descriptor(slot.written()))
    }

    fn from_scalar_producer(producer: &crate::kernel::RetainedProgramValue) -> Option<Self> {
        use crate::kernel::execution_value::storage_keys::ProgramStorageKey;

        let ty = producer.program_type();
        if producer.is_pointer_integer() {
            return Some(Self::Descriptor(ArgumentKey::Program(
                producer.storage_key().clone(),
            )));
        }
        if KernelFloatType::from_program_type(ty).is_some()
            && let ProgramStorageKey::Scalar(_, key) = producer.storage_key()
        {
            return Some(Self::Float(ty, key.clone()));
        }
        let format = MachineIntegerType::from_program_type(ty)?;
        SharedMachineIntegerTerm::observe_shared(format, producer.producer_root()?)
            .map(Self::Machine)
    }

    fn from_root(argument: &KernelTerm) -> Option<Self> {
        if let Some(key) = argument
            .written_scalar_slot()
            .and_then(Self::from_scalar_producer)
        {
            return Some(key);
        }
        if let Some(descriptor) = argument.written_argument() {
            return Some(Self::from_descriptor(descriptor));
        }
        if argument.ty() == &KernelType::Bool
            && let Some(identity) = BooleanOperandView::Shared(argument).call_identity()
        {
            return Some(Self::BooleanCall(identity));
        }
        if let Some(float) = FloatOperandView::from_shared(argument) {
            return Some(Self::Float(
                float.format().program_type(),
                argument.scalar_storage_key(),
            ));
        }
        if argument.ty() == &KernelType::Integer {
            let key = ArgumentKey::Integer(SharedIntegerTerm::from_root(argument.clone()));
            return Some(Self::Descriptor(key));
        }
        if let KernelType::Algebraic(ty) = argument.ty() {
            return Some(match argument.node() {
                KernelTermNode::Variable(variable) => {
                    Self::AlgebraicVariable(ty.clone(), *variable)
                }
                _ => Self::Descriptor(ArgumentKey::shared(argument)),
            });
        }
        if matches!(argument.node(), KernelTermNode::ArrayReference { .. }) {
            let ArgumentKey::Array(key) = ArgumentKey::shared(argument) else {
                unreachable!("retained array argument key");
            };
            return Some(Self::Array(key));
        }
        if matches!(
            argument.ty(),
            KernelType::Bool | KernelType::Program(ProgramType::Bool)
        ) || argument.pointer_payload().is_some()
            || matches!(argument.node(), KernelTermNode::ProgramParameter { .. })
        {
            return Some(Self::Descriptor(ArgumentKey::shared(argument)));
        }
        if let KernelTermNode::ImportedScalar(input) = argument.node() {
            let (format, root) = input.machine_root()?;
            return SharedMachineIntegerTerm::observe_shared(format, root).map(Self::Machine);
        }
        if !argument.is_shared_machine_operand() {
            return None;
        }
        let KernelType::Program(ty) = argument.ty() else {
            return None;
        };
        let format = MachineIntegerType::from_program_type(*ty)?;
        let identity = SharedMachineIntegerTerm::observe_shared(format, argument.clone())?;
        Some(Self::Machine(identity))
    }

    fn from_descriptor(argument: &PureFunctionArgument) -> Self {
        if let PureFunctionArgument::Value(ProgramValue::Bool(word)) = argument
            && let Some((MachineIntegerType::UInt8, condition)) = word.cast_operand()
            && let Some(identity) = BooleanOperandView::Shared(condition).call_identity()
        {
            return Self::BooleanCall(identity);
        }
        if let PureFunctionArgument::ArrayRef {
            point,
            pointer,
            element_type,
        } = argument
        {
            return Self::Array(
                crate::kernel::execution_value::storage_keys::ArrayArgumentKey::native(
                    point.as_ref(),
                    pointer,
                    *element_type,
                ),
            );
        }
        if let PureFunctionArgument::Value(value) = argument
            && let Some(crate::kernel::FloatOperandView::Shared(root)) =
                crate::kernel::FloatOperandView::from_value(value)
        {
            return Self::Float(value.program_type(), root.scalar_storage_key());
        }
        if let PureFunctionArgument::Algebraic(value) = argument
            && let Some((ty, variable)) = value.variable()
        {
            return Self::AlgebraicVariable(ty, variable);
        }
        match argument.machine_identity() {
            Some(value) => Self::Machine(value),
            None => Self::Descriptor(ArgumentKey::native(argument)),
        }
    }
}

fn application_argument_keys(
    arguments: &[PureFunctionArgument],
) -> Vec<PureApplicationArgumentKey> {
    arguments
        .iter()
        .map(PureApplicationArgumentKey::from_descriptor)
        .collect()
}

fn application_fingerprint(name: &str, keys: &[PureApplicationArgumentKey]) -> u64 {
    crate::instrumentation::record_deterministic_work(keys.len().saturating_add(1));
    let mut hasher = crate::id_hash::FingerprintHasher::default();
    name.hash(&mut hasher);
    keys.hash(&mut hasher);
    hasher.finish()
}

struct PureApplicationInterner {
    buckets: HashMap<
        u64,
        Vec<(
            String,
            Vec<PureApplicationArgumentKey>,
            Weak<PureApplicationIdentity>,
        )>,
    >,
    cleanup: VecDeque<(u64, usize)>,
    next_id: u64,
}

impl PureApplicationInterner {
    #[cfg(test)]
    fn intern(
        &mut self,
        name: String,
        arguments: Vec<PureFunctionArgument>,
    ) -> SharedPureApplication {
        let keys = application_argument_keys(&arguments);
        let fingerprint = application_fingerprint(&name, &keys);
        let identity = self.intern_identity(&name, keys, fingerprint);
        SharedPureApplication::with_identity(
            identity,
            name,
            arguments,
            crate::kernel::DeclaredResultType::none(),
        )
    }

    fn intern_identity(
        &mut self,
        name: &str,
        argument_keys: Vec<PureApplicationArgumentKey>,
        key: u64,
    ) -> Arc<PureApplicationIdentity> {
        let cleanup_limit = self.cleanup.len().min(8);
        for _ in 0..cleanup_limit {
            let Some((fingerprint, pointer)) = self.cleanup.pop_front() else {
                break;
            };
            let mut requeue = false;
            if let Some(bucket) = self.buckets.get_mut(&fingerprint) {
                let live = bucket.iter().any(|(_, _, node)| {
                    node.as_ptr() as usize == pointer && node.strong_count() != 0
                });
                if live {
                    requeue = true;
                }
                bucket.retain(|(_, _, node)| {
                    node.as_ptr() as usize != pointer || node.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.buckets.remove(&fingerprint);
                }
            }
            if requeue {
                self.cleanup.push_back((fingerprint, pointer));
            }
        }
        self.buckets
            .get(&key)
            .and_then(|bucket| {
                bucket
                    .iter()
                    .find_map(|(old_name, old_arguments, identity)| {
                        (old_name == name && old_arguments == &argument_keys)
                            .then(|| identity.upgrade())
                            .flatten()
                    })
            })
            .unwrap_or_else(|| {
                let id = self.next_id;
                self.next_id = self
                    .next_id
                    .checked_add(1)
                    .expect("Pure application interner ID exhausted");
                let identity = Arc::new(PureApplicationIdentity {
                    id,
                    fingerprint: key,
                    mentions_binder: argument_keys
                        .iter()
                        .any(PureApplicationArgumentKey::mentions_binder),
                });
                self.buckets.entry(key).or_default().push((
                    name.to_owned(),
                    argument_keys,
                    Arc::downgrade(&identity),
                ));
                self.cleanup
                    .push_back((key, Arc::as_ptr(&identity) as usize));
                identity
            })
    }
}

impl SharedPureApplication {
    fn with_identity(
        identity: Arc<PureApplicationIdentity>,
        name: String,
        arguments: Vec<PureFunctionArgument>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        // Semantic identity is interned separately from the exact payload.
        // A caller never receives a previous producer's native/shared reading,
        // and repeated readings do not accumulate a bucket of payload versions.
        // Descriptor-only calls can lend the original vector and its slots.
        // Calls with retained scalar producers assemble a slice on request.
        let arguments = if arguments
            .iter()
            .any(|argument| matches!(argument, PureFunctionArgument::Value(value) if ApplicationSlot::retains_scalar(value)))
        {
            ApplicationArguments::Slots {
                slots: arguments.into_iter().map(ApplicationSlot::new).collect(),
                written: OnceLock::new(),
                rebuilt: false,
            }
        } else {
            ApplicationArguments::Descriptors(arguments)
        };
        Self::with_arguments(identity, name, arguments, declared)
    }

    fn with_arguments(
        identity: Arc<PureApplicationIdentity>,
        name: String,
        arguments: ApplicationArguments,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        SharedPureApplication(Arc::new(SharedPureApplicationNode {
            identity,
            creation: crate::kernel::creation_sequence::next(),
            name,
            arguments,
            declared,
            #[cfg(test)]
            native_output: OnceLock::new(),
            common_arguments: Mutex::new(None),
        }))
    }

    /// Rebuild the ordered payload with the existing written-slot keys. A
    /// retained boxed replacement remains a boxed argument on explicit output.
    pub(in crate::kernel) fn rebuild_slots(
        &self,
        rewrites: Vec<ApplicationSlotRewrite>,
    ) -> Option<Self> {
        use ApplicationSlotRewrite as Rewrite;

        if rewrites.len() != self.arity() {
            return None;
        }
        if rewrites
            .iter()
            .all(|action| matches!(action, Rewrite::Keep))
        {
            return Some(self.clone());
        }
        let mut slots = Vec::with_capacity(self.arity());
        let mut keys = Vec::with_capacity(self.arity());
        for (index, action) in rewrites.into_iter().enumerate() {
            let slot = match action {
                Rewrite::Keep => {
                    if let Some(producer) = self.written_scalar_argument(index) {
                        ApplicationSlot::Scalar {
                            producer: producer.clone(),
                            output: OnceLock::new(),
                        }
                    } else {
                        ApplicationSlot::Input(self.descriptor_argument(index)?.clone())
                    }
                }
                Rewrite::BoxedMachine(root) => {
                    let original = self.written_machine_argument(index)?;
                    if root.ty() != &KernelType::Program(original.program_type())
                        || !root.is_shared_machine_operand()
                    {
                        return None;
                    }
                    ApplicationSlot::Scalar {
                        producer: crate::kernel::ExecutionValue::from(root).into(),
                        output: OnceLock::new(),
                    }
                }
                Rewrite::Descriptor(replacement) => {
                    match (self.descriptor_argument(index)?, &replacement) {
                        (PureFunctionArgument::Integer(_), PureFunctionArgument::Integer(_)) => {}
                        (
                            PureFunctionArgument::SharedMachine(before),
                            PureFunctionArgument::SharedMachine(after),
                        ) if before.ty() == after.ty() => {}
                        _ => return None,
                    }
                    ApplicationSlot::Input(replacement)
                }
            };
            // A rebuild must not materialize a kept or new boxed argument just
            // to compute its key. Unsupported scalar shapes use the old path.
            let key = match &slot {
                ApplicationSlot::Scalar { producer, .. } => {
                    PureApplicationArgumentKey::from_scalar_producer(producer)?
                }
                ApplicationSlot::Input(argument) => {
                    PureApplicationArgumentKey::from_descriptor(argument)
                }
            };
            keys.push(key);
            slots.push(slot);
        }
        Some(Self::with_arguments(
            Self::intern_identity(self.name(), keys),
            self.name().to_owned(),
            ApplicationArguments::Slots {
                slots,
                written: OnceLock::new(),
                rebuilt: true,
            },
            self.0.declared.clone(),
        ))
    }

    /// Borrow an argument whose own envelope is already a descriptor.
    pub(in crate::kernel) fn descriptor_argument(
        &self,
        index: usize,
    ) -> Option<&PureFunctionArgument> {
        match &self.0.arguments {
            ApplicationArguments::Descriptors(arguments) => arguments.get(index),
            ApplicationArguments::Slots { slots, .. } => match slots.get(index)? {
                ApplicationSlot::Input(argument) => Some(argument),
                ApplicationSlot::Scalar { .. } => None,
            },
        }
    }

    /// Prepared children belong to this exact producer payload. Opaque fallback
    /// identities are created by callers and must not be cached here: they name
    /// this application and would create a reference cycle.
    pub(crate) fn common_argument(&self, index: usize) -> Option<KernelTerm> {
        if let ApplicationArguments::Slots { rebuilt: true, .. } = &self.0.arguments
            && let Some(root) = self
                .written_machine_argument(index)
                .and_then(|producer| producer.producer_root())
            && root.is_shared_machine_operand()
        {
            return Some(root);
        }
        let generation = crate::kernel::verification_session_generation();
        let thread = std::thread::current().id();
        let mut cached = self
            .0
            .common_arguments
            .lock()
            .expect("prepared call arguments");
        if cached
            .as_ref()
            .is_none_or(|old| old.thread != thread || old.generation != generation)
        {
            *cached = Some(PreparedApplicationArguments {
                thread,
                generation,
                values: HashMap::new(),
            });
        }
        cached
            .as_mut()
            .unwrap()
            .values
            .entry(index)
            .or_insert_with(|| {
                let root = if let Some(producer) = self.written_machine_argument(index) {
                    // UInt64 admission can select a narrower class of operands.
                    if producer.program_type() == ProgramType::UInt64 {
                        return producer.retained_uint64_operand();
                    }
                    producer.producer_root()
                } else {
                    KernelTermImport::default().structural_argument(self.argument(index))
                };
                root.filter(|root| !root.requires_native_argument_input())
            })
            .clone()
    }
    pub(crate) fn intern(name: String, arguments: Vec<PureFunctionArgument>) -> Self {
        Self::intern_declared(name, arguments, crate::kernel::DeclaredResultType::none())
    }

    /// Intern an application with the result type its callee declares,
    /// taken from the declaration (or a carrier that retains it), never from
    /// the format a context reads the result at.
    pub(crate) fn intern_declared(
        name: String,
        arguments: Vec<PureFunctionArgument>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        let identity = Self::identity_for(&name, &arguments);
        Self::with_identity(identity, name, arguments, declared)
    }

    /// A test fixture's application, of a callee declared at `int32`.
    #[cfg(test)]
    pub(crate) fn intern_fixture(name: String, arguments: Vec<PureFunctionArgument>) -> Self {
        Self::intern_declared(name, arguments, crate::kernel::DeclaredResultType::int32())
    }

    /// Re-intern a Click function call from a carrier that kept its declared
    /// result type: an old call, a written call or a call node's leaf. A
    /// carrier that lost it names a producer that dropped the declaration.
    #[track_caller]
    pub(crate) fn intern_carried(
        name: String,
        arguments: Vec<PureFunctionArgument>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        debug_assert!(
            declared.get().is_some(),
            "the call of `{name}` was re-interned without its declared result type"
        );
        Self::intern_declared(name, arguments, declared)
    }

    /// The result type the callee declares, where the application's maker
    /// had its declaration.
    pub(crate) fn declared(&self) -> &crate::kernel::DeclaredResultType {
        &self.0.declared
    }

    pub(crate) fn identity_for(
        name: &str,
        arguments: &[PureFunctionArgument],
    ) -> Arc<PureApplicationIdentity> {
        Self::intern_identity(name, application_argument_keys(arguments))
    }

    /// Keep the selected scalar producers when a written call becomes an application.
    #[cfg(test)]
    pub(in crate::kernel) fn slot_fixture(name: String, slots: &[ApplicationSlot]) -> Self {
        Self::from_written_slots(name, slots, crate::kernel::DeclaredResultType::int32())
    }

    pub(in crate::kernel::primitives) fn from_written_slots(
        name: String,
        slots: &[ApplicationSlot],
        declared: DeclaredResultType,
    ) -> Self {
        debug_assert!(declared.get().is_some(), "missing result type for {name}");
        Self::retained_slots(name, slots, declared)
    }

    #[cfg(test)]
    pub(in crate::kernel) fn retained_slot_fixture(
        name: String,
        slots: &[ApplicationSlot],
        declared: DeclaredResultType,
    ) -> Self {
        Self::retained_slots(name, slots, declared)
    }

    fn retained_slots(
        name: String,
        slots: &[ApplicationSlot],
        declared: DeclaredResultType,
    ) -> Self {
        let identity = Self::identity_for_written_slots(&name, slots);
        let arguments = ApplicationArguments::Slots {
            slots: slots.iter().map(ApplicationSlot::retained_input).collect(),
            written: OnceLock::new(),
            rebuilt: false,
        };
        Self::with_arguments(identity, name, arguments, declared)
    }

    pub(in crate::kernel) fn identity_for_written_slots(
        name: &str,
        slots: &[ApplicationSlot],
    ) -> Arc<PureApplicationIdentity> {
        Self::intern_identity(
            name,
            slots
                .iter()
                .map(PureApplicationArgumentKey::from_written_slot)
                .collect(),
        )
    }

    pub(crate) fn identity_for_boolean_call(
        name: &str,
        arguments: &[KernelTerm],
        mut nested_call: impl FnMut(&KernelTerm) -> Option<Arc<PureApplicationIdentity>>,
    ) -> Arc<PureApplicationIdentity> {
        let keys = arguments
            .iter()
            .map(|arg| {
                if let Some(identity) = nested_call(arg) {
                    return PureApplicationArgumentKey::BooleanCall(identity);
                }
                let descriptor = arg
                    .boolean_call_argument_descriptor()
                    .expect("Boolean call argument");
                PureApplicationArgumentKey::from_descriptor(&descriptor)
            })
            .collect();
        Self::intern_identity(name, keys)
    }

    pub(super) fn identity_for_call(
        name: &str,
        arguments: &[KernelTerm],
        inputs: Option<&HashMap<&KernelTerm, PureFunctionArgument>>,
    ) -> Option<Arc<PureApplicationIdentity>> {
        let keys = arguments
            .iter()
            .map(|root| {
                // For a plain, binder-free call, observation normalization
                // selects its application identity. Admission just computed it
                // for this exact producer. Captured applications keep their
                // own arguments and still go through the ordinary reader.
                if let Some(PureFunctionArgument::SharedMachine(word)) =
                    inputs.and_then(|inputs| inputs.get(root))
                    && matches!(root.node(), KernelTermNode::Call { .. })
                    && !root.mentions_binder()
                    && root.captured_machine_application().is_none()
                    && word.producer() == root
                    && root.call_application_identity().is_some()
                {
                    return Some(PureApplicationArgumentKey::Machine(word.clone()));
                }
                PureApplicationArgumentKey::from_root(root)
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self::intern_identity(name, keys))
    }

    pub(in crate::kernel) fn identity_for_argument_roots<'a>(
        name: &str,
        arguments: impl Iterator<Item = (&'a KernelTerm, Option<&'a SharedMachineIntegerTerm>)>,
    ) -> Option<Arc<PureApplicationIdentity>> {
        let keys = arguments
            .map(|(argument, selected)| match selected {
                Some(value) => Some(PureApplicationArgumentKey::Machine(
                    value.argument_identity(),
                )),
                None => PureApplicationArgumentKey::from_root(argument),
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self::intern_identity(name, keys))
    }

    fn intern_identity(
        name: &str,
        argument_keys: Vec<PureApplicationArgumentKey>,
    ) -> Arc<PureApplicationIdentity> {
        static INTERNER: OnceLock<Mutex<PureApplicationInterner>> = OnceLock::new();
        // Hashing a native argument can prepare a retained Integer identity.
        let fingerprint = application_fingerprint(name, &argument_keys);
        INTERNER
            .get_or_init(|| {
                Mutex::new(PureApplicationInterner {
                    buckets: HashMap::new(),
                    cleanup: VecDeque::new(),
                    next_id: 0,
                })
            })
            .lock()
            .expect("Pure application interner lock poisoned")
            .intern_identity(name, argument_keys, fingerprint)
    }

    /// Whether an argument of this application names a binder
    /// ([`PureApplicationIdentity`]).
    pub(crate) fn mentions_binder(&self) -> bool {
        self.0.identity.mentions_binder
    }

    pub(crate) fn identity(&self) -> Arc<PureApplicationIdentity> {
        self.0.identity.clone()
    }

    pub(crate) fn id(&self) -> u64 {
        self.0.identity.id
    }

    /// The identity's stored content fingerprint.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0.identity.fingerprint
    }
    /// Exact producer payload identity, distinct from semantic application identity.
    /// A retained application keeps this allocation alive while its key is used.
    pub(crate) fn payload_id(&self) -> usize {
        Arc::as_ptr(&self.0) as usize
    }
    /// The payload's creation number: what a content fingerprint hashes to
    /// tell exact producers apart, where equality compares [`Self::payload_id`].
    pub(crate) fn payload_creation(&self) -> u64 {
        self.0.creation
    }
    pub(crate) fn name(&self) -> &str {
        &self.0.name
    }
    fn inputs(&self) -> ApplicationInputs<'_> {
        match &self.0.arguments {
            ApplicationArguments::Slots { slots, .. } => ApplicationInputs::Slots(slots),
            ApplicationArguments::Descriptors(arguments) => {
                ApplicationInputs::Descriptors(arguments)
            }
        }
    }
    pub(crate) fn arity(&self) -> usize {
        self.inputs().len()
    }
    pub(crate) fn argument_slot(&self, index: usize) -> Option<ApplicationArgumentView<'_>> {
        self.inputs().get(index)
    }
    pub(crate) fn argument_views(
        &self,
    ) -> impl ExactSizeIterator<Item = ApplicationArgumentView<'_>> + DoubleEndedIterator {
        self.inputs().iter()
    }
    pub(in crate::kernel) fn written_scalar_argument(
        &self,
        index: usize,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].scalar_producer()
    }

    pub(in crate::kernel) fn written_machine_argument(
        &self,
        index: usize,
    ) -> Option<&crate::kernel::RetainedProgramValue> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].machine_producer()
    }

    pub(crate) fn retained_compound_machine_argument(&self, index: usize) -> Option<&KernelTerm> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].retained_compound_machine_argument()
    }

    pub(crate) fn retained_match_argument(&self, index: usize) -> Option<&KernelTerm> {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return None;
        };
        slots[index].retained_match_argument()
    }

    pub(super) fn has_written_machine_arguments(&self) -> bool {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return false;
        };
        crate::instrumentation::record_deterministic_work(slots.len());
        (0..slots.len()).any(|index| self.written_machine_argument(index).is_some())
    }

    pub(crate) fn argument(&self, index: usize) -> &PureFunctionArgument {
        match &self.0.arguments {
            ApplicationArguments::Slots { slots, .. } => slots[index].written(),
            ApplicationArguments::Descriptors(arguments) => &arguments[index],
        }
    }
    pub(crate) fn arguments(&self) -> &[PureFunctionArgument] {
        match &self.0.arguments {
            ApplicationArguments::Descriptors(arguments) => arguments,
            ApplicationArguments::Slots { slots, written, .. } => written.get_or_init(|| {
                crate::instrumentation::record_deterministic_work(slots.len());
                slots.iter().map(|slot| slot.written().clone()).collect()
            }),
        }
    }
    #[cfg(test)]
    pub(crate) fn has_native_call_output(&self) -> bool {
        self.0.native_output.get().is_some()
            || matches!(
                &self.0.arguments,
                ApplicationArguments::Slots { written, .. } if written.get().is_some()
            )
    }

    #[cfg(test)]
    pub(crate) fn has_written_scalar_argument_output(&self, index: usize) -> bool {
        let ApplicationArguments::Slots { slots, .. } = &self.0.arguments else {
            return false;
        };
        matches!(&slots[index], ApplicationSlot::Scalar { output, .. } if output.get().is_some())
    }

    /// Compatibility output for tests that still borrow a complete machine
    /// word. Reading the name, slots, or identity does not construct this output.
    #[cfg(test)]
    pub(crate) fn native_call(&self) -> &OldMachineTerm {
        self.0.native_output.get_or_init(|| {
            crate::instrumentation::record_deterministic_work(self.arity() + 1);
            OldMachineTerm::ClickFunctionApplication {
                name: self.0.name.clone(),
                arguments: self.arguments().to_vec(),
                declared: self.0.declared.clone(),
            }
        })
    }
}

impl fmt::Debug for SharedPureApplication {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PureApplication")
            .field("name", &self.name())
            .field("arguments", &self.arguments())
            .finish()
    }
}
impl PartialEq for SharedPureApplication {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for SharedPureApplication {}
impl PartialOrd for SharedPureApplication {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SharedPureApplication {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl Hash for SharedPureApplication {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.identity.hash(state);
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum IntegerRangeFoldIndex {
    Int32 {
        start: SharedIntegerRangeEndpoint,
        end: SharedIntegerRangeEndpoint,
    },
    /// A range of unsigned 64-bit values, the type of a `size_t` or `usize`
    /// index. Its order is unsigned 64-bit order and its item is a `uint64`.
    UInt64 {
        start: SharedIntegerRangeEndpoint,
        end: SharedIntegerRangeEndpoint,
    },
    Integer {
        start: SharedIntegerTerm,
        end: SharedIntegerTerm,
    },
}

impl IntegerRangeFoldIndex {
    /// The machine type of the item a body binds, or `None` for a range of
    /// mathematical integers, whose item is an Integer variable.
    pub(crate) fn machine_item_type(&self) -> Option<MachineIntegerType> {
        match self {
            Self::Int32 { .. } => Some(MachineIntegerType::Int32),
            Self::UInt64 { .. } => Some(MachineIntegerType::UInt64),
            Self::Integer { .. } => None,
        }
    }
}

#[derive(Clone)]
pub struct SharedIntegerRangeEndpoint {
    node: SharedMachineIntegerTerm,
}

impl fmt::Debug for SharedIntegerRangeEndpoint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_tuple("SharedIntegerRangeEndpoint")
            .field(self.machine_operand())
            .finish()
    }
}

impl PartialEq for SharedIntegerRangeEndpoint {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for SharedIntegerRangeEndpoint {}

impl PartialOrd for SharedIntegerRangeEndpoint {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SharedIntegerRangeEndpoint {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl Hash for SharedIntegerRangeEndpoint {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.node.hash(state);
    }
}

impl SharedIntegerRangeEndpoint {
    pub(crate) fn from_shared(root: KernelTerm) -> Option<Self> {
        if let Some(node) = root.retained_range_endpoint() {
            return Some(Self { node });
        }
        SharedMachineIntegerTerm::from_shared_same_width(MachineIntegerType::Int32, &root)
            .or_else(|| {
                SharedMachineIntegerTerm::from_shared(
                    MachineIntegerType::Int32,
                    root.with_machine_observation_type(MachineIntegerType::Int32),
                )
            })
            .map(|node| Self { node })
    }

    pub fn machine_operand(&self) -> &SharedMachineIntegerTerm {
        &self.node
    }

    pub(crate) fn with_shared_operand(&self, root: KernelTerm) -> Option<Self> {
        SharedMachineIntegerTerm::from_shared(self.node.ty(), root).map(|node| Self { node })
    }

    pub fn id(&self) -> u64 {
        self.node.id()
    }
    pub(crate) fn fingerprint(&self) -> u64 {
        self.node.fingerprint()
    }
}

impl Clone for IntegerTerm {
    fn clone(&self) -> Self {
        match self {
            Self::Constant(value) => Self::Constant(value.clone()),
            Self::Variable(variable) => Self::Variable(*variable),
            Self::Machine(value) => Self::Machine(value.clone()),
            Self::Negate(value) => Self::Negate(value.clone()),
            Self::Add(left, right) => Self::Add(left.clone(), right.clone()),
            Self::Subtract(left, right) => Self::Subtract(left.clone(), right.clone()),
            Self::Multiply(left, right) => Self::Multiply(left.clone(), right.clone()),
            Self::TruncatingQuotient(left, right) => {
                Self::TruncatingQuotient(left.clone(), right.clone())
            }
            Self::TruncatingRemainder(left, right) => {
                Self::TruncatingRemainder(left.clone(), right.clone())
            }
            Self::PureFunctionApplication(application) => {
                Self::PureFunctionApplication(application.clone())
            }
            Self::AlgebraicMatch { scrutinee, arms } => Self::AlgebraicMatch {
                scrutinee: scrutinee.clone(),
                arms: arms.clone(),
            },
            Self::If {
                condition,
                then_term,
                else_term,
            } => Self::If {
                condition: condition.clone(),
                then_term: then_term.clone(),
                else_term: else_term.clone(),
            },
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => Self::RangeFold {
                index: index.clone(),
                initial: initial.clone(),
                accumulator: *accumulator,
                item: *item,
                body: body.clone(),
            },
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum MachineIntegerType {
    Int8,
    Int16,
    Int32,
    UInt8,
    UInt16,
    UInt32,
    Int64,
    UInt64,
    Int128,
    UInt128,
}

impl MachineIntegerType {
    /// The signed format of this format's width: the one format a width's
    /// erased roots ([`crate::kernel::ErasedRoot`]) are keyed at.
    pub(crate) fn signed_of_width(self) -> Self {
        match self {
            Self::Int8 | Self::UInt8 => Self::Int8,
            Self::Int16 | Self::UInt16 => Self::Int16,
            Self::Int32 | Self::UInt32 => Self::Int32,
            Self::Int64 | Self::UInt64 => Self::Int64,
            Self::Int128 | Self::UInt128 => Self::Int128,
        }
    }

    /// Make a symbolic value for a fresh declaration or proof binder.
    pub fn symbolic_value(self, variable: Variable) -> ProgramValue {
        match self {
            Self::Int8 => ProgramValue::Int8(crate::kernel::RetainedInt8::variable(variable)),
            Self::Int16 => ProgramValue::Int16(crate::kernel::RetainedInt16::variable(variable)),
            Self::Int32 => ProgramValue::Int32(crate::kernel::RetainedInt32::variable(variable)),
            Self::UInt8 => ProgramValue::UInt8(crate::kernel::RetainedUInt8::variable(variable)),
            Self::UInt16 => ProgramValue::UInt16(crate::kernel::RetainedUInt16::variable(variable)),
            Self::UInt32 => ProgramValue::UInt32(crate::kernel::RetainedUInt32::variable(variable)),
            Self::Int64 => ProgramValue::Int64(
                RetainedInt64::from_declared_variable(variable)
                    .expect("a symbolic declaration has no load identity"),
            ),
            Self::UInt64 => ProgramValue::UInt64(
                RetainedUInt64::from_declared_variable(variable)
                    .expect("a symbolic declaration has no load identity"),
            ),
            Self::Int128 => ProgramValue::Int128(crate::kernel::RetainedInt128::variable(variable)),
            Self::UInt128 => {
                ProgramValue::UInt128(crate::kernel::RetainedUInt128::variable(variable))
            }
        }
    }

    pub fn from_program_type(program_type: ProgramType) -> Option<Self> {
        Some(match program_type {
            ProgramType::Int8 => Self::Int8,
            ProgramType::Int16 => Self::Int16,
            ProgramType::Int32 => Self::Int32,
            ProgramType::UInt8 => Self::UInt8,
            ProgramType::UInt16 => Self::UInt16,
            ProgramType::UInt32 => Self::UInt32,
            ProgramType::Int64 => Self::Int64,
            ProgramType::UInt64 => Self::UInt64,
            ProgramType::Int128 => Self::Int128,
            ProgramType::UInt128 => Self::UInt128,
            _ => return None,
        })
    }

    pub fn program_type(self) -> ProgramType {
        match self {
            Self::Int8 => ProgramType::Int8,
            Self::Int16 => ProgramType::Int16,
            Self::Int32 => ProgramType::Int32,
            Self::UInt8 => ProgramType::UInt8,
            Self::UInt16 => ProgramType::UInt16,
            Self::UInt32 => ProgramType::UInt32,
            Self::Int64 => ProgramType::Int64,
            Self::UInt64 => ProgramType::UInt64,
            Self::Int128 => ProgramType::Int128,
            Self::UInt128 => ProgramType::UInt128,
        }
    }
}

/// A signed machine width for definedness of addition and subtraction
/// from the operands' constant bounds.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum SignedDefinedWidth {
    Int32,
    Int64,
}

impl SignedDefinedWidth {
    /// The type name, as the certificate node and diagnostics spell it.
    pub fn name(self) -> &'static str {
        match self {
            Self::Int32 => "int32",
            Self::Int64 => "int64",
        }
    }

    /// The inclusive value range of the width.
    pub fn range(self) -> (i64, i64) {
        match self {
            Self::Int32 => (i64::from(i32::MIN), i64::from(i32::MAX)),
            Self::Int64 => (i64::MIN, i64::MAX),
        }
    }
}

/// Retained machine operand. Deliberately has no native Deref/AsRef: checked
/// consumers inspect `operand_view`; native output conversion is explicit.
pub struct SharedMachineIntegerTerm(Arc<SharedMachineIntegerNode>);

struct SharedMachineIntegerNode {
    id: u64,
    /// The interner's content hash of the observation key
    /// ([`MachineIntegerKey::fingerprint`]): fixed-key, over children's
    /// stored fingerprints, never an allocation id or arena token. `Hash`
    /// writes it, so hashes over observations are history-free.
    fingerprint: u64,
    ty: MachineIntegerType,
    operand: MachineIntegerOperand,
    /// The observation's value reading ([`SharedMachineIntegerTerm::value_reading`]),
    /// computed once on first use.
    reading: OnceLock<Option<IntegerTerm>>,
}

/// A shared observation's root at the observation's format. A same-width
/// observation may be interned from its source root of the other signedness;
/// the typed reading is then built on first request.
struct TypedRoot {
    source: KernelTerm,
    typed: OnceLock<KernelTerm>,
    /// The erased root this observation is keyed by, held so that its id
    /// stays assigned while the observation lives.
    _erased: Option<crate::kernel::ErasedRoot>,
}

impl TypedRoot {
    fn new(source: KernelTerm, erased: Option<crate::kernel::ErasedRoot>) -> Self {
        Self {
            source,
            typed: OnceLock::new(),
            _erased: erased,
        }
    }

    fn get(&self, ty: MachineIntegerType) -> &KernelTerm {
        if self.source.ty() == &KernelType::Program(ty.program_type()) {
            return &self.source;
        }
        self.typed.get_or_init(|| {
            debug_assert!(
                matches!(self.source.ty(), KernelType::Program(program)
                    if MachineIntegerType::from_program_type(*program)
                        .is_some_and(|source| source.format().width() == ty.format().width())),
                "only a same-width reading is built lazily"
            );
            let typed = self.source.with_machine_observation_type(ty);
            debug_assert_eq!(
                typed.erased_root().map(|root| root.id()),
                self.source.erased_root().map(|root| root.id()),
                "a lazy reading has its source's erased root"
            );
            typed
        })
    }
}

enum MachineIntegerOperand {
    Shared {
        root: TypedRoot,
        native_source: OnceLock<MachineIntegerNativeSource>,
        structural: OnceLock<MachineWordSpelling>,
    },
    // The observation key can coincide while the typed producers spell different arguments.
    ExactShared {
        producer: SharedMachineIntegerTerm,
        _identity: SharedMachineIntegerTerm,
    },
    Selected {
        identity: Option<SharedMachineIntegerTerm>,
        producer: WrittenObservation,
        root: OnceLock<KernelTerm>,
        #[cfg(test)]
        word: OnceLock<OldMachineTerm>,
    },
    // A call or floating operand retains its own slot. It can supply a
    // producer even when its numeric identity has no arithmetic operand.
    ExactWritten {
        root: KernelTerm,
        _identity: SharedMachineIntegerTerm,
    },
}

enum WrittenObservation {
    Read(WrittenMachineRead),
    Root(KernelTerm),
    Address(SharedAddress, AddressObjectClass),
}

impl WrittenObservation {
    fn root(&self, ty: MachineIntegerType) -> KernelTerm {
        match self {
            Self::Read(read) => read.producer(ty),
            Self::Root(root) => root.clone(),
            Self::Address(address, class) => {
                KernelTerm::shared_pointer_address_observation(ty, address.clone(), class.clone())
            }
        }
    }

    #[cfg(test)]
    fn word(&self) -> OldMachineTerm {
        match self {
            Self::Read(read) => read.clone().into_word(),
            Self::Root(root) => KernelTermExport::machine(root).expect("selected observation root"),
            Self::Address(address, class) => OldMachineTerm::IntegerAddress(
                Box::new(address.export().expect("selected written address")),
                class.clone(),
            ),
        }
    }
}

/// The observation may use the exact spelling supplied by its caller. When
/// there is no such spelling, both native readers borrow the structural value.
enum MachineIntegerNativeSource {
    Written(MachineWordSpelling),
    #[cfg(test)]
    Structural,
}

enum MachineWordSpelling {
    Supplied(KernelTerm),
    #[cfg(test)]
    Output(OldMachineTerm),
    // TODO(M5): a Click call keeps its supplied application beside its call
    // root; this is a second form of the same value and goes with the
    // remaining native readers.
    Application(SharedPureApplication),
}

impl MachineWordSpelling {
    #[cfg(test)]
    fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Supplied(input) => input.retained_machine_input().expect("supplied word slot"),
            Self::Output(word) => word,
            Self::Application(producer) => producer.native_call(),
        }
    }
}

fn retain_supplied_machine_word(
    source: &OnceLock<MachineIntegerNativeSource>,
    ty: MachineIntegerType,
    word: OldMachineTerm,
) {
    if source.get().is_none() {
        let _ = source.set(MachineIntegerNativeSource::Written(
            MachineWordSpelling::Supplied(KernelTerm::from_written_word_slot(ty, word.into())),
        ));
    }
}

impl Clone for SharedMachineIntegerTerm {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialOrd for SharedMachineIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for SharedMachineIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}
impl fmt::Debug for SharedMachineIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SharedMachineIntegerTerm")
            .field("id", &self.id())
            .field("fingerprint", &self.0.fingerprint)
            .field("type", &self.ty())
            .finish()
    }
}

// Retained observations have exact, format-tagged identities. Hashing or
// comparing a lookup key must not request the boxed operand.
impl PartialEq for SharedMachineIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}
impl Eq for SharedMachineIntegerTerm {}
impl std::hash::Hash for SharedMachineIntegerTerm {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}

pub(crate) fn clear_machine_observation_memo() {
    observation_identity::clear();
}

pub(in crate::kernel::primitives) mod observation_identity;

impl SharedMachineIntegerTerm {
    /// Depth of a read-free arithmetic root, counting its leaves. Reuse
    /// cached depths and visit shared children at most once.
    pub(in crate::kernel) fn read_free_root_depth(root: &KernelTerm) -> Option<usize> {
        if !matches!(
            root.node(),
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
        ) {
            return None;
        }
        enum Task<'a> {
            Visit(MachineOperandView<'a>),
            Finish(Option<u64>, usize),
        }
        let mut known = HashMap::new();
        let mut heights = Vec::new();
        let mut pending = vec![Task::Visit(MachineOperandView::Shared(root))];
        while let Some(task) = pending.pop() {
            match task {
                Task::Visit(view) => {
                    let id = match view {
                        MachineOperandView::Shared(node) => {
                            if let Some(height) = node.plain_word_depth() {
                                heights.push(height);
                                continue;
                            }
                            Some(node.id())
                        }
                        MachineOperandView::Old(_) => None,
                    };
                    if let Some(height) = id.and_then(|key| known.get(&key)) {
                        heights.push(*height);
                        continue;
                    }
                    if let Some((_, _, [left, right])) = view.binary() {
                        pending.extend([
                            Task::Finish(id, 2),
                            Task::Visit(right),
                            Task::Visit(left),
                        ]);
                    } else if let Some((_, _, child)) = view.unary() {
                        pending.extend([Task::Finish(id, 1), Task::Visit(child)]);
                    } else {
                        if let WrittenMachineLeaf::Variable(name) = view.written_leaf()?
                            && (crate::kernel::registered_load_kind_for_variable(&name).is_some()
                                || crate::kernel::is_load_variable(&name))
                        {
                            return None;
                        }
                        heights.push(1);
                        if let Some(key) = id {
                            known.insert(key, 1);
                        }
                    }
                }
                Task::Finish(id, arity) => {
                    let children = heights.len() - arity;
                    let height = 1 + heights.drain(children..).max()?;
                    if let Some(key) = id {
                        known.insert(key, height);
                    }
                    heights.push(height);
                }
            }
        }
        heights.pop()
    }

    /// A Click function call is its shared call root: every entry that
    /// receives the call's word (`intern`, the observation identity
    /// and `machine_arithmetic`) builds that root with
    /// [`KernelTermImport::click_call_root`], so the call has one identity.
    /// The supplied application stays beside the root as its spelling.
    /// `None` exactly when `value` is not a Click function call.
    pub(in crate::kernel) fn click_call(
        ty: MachineIntegerType,
        value: &OldMachineTerm,
    ) -> Option<Self> {
        let OldMachineTerm::ClickFunctionApplication {
            name,
            arguments,
            declared,
        } = value
        else {
            return None;
        };
        let producer = SharedPureApplication::intern_carried(
            name.clone(),
            arguments.clone(),
            declared.clone(),
        );
        Some(Self::from_click_application(ty, producer))
    }

    pub(super) fn from_click_application(
        ty: MachineIntegerType,
        producer: SharedPureApplication,
    ) -> Self {
        let root = KernelTermImport::click_call_root(ty, &producer);
        let call = Self::from_shared(ty, root).expect("a Click call root is a shared operand");
        let spelled = match &call.0.operand {
            MachineIntegerOperand::ExactShared { producer, .. } => producer,
            _ => &call,
        };
        let source = {
            let MachineIntegerOperand::Shared {
                root, structural, ..
            } = &spelled.0.operand
            else {
                return call;
            };
            let spelling =
                structural.get_or_init(|| MachineWordSpelling::Application(producer.clone()));
            if matches!(spelling, MachineWordSpelling::Application(stored)
                if stored.payload_id() == producer.payload_id())
            {
                return call;
            }
            root.source.clone()
        };
        // Another written spelling of the same call: one identity, and this
        // producer keeps its own payload.
        let (id, fingerprint) = (call.id(), call.0.fingerprint);
        let node = |operand| {
            Self(Arc::new(SharedMachineIntegerNode {
                id,
                fingerprint,
                ty,
                operand,
                reading: OnceLock::new(),
            }))
        };
        let spelled = node(MachineIntegerOperand::Shared {
            // The identity holds the root's erased key.
            root: TypedRoot::new(source, None),
            native_source: OnceLock::new(),
            structural: OnceLock::from(MachineWordSpelling::Application(producer)),
        });
        node(MachineIntegerOperand::ExactShared {
            producer: spelled,
            _identity: call,
        })
    }

    fn with_exact_slot(identity: Self, slot: WrittenWordSlot) -> Self {
        Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty: identity.ty(),
            operand: MachineIntegerOperand::ExactWritten {
                root: KernelTerm::from_written_word_slot(identity.ty(), slot),
                _identity: identity,
            },
            reading: OnceLock::new(),
        }))
    }

    pub fn intern(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        match value {
            OldMachineTerm::IntegerAddress(address, class) => {
                Self::address_observation(ty, address.shared(), class)
            }
            OldMachineTerm::MemoryLoad(read) => Self::registered_read_observation(ty, &read),
            call @ OldMachineTerm::PureFunctionApplication { .. } => {
                let identity = Self::intern_numeric(ty, call.clone());
                Self::with_exact_slot(identity, call.into())
            }
            word => Self::intern_numeric(ty, word),
        }
    }

    /// Observe an input whose producer still has a selected spelling.
    /// A call can admit an arithmetic identity while its unsized argument
    /// descriptors remain part of the exact input.
    pub(in crate::kernel) fn from_retained_input(
        ty: MachineIntegerType,
        mut source: &KernelTerm,
    ) -> Option<Self> {
        use KernelTermNode as N;
        use WrittenWordSlot as Slot;
        while let N::MachineObservationInput { observation, .. } = source.node() {
            source = observation.written_producer();
        }
        if let N::ImportedScalar(input) = source.node() {
            MachineIntegerType::from_program_type(input.carrier())?;
        }
        match source.node() {
            N::ApplicationCount(count) => {
                return Some(Self::count_observation(ty, &count.application));
            }
            N::IntegerAddress {
                address,
                object_class,
                ..
            } => {
                return Some(Self::address_observation(
                    ty,
                    address,
                    AddressObjectClass::new(object_class.clone()),
                ));
            }
            N::MemoryLoad { .. } => {
                return Self::from_selected_read_root(ty, source.with_machine_observation_type(ty));
            }
            N::Call { .. } => {
                if let Some(application) = source.captured_machine_application() {
                    return Some(Self::from_click_application(ty, application.clone()));
                }
                return Self::observe_call_root(ty, source.with_machine_observation_type(ty));
            }
            _ => {}
        }
        match source.node().written_word_slot() {
            Some(Slot::Read(read, _)) => return Some(Self::registered_read_observation(ty, read)),
            Some(Slot::Address(address, class, _)) => {
                return Some(Self::address_observation(
                    ty,
                    address.shared(),
                    class.clone(),
                ));
            }
            Some(Slot::MixedCall(call)) => {
                return Some(Self::from_click_application(ty, call.application()));
            }
            Some(slot @ Slot::Float(_)) => {
                let root = KernelTerm::from_written_word_slot(ty, slot.retained_input());
                return Some(Self::with_exact_slot(
                    Self::opaque_identity(ty, root),
                    slot.retained_input(),
                ));
            }
            _ => {}
        }
        let root = KernelTermImport::default().machine_operator_input(source, ty)?;
        let identity = if root.node().written_word_slots().is_some() {
            Self::word_call_identity(ty, &root)
        } else {
            Self::observe_shared(ty, root)?
        };
        if let Some(slot) = source.node().selected_call_input() {
            return Some(Self::with_exact_slot(identity, slot));
        }
        if let MachineIntegerOperand::Shared { native_source, .. } = &identity.0.operand
            && native_source.get().is_none()
            && let Some(slot) = source.node().written_word_slot()
        {
            let supplied = KernelTerm::from_written_word_slot(ty, slot.retained_input());
            let _ = native_source.set(MachineIntegerNativeSource::Written(
                MachineWordSpelling::Supplied(supplied),
            ));
        }
        Some(identity)
    }

    pub(super) fn from_selected_read_root(
        ty: MachineIntegerType,
        root: KernelTerm,
    ) -> Option<Self> {
        let identity = Self::observe_shared(ty, root.clone())?;
        Some(Self::with_written_observation(
            identity,
            WrittenObservation::Root(root),
        ))
    }

    pub(in crate::kernel) fn from_selected_address_root(
        ty: MachineIntegerType,
        root: &KernelTerm,
    ) -> Option<Self> {
        let KernelTermNode::IntegerAddress {
            address,
            object_class,
            ..
        } = root.node()
        else {
            return None;
        };
        let class = AddressObjectClass::new(object_class.clone());
        let identity = Self::address_identity(ty, address, &class);
        Some(Self::with_written_observation(
            identity,
            WrittenObservation::Root(root.clone()),
        ))
    }

    pub(in crate::kernel) fn registered_read_observation(
        ty: MachineIntegerType,
        read: &WrittenMachineRead,
    ) -> Self {
        let identity = Self::observe_shared(ty, read.producer(ty))
            .expect("a registered read is a typed machine observation");
        Self::with_written_observation(identity, WrittenObservation::Read(read.clone()))
    }

    fn address_observation(
        ty: MachineIntegerType,
        address: &SharedAddress,
        class: AddressObjectClass,
    ) -> Self {
        Self::with_written_observation(
            Self::address_identity(ty, address, &class),
            WrittenObservation::Address(address.clone(), class),
        )
    }

    fn count_observation(ty: MachineIntegerType, application: &SharedPureApplication) -> Self {
        let root = KernelTerm::count_for_observation(ty, application, false);
        Self::observe_shared(ty, root).expect("count observation")
    }

    fn address_identity(
        ty: MachineIntegerType,
        address: &SharedAddress,
        class: &AddressObjectClass,
    ) -> Self {
        Self::intern_key(MachineIntegerKey::address(ty, address), || {
            MachineIntegerOperand::Selected {
                identity: None,
                producer: WrittenObservation::Address(address.clone(), class.clone()),
                root: OnceLock::new(),
                #[cfg(test)]
                word: OnceLock::new(),
            }
        })
    }

    fn with_written_observation(identity: Self, producer: WrittenObservation) -> Self {
        Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty: identity.ty(),
            operand: MachineIntegerOperand::Selected {
                identity: Some(identity),
                producer,
                root: OnceLock::new(),
                #[cfg(test)]
                word: OnceLock::new(),
            },
            reading: OnceLock::new(),
        }))
    }

    /// Look up an opaque word call without interning a new observation.
    /// Its unsized child has no arithmetic argument format.
    pub(in crate::kernel) fn existing_int32_nested_word_call(
        root: &KernelTerm,
    ) -> Option<Option<Self>> {
        let ty = MachineIntegerType::Int32;
        if root.ty() != &KernelType::Program(ty.program_type()) {
            return None;
        }
        root.node().nested_int32_word_call_key()?;
        Some(Self::find_existing(&MachineIntegerKey::word_call(ty, root)))
    }

    /// The numeric key can be shared by an exact read and an indexed
    /// read. Keep the supplied call as the producer in either case.
    pub(in crate::kernel) fn from_selected_word_call(
        ty: MachineIntegerType,
        root: &KernelTerm,
    ) -> Option<Self> {
        if root.ty() != &KernelType::Program(ty.program_type()) {
            return None;
        }
        let identity = Self::written_call_identity(ty, root)?;
        Some(Self::with_written_observation(
            identity,
            WrittenObservation::Root(root.clone()),
        ))
    }

    fn written_call_identity(ty: MachineIntegerType, root: &KernelTerm) -> Option<Self> {
        let (name, slots) = root.node().written_word_slots()?;
        use crate::kernel::WrittenCompoundPart as Part;

        if !matches!(root.node(), KernelTermNode::WrittenMachine(_))
            || crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)
                .is_some()
        {
            return None;
        }
        if ty.format().bits() == 128 {
            return None;
        }
        let word32 = matches!(ty, MachineIntegerType::Int32 | MachineIntegerType::UInt32);
        let mut all_leaves = true;
        let mut has_variable = false;
        // The arithmetic importer requires a format on every written argument.
        // Matches, folds and choices have no such format. Their scalar keys
        // already retain the branches and binders, even when the call cannot
        // supply an exact key for a narrow producer.
        let mut read_or_call = false;
        for slot in slots {
            crate::instrumentation::record_deterministic_work(1);
            if let WrittenWordSlot::Leaf(leaf, ..) = slot {
                has_variable |= matches!(
                    leaf,
                    crate::kernel::execution_value::WrittenOperandLeaf::Variable(_)
                );
                continue;
            }
            all_leaves = false;
            if !word32 && !crate::kernel::eval::is_narrow_format(ty) {
                return None;
            }
            match slot {
                WrittenWordSlot::Produced(value)
                    if matches!(
                        value.operand_root().node(),
                        KernelTermNode::Match(_)
                            | KernelTermNode::Fold(_)
                            | KernelTermNode::If { .. }
                    ) =>
                {
                    return Some(Self::word_call_identity(ty, root));
                }
                WrittenWordSlot::Compound(word)
                    if matches!(
                        word.parts().first(),
                        Some(Part::Match(..) | Part::Fold(..) | Part::Choice(_))
                    ) =>
                {
                    return Some(Self::word_call_identity(ty, root));
                }
                WrittenWordSlot::Read(..) => read_or_call = true,
                WrittenWordSlot::Call(_) if word32 => read_or_call = true,
                _ => {}
            }
        }
        // Size leaves from the written operands, never from the result or
        // from a later observation. A bare variable keeps the call opaque.
        if all_leaves {
            if has_variable {
                return Some(Self::word_call_identity(ty, root));
            }
            let call = KernelTermImport::default()
                .machine_word_call(ty, name, MachineCallWords::Written(slots))
                .expect("sized word call leaves");
            return Self::from_shared(ty, call);
        }
        if !read_or_call {
            return None;
        }
        root.node().exact_written_call_key()?;
        Some(Self::word_call_identity(ty, root))
    }

    /// The selected call can contain an argument without an arithmetic type.
    /// Use its retained slots directly, preserving the result width and the
    /// order of its arguments. Readers keep their own exact producer.
    fn word_call_identity(ty: MachineIntegerType, root: &KernelTerm) -> Self {
        Self::intern_key(MachineIntegerKey::word_call(ty, root), || {
            MachineIntegerOperand::Selected {
                identity: None,
                producer: WrittenObservation::Root(root.clone()),
                root: OnceLock::new(),
                #[cfg(test)]
                word: OnceLock::new(),
            }
        })
    }

    pub(in crate::kernel) fn existing_int32_literal(root: &KernelTerm) -> Option<Option<Self>> {
        let ty = MachineIntegerType::Int32;
        if root.ty() != &KernelType::Program(ty.program_type())
            || !matches!(
                root.node(),
                KernelTermNode::MachineLiteral(KernelMachineLiteral::Word32(_))
            )
        {
            return None;
        }
        let key = MachineIntegerKey {
            ty,
            source: MachineIntegerSourceKey::shared(ty, root),
        };
        Some(Self::find_existing(&key))
    }

    fn find_existing(key: &MachineIntegerKey) -> Option<Self> {
        MACHINE_INTEGER_INTERNER
            .get()?
            .lock()
            .expect("machine Integer interner lock poisoned")
            .find(key, key.fingerprint())
    }

    fn intern_numeric(ty: MachineIntegerType, value: OldMachineTerm) -> Self {
        if let OldMachineTerm::RetainedLiteral(leaf) = &value {
            let root = leaf.root().with_machine_observation_type(ty);
            let shared = Self::from_shared(ty, root).expect("machine literal");
            let MachineIntegerOperand::Shared { native_source, .. } = &shared.0.operand else {
                unreachable!("literal observation")
            };
            retain_supplied_machine_word(native_source, ty, value);
            return shared;
        }
        if let OldMachineTerm::PureApplicationCount(application) = &value {
            return Self::count_observation(ty, application);
        }
        if let Some(call) = Self::click_call(ty, &value) {
            return call;
        }
        // A floating operation retained inside an opaque input is a slot.
        // It is never an operation at an integer format.
        if matches!(value, OldMachineTerm::FloatArithmetic(_)) {
            let root = KernelTerm::written_machine_operand(ty, &value);
            return Self::with_exact_slot(Self::opaque_identity(ty, root), value.into());
        }
        // Observe the complete syntax, including calls below operators.
        // Arithmetic admission is checked separately by the caller.
        let root = KernelTermImport::default().machine(ty, &value);
        if root.node().written_word_slots().is_some() {
            return Self::word_call_identity(ty, &root);
        }
        let shared = Self::observe_shared(ty, root).expect("machine observation");
        if let MachineIntegerOperand::Shared { native_source, .. } = &shared.0.operand {
            retain_supplied_machine_word(native_source, ty, value);
        }
        shared
    }

    /// Observe retained arithmetic without exporting prefixes. Opaque producer
    /// identities are mapped once to their existing numeric observation keys.
    pub(crate) fn observe_shared(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        let normalized = observation_identity::normalize(&term);
        let identity = Self::from_shared(ty, normalized.clone())?;
        if matches!(
            normalized.node(),
            KernelTermNode::MachineBinary { .. }
                | KernelTermNode::MachineUnary { .. }
                | KernelTermNode::MachineCast { .. }
        ) && !normalized.has_machine_reads()
            && !normalized.has_opaque_observation_boundary()
        {
            observation_identity::retain_arithmetic(&identity);
        }
        if term != normalized && matches!(term.node(), KernelTermNode::ApplicationCount(_)) {
            return Some(Self(Arc::new(SharedMachineIntegerNode {
                id: identity.id(),
                fingerprint: identity.0.fingerprint,
                ty,
                operand: MachineIntegerOperand::ExactShared {
                    producer: Self::from_shared(ty, term)?,
                    _identity: identity,
                },
                reading: OnceLock::new(),
            })));
        }
        Some(identity)
    }

    /// A call root, observed as an arithmetic operand, keeps its exact root
    /// under the call's normalized observation identity. The same call
    /// observed on its own (`to_integer(f(x))`) has that identity, so an
    /// operation over the call and the call alone share one Integer term.
    pub(crate) fn observe_call_root(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        let producer = Self::from_shared(ty, term.clone())?;
        let identity = Self::observe_shared(ty, term)?;
        if identity.id() == producer.id() {
            return Some(producer);
        }
        Some(Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty,
            operand: MachineIntegerOperand::ExactShared {
                producer,
                _identity: identity,
            },
            reading: OnceLock::new(),
        })))
    }

    /// A numeric word observes a read's cell and version, including when the
    /// read occurs inside arithmetic or a conditional. The exact read root
    /// is still available to producers such as a written address index.
    pub(crate) fn arithmetic_observation(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        if term.has_machine_reads()
            || (term.has_opaque_observation_boundary() && term.has_machine_control_terms())
        {
            Self::observe_shared(ty, term)
        } else {
            Self::from_shared(ty, term)
        }
    }

    /// [`Self::from_shared`] of `root`'s same-width reading at `ty`, without
    /// building that reading: the observation is keyed by `root`'s erased
    /// root, and builds the reading only when a consumer asks for its root.
    /// `None` when `root` is of another width or has no erased root; the
    /// caller then builds the reading as before.
    pub(crate) fn from_shared_same_width(
        ty: MachineIntegerType,
        root: &KernelTerm,
    ) -> Option<Self> {
        let KernelType::Program(program) = root.ty() else {
            return None;
        };
        let source = MachineIntegerType::from_program_type(*program)?;
        if source.format().width() != ty.format().width() || !root.is_shared_machine_operand() {
            return None;
        }
        let (source, erased) = MachineIntegerSourceKey::shared_with_root(ty, root);
        erased.as_ref()?;
        crate::instrumentation::record_deterministic_work(1);
        Some(Self::intern_key(MachineIntegerKey { ty, source }, || {
            MachineIntegerOperand::Shared {
                root: TypedRoot::new(root.clone(), erased),
                native_source: OnceLock::new(),
                structural: OnceLock::new(),
            }
        }))
    }

    /// [`Self::observe_shared`] of `root`'s same-width reading at `ty`, without
    /// building it. Normalization leaves a root without an opaque boundary
    /// unchanged, at either signedness, so this is `from_shared_same_width`.
    pub(crate) fn observe_shared_same_width(
        ty: MachineIntegerType,
        root: &KernelTerm,
    ) -> Option<Self> {
        if root.has_opaque_observation_boundary() {
            return None;
        }
        Self::from_shared_same_width(ty, root)
    }

    /// Retain exact operand identity, including producer and read metadata.
    /// A Click call root has its call's value identity: the application
    /// identity of its argument roots, built in one pass over the arguments.
    /// A root that spells the same call differently (another selected read
    /// of an equal argument) keeps its own root under that identity.
    fn click_call_root_identity(
        ty: MachineIntegerType,
        term: KernelTerm,
        application: Arc<PureApplicationIdentity>,
    ) -> Self {
        let (_, erased) = MachineIntegerSourceKey::shared_with_root(ty, &term);
        let mut stored = None;
        let identity = Self::intern_key(MachineIntegerKey::application(ty, application), || {
            stored = Some(());
            MachineIntegerOperand::Shared {
                root: TypedRoot::new(term.clone(), erased.clone()),
                native_source: OnceLock::new(),
                structural: OnceLock::new(),
            }
        });
        if stored.is_some() || identity.shared_operand() == Some(&term) {
            return identity;
        }
        let (source, erased) = MachineIntegerSourceKey::shared_with_root(ty, &term);
        let producer = Self::intern_key(MachineIntegerKey { ty, source }, || {
            MachineIntegerOperand::Shared {
                root: TypedRoot::new(term, erased),
                native_source: OnceLock::new(),
                structural: OnceLock::new(),
            }
        });
        Self(Arc::new(SharedMachineIntegerNode {
            id: identity.id(),
            fingerprint: identity.0.fingerprint,
            ty,
            operand: MachineIntegerOperand::ExactShared {
                producer,
                _identity: identity,
            },
            reading: OnceLock::new(),
        }))
    }

    /// Retain a bit pattern at the specified machine width without a written input.
    pub(in crate::kernel) fn literal(ty: MachineIntegerType, bits: u128) -> Self {
        Self::from_shared(ty, KernelTerm::machine_word(ty, bits)).expect("typed machine literal")
    }

    pub(crate) fn from_shared(ty: MachineIntegerType, term: KernelTerm) -> Option<Self> {
        if term.ty() != &KernelType::Program(ty.program_type()) || !term.is_shared_machine_operand()
        {
            return None;
        }
        // An address observation has the address's identity, whichever
        // producer built its root.
        if matches!(term.node(), KernelTermNode::IntegerAddress { .. }) {
            return Self::from_selected_address_root(ty, &term);
        }
        crate::instrumentation::record_deterministic_work(1);
        // A Click call root is keyed by its application, as `click_call`
        // keys it. An application identity does not distinguish binder
        // scopes, so a root naming a binder is keyed by the root itself.
        if !term.mentions_binder()
            && let Some(application) = term.call_application_identity()
        {
            let application = application.clone();
            return Some(Self::click_call_root_identity(ty, term, application));
        }
        let (source, erased) = MachineIntegerSourceKey::shared_with_root(ty, &term);
        Some(Self::intern_key(MachineIntegerKey { ty, source }, || {
            MachineIntegerOperand::Shared {
                root: TypedRoot::new(term, erased),
                native_source: OnceLock::new(),
                structural: OnceLock::new(),
            }
        }))
    }

    /// The observation of an opaque operand is a leaf. The root supplies
    /// its identity without asking the normalizer to expand that leaf again.
    fn opaque_identity(ty: MachineIntegerType, root: KernelTerm) -> Self {
        if root.node().written_word_slots().is_some() {
            return Self::word_call_identity(ty, &root);
        }
        Self::from_shared(ty, root).expect("typed machine leaf")
    }

    fn intern_key(key: MachineIntegerKey, operand: impl FnOnce() -> MachineIntegerOperand) -> Self {
        let fingerprint = key.fingerprint();
        MACHINE_INTEGER_INTERNER
            .get_or_init(|| Mutex::new(MachineIntegerInterner::default()))
            .lock()
            .expect("machine Integer interner lock poisoned")
            .intern(key, fingerprint, operand)
    }

    /// The address a numeric observation of `p as uint64` retains, as stored.
    pub(crate) fn observed_address(&self) -> Option<&SharedAddress> {
        match &self.0.operand {
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Address(address, _),
                ..
            } => Some(address),
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Root(root),
                ..
            } if let KernelTermNode::IntegerAddress { address, .. } = root.node() => Some(address),
            _ => None,
        }
    }

    /// The address this observation retains for a written `p as uint64`.
    pub(crate) fn written_address(&self) -> Option<Address> {
        match &self.0.operand {
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Address(address, _),
                ..
            } => address.export().ok(),
            MachineIntegerOperand::ExactWritten { .. } => {
                self.written_slot()?.written_address().cloned()
            }
            _ => None,
        }
    }

    pub(crate) fn captured_machine_application(&self) -> Option<&SharedPureApplication> {
        match &self.0.operand {
            MachineIntegerOperand::ExactShared { producer, .. } => {
                producer.captured_machine_application()
            }
            MachineIntegerOperand::Shared {
                root, structural, ..
            } => match structural.get() {
                Some(MachineWordSpelling::Application(producer)) => Some(producer),
                _ => root.get(self.ty()).captured_machine_application(),
            },
            _ => None,
        }
    }

    fn application_observation(
        ty: MachineIntegerType,
        producer: &SharedPureApplication,
    ) -> KernelTerm {
        // A Click call has one identity, its call root (`click_call`).
        KernelTermImport::click_call_root(ty, producer)
    }

    /// The supplied operand of a written observation. Selecting a numeric
    /// identity for it must not replace its stored producer.
    pub(in crate::kernel) fn written_slot(&self) -> Option<&WrittenWordSlot> {
        match &self.0.operand {
            MachineIntegerOperand::ExactWritten { root, .. } => root.node().written_word_slot(),
            MachineIntegerOperand::Selected { .. }
            | MachineIntegerOperand::Shared { .. }
            | MachineIntegerOperand::ExactShared { .. } => None,
        }
    }

    pub(super) fn written_call_slot(&self) -> Option<&WrittenWordSlot> {
        self.written_slot()
            .filter(|slot| matches!(slot, WrittenWordSlot::Call(_)))
    }

    pub(crate) fn written_call_parts(&self) -> Option<(&str, &[WrittenWordSlot])> {
        if let MachineIntegerOperand::Selected {
            producer: WrittenObservation::Root(root),
            ..
        } = &self.0.operand
        {
            return root.node().written_word_slots();
        }
        let WrittenWordSlot::Call(call) = self.written_call_slot()? else {
            return None;
        };
        Some(call.parts())
    }

    /// The retained library call this observation was written as, when its
    /// arguments mix retained forms ([`WrittenWordSlot::MixedCall`]).
    pub(crate) fn written_mixed_call(&self) -> Option<&super::kernel_term::WrittenMixedCall> {
        match self.written_slot()? {
            WrittenWordSlot::MixedCall(call) => Some(call),
            _ => None,
        }
    }

    pub(crate) fn match_scrutinee(&self) -> Option<&AlgebraicTerm> {
        match &self.0.operand {
            MachineIntegerOperand::ExactWritten { .. } => {
                Some(self.written_slot()?.match_scrutinee()?.old_form())
            }
            MachineIntegerOperand::Shared { root, .. } => {
                MachineOperandView::Shared(root.get(self.ty())).match_scrutinee()
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.match_scrutinee(),
            MachineIntegerOperand::Selected {
                identity: Some(identity),
                ..
            } => identity.match_scrutinee(),
            MachineIntegerOperand::Selected {
                producer: WrittenObservation::Root(root),
                ..
            } => MachineOperandView::Shared(root).match_scrutinee(),
            _ => None,
        }
    }

    /// The exact selected producer. A written call borrows the same slot
    /// across traversals without opening its arguments or constructing output.
    pub(crate) fn producer(&self) -> &KernelTerm {
        match &self.0.operand {
            MachineIntegerOperand::ExactWritten { root, .. } => root,
            MachineIntegerOperand::Selected { producer, root, .. } => {
                root.get_or_init(|| producer.root(self.ty()))
            }
            MachineIntegerOperand::Shared { root, .. } => root.get(self.ty()),
            MachineIntegerOperand::ExactShared { producer, .. } => producer.producer(),
        }
    }

    pub(in crate::kernel) fn identity_root(&self) -> Option<&KernelTerm> {
        match &self.0.operand {
            MachineIntegerOperand::ExactShared { _identity, .. } => _identity.shared_operand(),
            _ => self.shared_operand(),
        }
    }

    pub(crate) fn shared_operand(&self) -> Option<&KernelTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Selected { identity, .. } => {
                identity.as_ref().and_then(Self::shared_operand)
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.shared_operand(),
            MachineIntegerOperand::Shared { root, .. } => Some(root.get(self.ty())),
            MachineIntegerOperand::ExactWritten { .. } => None,
        }
    }
    #[cfg(test)]
    pub(crate) fn retained_written_operand(&self) -> Option<&OldMachineTerm> {
        match &self.0.operand {
            MachineIntegerOperand::Selected { word, .. } => word.get(),
            MachineIntegerOperand::ExactShared { producer, .. } => {
                producer.retained_written_operand()
            }
            MachineIntegerOperand::Shared {
                native_source,
                structural,
                ..
            } => match native_source.get() {
                Some(MachineIntegerNativeSource::Written(value)) => Some(value.written()),
                Some(MachineIntegerNativeSource::Structural) | None => {
                    structural.get().map(MachineWordSpelling::written)
                }
            },
            MachineIntegerOperand::ExactWritten { root, .. } => root.retained_machine_input(),
        }
    }

    /// Whether this observation, interned from a root of the other
    /// signedness, has built its typed reading.
    #[cfg(test)]
    pub(crate) fn built_same_width_reading(&self) -> bool {
        matches!(&self.0.operand, MachineIntegerOperand::Shared { root, .. } if root.typed.get().is_some())
    }

    #[cfg(test)]
    pub(crate) fn has_boxed_operand(&self) -> bool {
        if self.retained_written_operand().is_some() {
            return true;
        }
        // Do not prepare a selected operand or a same-width reading to
        // inspect its cache.
        match &self.0.operand {
            MachineIntegerOperand::Shared { root, .. } => {
                root.source.has_boxed_machine_output()
                    || root
                        .typed
                        .get()
                        .is_some_and(KernelTerm::has_boxed_machine_output)
            }
            MachineIntegerOperand::Selected { root, .. } => {
                root.get().is_some_and(KernelTerm::has_boxed_machine_output)
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.has_boxed_operand(),
            MachineIntegerOperand::ExactWritten { root, .. } => root.has_boxed_machine_output(),
        }
    }

    pub fn id(&self) -> u64 {
        self.0.id
    }
    /// The observation's stored content fingerprint.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0.fingerprint
    }
    pub fn ty(&self) -> MachineIntegerType {
        self.0.ty
    }
    /// A native spelling supplied during import, independent of whether a
    /// compatibility reader has since materialized the retained producer.
    /// A structural read can recover a declaration supplied alongside a
    /// numeric observation even if extra compatibility outputs were requested.
    fn supplied_root(&self) -> Option<&KernelTerm> {
        let root = match &self.0.operand {
            MachineIntegerOperand::Shared { native_source, .. } => match native_source.get()? {
                MachineIntegerNativeSource::Written(MachineWordSpelling::Supplied(input)) => input,
                _ => return None,
            },
            MachineIntegerOperand::ExactShared { producer, .. } => return producer.supplied_root(),
            _ => return None,
        };
        Some(match root.node().written_word_slot()? {
            WrittenWordSlot::Produced(operator) => operator.operand_root(),
            _ => root,
        })
    }

    /// The occurrence supplied by this argument. A selected read may have an
    /// arithmetic identity from another spelling of the same load.
    pub(crate) fn written_producer(&self) -> &KernelTerm {
        self.supplied_root().unwrap_or_else(|| self.producer())
    }

    /// Evidence order follows the supplied syntax when available. Computing
    /// another output for this observation cannot change the selected root.
    pub(in crate::kernel) fn evidence_operand(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(
            self.supplied_root()
                .unwrap_or_else(|| self.arithmetic_root()),
        )
    }

    #[cfg(test)]
    pub(crate) fn structural_value(&self) -> &OldMachineTerm {
        match &self.0.operand {
            MachineIntegerOperand::Selected { producer, word, .. } => {
                word.get_or_init(|| producer.word())
            }
            MachineIntegerOperand::ExactShared { producer, .. } => producer.structural_value(),
            MachineIntegerOperand::Shared {
                root, structural, ..
            } => structural
                .get_or_init(|| {
                    MachineWordSpelling::Output(
                        KernelTermExport::machine(root.get(self.ty()))
                            .expect("shared machine operand"),
                    )
                })
                .written(),
            MachineIntegerOperand::ExactWritten { root, .. } => root
                .retained_machine_input()
                .expect("written producer slot"),
        }
    }

    #[cfg(test)]
    pub(crate) fn value(&self) -> &OldMachineTerm {
        match &self.0.operand {
            MachineIntegerOperand::Selected { .. } => self.structural_value(),
            MachineIntegerOperand::ExactShared { producer, .. } => producer.value(),
            MachineIntegerOperand::Shared {
                root,
                native_source,
                structural,
            } => {
                match native_source.get_or_init(|| {
                    if structural.get().is_some() {
                        MachineIntegerNativeSource::Structural
                    } else {
                        MachineIntegerNativeSource::Written(MachineWordSpelling::Output(
                            KernelTermExport::machine(root.get(self.ty()))
                                .expect("shared machine operand"),
                        ))
                    }
                }) {
                    MachineIntegerNativeSource::Written(value) => value.written(),
                    MachineIntegerNativeSource::Structural => self.structural_value(),
                }
            }
            MachineIntegerOperand::ExactWritten { .. } => self.structural_value(),
        }
    }

    // Calls, addresses and opaque float operations have no integer conversion
    // reading. Only a typed numeric operand can supply a cast or a literal.
    fn conversion_operand(&self) -> Option<&KernelTerm> {
        if self.captured_machine_application().is_some() {
            return None;
        }
        self.shared_operand()
    }

    pub(crate) fn literal_conversion_value(&self) -> Option<MachineIntegerConstant> {
        let (destination, value) = MachineOperandView::Shared(self.conversion_operand()?)
            .checked_literal_integer_conversion()?;
        (destination == self.ty()).then_some(value)
    }

    /// The Integer term this observation equals by the value relations of
    /// conversions (rule W): `to_integer(widen(v))` is `to_integer(v)`, an
    /// observation of σ(x) at either 32-bit format is `x` read at that
    /// format, and a conversion into a type the observation's type contains
    /// is read at that type. `None` when no relation applies: the
    /// observation is its own reading. [`IntegerTerm::from_machine`] builds
    /// the observation as written; reasoning that identifies values (the
    /// Integer engines' atoms, certificate premise matching) reads it
    /// through this. Computed once per interned observation: a bounded walk
    /// through at most three conversions, one interning of the operand.
    /// The reading of a node the walk stopped at. The walk reads through
    /// every value relation, so the node's own reading is final unless it
    /// is a literal conversion, which reads as its constant. Settling that
    /// here keeps a reading final without writing the other node's cache,
    /// which must stay a function of that node alone: interned nodes outlive
    /// a session, and either node may be read first.
    fn settled_reading(read: SharedMachineIntegerTerm) -> IntegerTerm {
        match read.literal_conversion_value() {
            Some(value) => IntegerTerm::constant(value.to_integer()),
            None => IntegerTerm::Machine(read),
        }
    }

    pub fn value_reading(&self) -> Option<&IntegerTerm> {
        let root = self.conversion_operand()?;
        // Reading work is session-local even when the interned observation's
        // OnceLock survives an earlier verification. Warm global nodes must
        // not change the work charged for otherwise identical input.
        let reading = if matches!(
            root.node(),
            KernelTermNode::MachineCast { .. } | KernelTermNode::MachineLiteral(_)
        ) {
            machine_view::shared_value_reading(self.ty(), root)
        } else {
            Some((self.ty(), root.clone()))
        };
        self.0
            .reading
            .get_or_init(|| {
                if let Some(value) = self.literal_conversion_value() {
                    return Some(IntegerTerm::constant(value.to_integer()));
                }
                let (ty, read) = reading?;
                if let KernelTermNode::MachineLiteral(value) = read.node() {
                    return Some(IntegerTerm::constant(value.constant_at(ty)?.to_integer()));
                }
                if ty == self.ty() && read.id() == root.id() {
                    return None;
                }
                if let KernelTermNode::MachineObservationInput { observation, .. } = read.node()
                    && let Some(application) = observation.captured_machine_application()
                {
                    let read = Self::application_observation(ty, application);
                    return Some(IntegerTerm::Machine(Self::from_shared(ty, read)?));
                }
                let read = SharedMachineIntegerTerm::from_shared(
                    ty,
                    read.with_machine_observation_type(ty),
                )?;
                Some(Self::settled_reading(read))
            })
            .as_ref()
    }
}

#[derive(Debug, Eq, PartialEq, Hash)]
struct MachineIntegerKey {
    ty: MachineIntegerType,
    source: MachineIntegerSourceKey,
}

/// Equality is exact, arena and term id included. Hashing omits the arena
/// token and writes a shared term's content fingerprint in place of its id:
/// both are allocation counters that depend on what the process ran before,
/// and the hash is the observation's stored fingerprint.
#[derive(Clone, Debug, Eq, PartialEq)]
enum MachineIntegerSourceKey {
    // The shared operand's term id and content fingerprint. The key does not
    // retain the term: a dead entry must not keep the term, or readings cached
    // on it, alive for a later verification run. Term ids are never reused.
    Shared {
        id: u64,
        fingerprint: u64,
    },
    // A root that is not a conditional, match or address, by its erased
    // root's id: every same-width reading of the root has this key. The
    // fingerprint is the typed reading's, so hashes match a typed twin's.
    Erased {
        id: u64,
        fingerprint: u64,
    },
    Address {
        arena: u32,
        value: AddressKey,
    },
    // A shared call with unsized slots is keyed by its ordered argument
    // identities. A slot's read point stays on the producer.
    WordCall {
        arena: u32,
        value: ScalarStorageKey,
    },
    Application {
        arena: u32,
        application: Arc<PureApplicationIdentity>,
    },
}
impl Hash for MachineIntegerSourceKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        // An erased key hashes as the typed twin's `Shared` key would.
        match self {
            Self::Erased { .. } => std::mem::discriminant(&Self::Shared {
                id: 0,
                fingerprint: 0,
            })
            .hash(state),
            _ => std::mem::discriminant(self).hash(state),
        }
        match self {
            Self::Shared { fingerprint, .. } | Self::Erased { fingerprint, .. } => {
                fingerprint.hash(state)
            }
            Self::Address { value, .. } => value.hash(state),
            Self::WordCall { value, .. } => value.hash(state),
            Self::Application { application, .. } => application.hash(state),
        }
    }
}

impl MachineIntegerSourceKey {
    /// The key of a shared root observed at `ty`: its erased root when it has
    /// one, so a same-width reading built or not shares it.
    fn shared(ty: MachineIntegerType, term: &KernelTerm) -> Self {
        Self::shared_with_root(ty, term).0
    }

    /// [`Self::shared`], with the erased root its key names: an observation
    /// interned under the key holds it.
    fn shared_with_root(
        ty: MachineIntegerType,
        term: &KernelTerm,
    ) -> (Self, Option<crate::kernel::ErasedRoot>) {
        match term.erased_root() {
            Some(erased) => (
                Self::Erased {
                    id: erased.id(),
                    fingerprint: term.fingerprint_at(ty),
                },
                Some(erased),
            ),
            None => (
                Self::Shared {
                    id: term.id(),
                    fingerprint: term.fingerprint(),
                },
                None,
            ),
        }
    }
}

impl MachineIntegerKey {
    fn fingerprint(&self) -> u64 {
        let mut hasher = crate::id_hash::FingerprintHasher::default();
        self.hash(&mut hasher);
        hasher.finish()
    }

    fn word_call(ty: MachineIntegerType, root: &KernelTerm) -> Self {
        debug_assert_eq!(root.ty(), &KernelType::Program(ty.program_type()));
        debug_assert!(root.node().written_word_slots().is_some());
        Self {
            ty,
            source: MachineIntegerSourceKey::WordCall {
                arena: super::memory_arena_token(),
                value: root.scalar_storage_key(),
            },
        }
    }

    fn address(ty: MachineIntegerType, address: &SharedAddress) -> Self {
        Self {
            ty,
            source: MachineIntegerSourceKey::Address {
                arena: super::memory_arena_token(),
                value: AddressKey::shared(address),
            },
        }
    }

    fn application(ty: MachineIntegerType, application: Arc<PureApplicationIdentity>) -> Self {
        Self {
            ty,
            source: MachineIntegerSourceKey::Application {
                arena: super::memory_arena_token(),
                application,
            },
        }
    }
}

#[derive(Default)]
struct MachineIntegerInterner {
    next_id: u64,
    values: crate::id_hash::U64Map<Vec<(MachineIntegerKey, Weak<SharedMachineIntegerNode>)>>,
    cleanup_queue: VecDeque<(u64, usize)>,
}

static MACHINE_INTEGER_INTERNER: OnceLock<Mutex<MachineIntegerInterner>> = OnceLock::new();

impl MachineIntegerInterner {
    fn find(&self, key: &MachineIntegerKey, fingerprint: u64) -> Option<SharedMachineIntegerTerm> {
        self.values
            .get(&fingerprint)?
            .iter()
            .find_map(|(candidate, node)| {
                (candidate == key)
                    .then(|| node.upgrade().map(SharedMachineIntegerTerm))
                    .flatten()
            })
    }

    fn intern(
        &mut self,
        key: MachineIntegerKey,
        fingerprint: u64,
        operand: impl FnOnce() -> MachineIntegerOperand,
    ) -> SharedMachineIntegerTerm {
        for _ in 0..8 {
            let Some((fingerprint, pointer)) = self.cleanup_queue.pop_front() else {
                break;
            };
            if let Some(bucket) = self.values.get_mut(&fingerprint) {
                if bucket
                    .iter()
                    .any(|(_, node)| node.as_ptr() as usize == pointer && node.strong_count() != 0)
                {
                    self.cleanup_queue.push_back((fingerprint, pointer));
                }
                bucket.retain(|(_, node)| {
                    node.as_ptr() as usize != pointer || node.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.values.remove(&fingerprint);
                }
            }
        }
        if let Some(bucket) = self.values.get(&fingerprint) {
            for (candidate, node) in bucket {
                if candidate == &key
                    && let Some(node) = node.upgrade()
                {
                    return SharedMachineIntegerTerm(node);
                }
            }
        }
        let id = self.next_id;
        self.next_id = self
            .next_id
            .checked_add(1)
            .expect("machine Integer identity exhausted");
        let operand = operand();
        let node = Arc::new(SharedMachineIntegerNode {
            id,
            fingerprint,
            ty: key.ty,
            operand,
            reading: OnceLock::new(),
        });
        self.values
            .entry(fingerprint)
            .or_default()
            .push((key, Arc::downgrade(&node)));
        self.cleanup_queue
            .push_back((fingerprint, Arc::as_ptr(&node) as usize));
        SharedMachineIntegerTerm(node)
    }
}

/// An immutable Integer node.  Children are interned by shallow identity, so
/// cloning a shared child never clones its transitive DAG.
pub struct SharedIntegerTerm(KernelTerm);

impl SharedIntegerTerm {
    pub(in crate::kernel) fn from_root(root: KernelTerm) -> Self {
        debug_assert_eq!(root.ty(), &KernelType::Integer);
        Self(root)
    }

    pub(crate) fn root(&self) -> &KernelTerm {
        &self.0
    }

    pub(crate) fn mathematical_root(&self) -> Option<&KernelTerm> {
        self.0.is_mathematical_integer().then_some(&self.0)
    }

    #[cfg(test)]
    pub(crate) fn downgrade(&self) -> super::kernel_term::WeakKernelTerm {
        self.0.downgrade()
    }

    pub(crate) fn is_literal_arithmetic(&self) -> bool {
        self.0.is_literal_integer_arithmetic()
    }

    /// The value reading of this term's machine observation (rule W), when
    /// it reads as something other than itself: the observation's own
    /// memoized [`SharedMachineIntegerTerm::value_reading`]. The Integer's
    /// compatibility output is not built.
    pub(crate) fn observation_value_reading(&self) -> Option<SharedIntegerTerm> {
        self.0
            .exact_shared_integer_observation()?
            .value_reading()
            .cloned()
            .map(Into::into)
    }

    /// This term as a stored rewrite input, as its native form would store:
    /// a mathematical root is stored as itself. Any other root still crosses
    /// the native boundary here until the stored form admits it directly.
    pub(crate) fn to_stored(&self) -> StoredIntegerTerm {
        match self.mathematical_root() {
            Some(root) => StoredIntegerTerm::from_root(root.clone()).expect("Integer root"),
            None => StoredIntegerTerm::from(self.as_ref().clone()),
        }
    }

    /// The variable this term is, read from its root.
    pub(crate) fn as_variable(&self) -> Option<Variable> {
        match self.0.node() {
            KernelTermNode::Variable(variable) => Some(*variable),
            _ => None,
        }
    }

    /// The constant this term is, read from its root.
    pub(crate) fn as_constant(&self) -> Option<&BigInt> {
        match self.0.node() {
            KernelTermNode::IntegerLiteral(value) => Some(value),
            _ => None,
        }
    }

    pub(super) fn mathematical_id(root: &KernelTerm) -> u64 {
        (1 << 63) | root.id()
    }

    pub(crate) fn id(&self) -> u64 {
        self.0
            .retained_integer_exact_id()
            .expect("Integer identity")
    }

    /// The content fingerprint stored with [`Self::id`]'s identity.
    pub(crate) fn fingerprint(&self) -> u64 {
        self.0
            .retained_integer_fingerprint()
            .expect("Integer identity")
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn as_ref(&self) -> &IntegerTerm {
        self.0.integer_native_compat().expect("Integer operand")
    }

    /// Read arithmetic through its observations' value relations (rule W).
    /// The retained reading is memoized on each node of the selected DAG.
    pub(crate) fn read_through(&self) -> SharedIntegerTerm {
        self.read_through_ref().clone()
    }

    pub(crate) fn read_through_ref(&self) -> &SharedIntegerTerm {
        if self.0.is_mathematical_integer() {
            return self;
        }
        if self.0.integer_reading().get().is_none() {
            self.compute_read_through();
        }
        self.0
            .integer_reading()
            .get()
            .and_then(Option::as_ref)
            .unwrap_or(self)
    }

    fn compute_read_through(&self) {
        let mut pending = vec![(&self.0, false)];
        while let Some((root, expanded)) = pending.pop() {
            if root.is_mathematical_integer() || root.integer_reading().get().is_some() {
                continue;
            }
            let reading = match root.node() {
                // Rule W relates values through conversions. A retained
                // read already names its value at the written format.
                KernelTermNode::MachineObservation { operand, .. }
                    if matches!(operand.node(), KernelTermNode::MemoryLoad { .. }) =>
                {
                    None
                }
                KernelTermNode::MachineObservation { .. } => root
                    .exact_shared_integer_observation()
                    .and_then(|observation| observation.value_reading().cloned())
                    .map(Self::intern),
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments,
                } => {
                    if !expanded {
                        pending.push((root, true));
                        pending.extend(arguments.iter().rev().map(|child| (child, false)));
                        continue;
                    }
                    let children: Vec<_> = arguments
                        .iter()
                        .map(|child| {
                            child
                                .integer_reading()
                                .get()
                                .and_then(Option::as_ref)
                                .map_or(child, SharedIntegerTerm::root)
                                .clone()
                        })
                        .collect();
                    (children != *arguments).then(|| {
                        Self::from_root(KernelTerm::intern_native_integer(
                            KernelTermNode::IntegerOperation {
                                operator: *operator,
                                arguments: children,
                            },
                        ))
                    })
                }
                _ => None,
            };
            if let Some(reading) = &reading {
                if reading.root() == root {
                    let _ = root.integer_reading().set(None);
                    continue;
                }
                let _ = reading.root().integer_reading().set(None);
            }
            let _ = root.integer_reading().set(reading);
        }
    }

    pub(crate) fn intern(term: IntegerTerm) -> Self {
        if let Some(root) = term.mathematical_root() {
            return Self::from_root(root);
        }
        let root = KernelTermImport::default().integer_input(&term);
        root.remember_integer_identity(&term);
        let shared = Self::from_root(root);
        // Native callers introduce a node before they publish its identity or
        // rule-W reading as a fact. Preserve lookup-only identity and reading.
        let _ = shared.read_through_ref().id();
        shared
    }
}

impl From<IntegerTerm> for SharedIntegerTerm {
    fn from(term: IntegerTerm) -> Self {
        Self::intern(term)
    }
}

// TODO((B) SharedIntegerTerm Deref removal): callers move to root-node
// readers file group by file group; the impl is deleted after the last one.
impl std::ops::Deref for SharedIntegerTerm {
    type Target = IntegerTerm;

    #[cfg_attr(feature = "omt-census", track_caller)]
    fn deref(&self) -> &Self::Target {
        self.as_ref()
    }
}

impl Clone for SharedIntegerTerm {
    fn clone(&self) -> Self {
        Self(self.0.clone())
    }
}

impl PartialEq for SharedIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.id() == other.id()
    }
}

impl Eq for SharedIntegerTerm {}

impl Hash for SharedIntegerTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id().hash(state);
    }
}

impl PartialOrd for SharedIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SharedIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.id().cmp(&other.id())
    }
}

impl fmt::Debug for SharedIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("SharedIntegerTerm")
            .field("id", &self.id())
            .finish()
    }
}

/// The payload of a specification Integer term: a shared root that compares,
/// orders and hashes by its shallow key, as the native [`IntegerTerm`] it
/// replaces did. Root identity alone is not stable once a root is dropped and
/// the same term is built again, and definition fingerprints rely on it.
#[derive(Clone)]
pub struct SpecIntegerTerm(SharedIntegerTerm);

impl SpecIntegerTerm {
    fn key(&self) -> IntegerShallowKey {
        self.0.root().integer_exact_key().expect("Integer key")
    }

    pub(crate) fn shared(&self) -> &SharedIntegerTerm {
        &self.0
    }

    pub(crate) fn into_shared(self) -> SharedIntegerTerm {
        self.0
    }
}

impl From<SharedIntegerTerm> for SpecIntegerTerm {
    fn from(term: SharedIntegerTerm) -> Self {
        Self(term)
    }
}

impl From<IntegerTerm> for SpecIntegerTerm {
    fn from(term: IntegerTerm) -> Self {
        Self(term.into())
    }
}

impl std::ops::Deref for SpecIntegerTerm {
    type Target = SharedIntegerTerm;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl PartialEq for SpecIntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}

impl Eq for SpecIntegerTerm {}

impl Hash for SpecIntegerTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl PartialOrd for SpecIntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for SpecIntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.key().cmp(&other.key())
    }
}

impl fmt::Debug for SpecIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.0.as_ref(), formatter)
    }
}

impl PartialEq for IntegerTerm {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == std::cmp::Ordering::Equal
    }
}

impl Eq for IntegerTerm {}

impl Hash for IntegerTerm {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.shallow_key().hash(state);
    }
}

impl PartialOrd for IntegerTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntegerTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.shallow_key().cmp(&other.shallow_key())
    }
}

impl fmt::Debug for IntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Constant(value) => formatter.debug_tuple("Constant").field(value).finish(),
            Self::Variable(variable) => formatter.debug_tuple("Variable").field(variable).finish(),
            Self::Machine(value) => formatter.debug_tuple("Machine").field(&value.id()).finish(),
            Self::Negate(value) => formatter.debug_tuple("Negate").field(&value.id()).finish(),
            Self::Add(left, right) => formatter
                .debug_tuple("Add")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::Subtract(left, right) => formatter
                .debug_tuple("Subtract")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::Multiply(left, right) => formatter
                .debug_tuple("Multiply")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::TruncatingQuotient(left, right) => formatter
                .debug_tuple("TruncatingQuotient")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::TruncatingRemainder(left, right) => formatter
                .debug_tuple("TruncatingRemainder")
                .field(&left.id())
                .field(&right.id())
                .finish(),
            Self::PureFunctionApplication(application) => formatter
                .debug_struct("PureFunctionApplication")
                .field("id", &application.id())
                .finish(),
            Self::AlgebraicMatch { scrutinee, arms } => formatter
                .debug_struct("AlgebraicMatch")
                .field("scrutinee", scrutinee)
                .field("arms", arms)
                .finish(),
            Self::If {
                condition,
                then_term,
                else_term,
            } => formatter
                .debug_struct("If")
                .field("condition", condition)
                .field("then_term", &then_term.id())
                .field("else_term", &else_term.id())
                .finish(),
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => formatter
                .debug_struct("RangeFold")
                .field("index", index)
                .field("initial", &initial.id())
                .field("accumulator", accumulator)
                .field("item", item)
                .field("body", &body.id())
                .finish(),
        }
    }
}

impl fmt::Display for SharedIntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut seen = std::collections::BTreeSet::new();
        fmt_integer_shared(self, formatter, &mut seen)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) enum IntegerShallowKey {
    Constant(BigInt),
    Variable(Variable),
    Machine(u64),
    Negate(u64),
    Add(u64, u64),
    Subtract(u64, u64),
    Multiply(u64, u64),
    TruncatingQuotient(u64, u64),
    TruncatingRemainder(u64, u64),
    PureFunctionApplication(u64),
    AlgebraicMatch {
        scrutinee: Box<AlgebraicTerm>,
        arms: Vec<AlgebraicIntegerMatchArm>,
    },
    If(crate::kernel::StoredConditionTerm, u64, u64),
    RangeFold(IntegerRangeIdentity, u64, Variable, Variable, u64),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(super) enum IntegerRangeIdentity {
    Int32(u64, u64),
    UInt64(u64, u64),
    Integer(u64, u64),
}

impl IntegerShallowKey {
    /// A content fingerprint: the key's shape and non-identity payload, with
    /// `slots` the stored fingerprints of its identity children in order.
    pub(super) fn content_fingerprint(&self, slots: &[u64]) -> u64 {
        let mut hasher = crate::id_hash::FingerprintHasher::default();
        std::mem::discriminant(self).hash(&mut hasher);
        match self {
            Self::Constant(value) => value.hash(&mut hasher),
            Self::Variable(variable) => variable.hash(&mut hasher),
            Self::AlgebraicMatch { scrutinee, arms } => {
                scrutinee.hash(&mut hasher);
                for arm in arms {
                    arm.variant.hash(&mut hasher);
                }
            }
            Self::If(condition, ..) => condition.root_fingerprint().hash(&mut hasher),
            Self::RangeFold(index, _, accumulator, item, _) => {
                std::mem::discriminant(index).hash(&mut hasher);
                accumulator.hash(&mut hasher);
                item.hash(&mut hasher);
            }
            _ => {}
        }
        slots.hash(&mut hasher);
        hasher.finish()
    }

    pub(super) fn operation(
        operator: KernelIntegerOperator,
        left: u64,
        right: Option<u64>,
    ) -> Self {
        use KernelIntegerOperator as Op;
        match operator {
            Op::Negate => Self::Negate(left),
            Op::Add => Self::Add(left, right.unwrap()),
            Op::Subtract => Self::Subtract(left, right.unwrap()),
            Op::Multiply => Self::Multiply(left, right.unwrap()),
            Op::TruncatingQuotient => Self::TruncatingQuotient(left, right.unwrap()),
            Op::TruncatingRemainder => Self::TruncatingRemainder(left, right.unwrap()),
        }
    }

    pub(super) fn mathematical(root: &KernelTerm) -> Self {
        let id = SharedIntegerTerm::mathematical_id;
        match root.node() {
            KernelTermNode::IntegerLiteral(value) => Self::Constant(value.clone()),
            KernelTermNode::Variable(variable) => Self::Variable(*variable),
            KernelTermNode::IntegerOperation {
                operator,
                arguments,
            } => Self::operation(*operator, id(&arguments[0]), arguments.get(1).map(id)),
            KernelTermNode::Fold(fold) => {
                let [start, end, initial, body] = &fold.arguments;
                Self::RangeFold(
                    IntegerRangeIdentity::Integer(id(start), id(end)),
                    id(initial),
                    fold.accumulator,
                    fold.item,
                    id(body),
                )
            }
            _ => unreachable!("mathematical Integer key"),
        }
    }
}

impl IntegerTerm {
    /// This term read through its root observation's value relations
    /// (rule W, [`SharedMachineIntegerTerm::value_reading`]): the reading of
    /// a machine observation that has one, and the term itself otherwise.
    /// O(1) after the observation's first reading.
    pub fn value_read(&self) -> &IntegerTerm {
        match self {
            Self::Machine(machine) => machine.value_reading().unwrap_or(self),
            _ => self,
        }
    }

    /// The Integer observation of a machine operand at `ty`: a literal is its
    /// value, and any other operand its observation
    /// ([`MachineOperandView::observe`]).
    #[track_caller]
    pub(crate) fn from_machine(
        ty: MachineIntegerType,
        value: crate::kernel::MachineOperandView<'_>,
    ) -> Option<Self> {
        value.observe(ty)
    }

    pub(crate) fn is_mathematical(&self) -> bool {
        let retained = |value: &SharedIntegerTerm| value.mathematical_root().is_some();
        match self {
            Self::Constant(_) | Self::Variable(_) => true,
            Self::Negate(value) => retained(value),
            crate::kernel::binary_integer_term!(left, right) => retained(left) && retained(right),
            Self::RangeFold {
                index: IntegerRangeFoldIndex::Integer { start, end },
                initial,
                body,
                ..
            } => [start, end, initial, body].into_iter().all(retained),
            _ => false,
        }
    }

    pub(super) fn mathematical_root(&self) -> Option<KernelTerm> {
        use KernelIntegerOperator as Op;
        let operation = |operator, left: &SharedIntegerTerm, right: &SharedIntegerTerm| {
            Some(KernelTerm::intern_native_integer(
                KernelTermNode::IntegerOperation {
                    operator,
                    arguments: vec![
                        left.mathematical_root()?.clone(),
                        right.mathematical_root()?.clone(),
                    ],
                },
            ))
        };
        let root = match self {
            Self::Constant(value) => KernelTermNode::IntegerLiteral(value.clone()),
            Self::Variable(variable) => KernelTermNode::Variable(*variable),
            Self::Negate(value) => KernelTermNode::IntegerOperation {
                operator: Op::Negate,
                arguments: vec![value.mathematical_root()?.clone()],
            },
            Self::Add(left, right) => return operation(Op::Add, left, right),
            Self::Subtract(left, right) => return operation(Op::Subtract, left, right),
            Self::Multiply(left, right) => return operation(Op::Multiply, left, right),
            Self::TruncatingQuotient(left, right) => {
                return operation(Op::TruncatingQuotient, left, right);
            }
            Self::TruncatingRemainder(left, right) => {
                return operation(Op::TruncatingRemainder, left, right);
            }
            Self::RangeFold {
                index: IntegerRangeFoldIndex::Integer { start, end },
                initial,
                accumulator,
                item,
                body,
            } => KernelTermNode::Fold(KernelFold {
                index: KernelFoldIndex::Integer,
                accumulator: *accumulator,
                item: *item,
                arguments: [
                    start.mathematical_root()?.clone(),
                    end.mathematical_root()?.clone(),
                    initial.mathematical_root()?.clone(),
                    body.mathematical_root()?.clone(),
                ],
                names: FoldBinderNames::default(),
            }),
            _ => return None,
        };
        Some(KernelTerm::intern_native_integer(root))
    }

    /// The stored fingerprints of [`Self::shallow_key`]'s identity children.
    pub(super) fn slot_fingerprints(&self) -> Vec<u64> {
        match self {
            Self::Constant(_) | Self::Variable(_) => Vec::new(),
            Self::Machine(value) => vec![value.fingerprint()],
            Self::Negate(value) => vec![value.fingerprint()],
            Self::Add(left, right)
            | Self::Subtract(left, right)
            | Self::Multiply(left, right)
            | Self::TruncatingQuotient(left, right)
            | Self::TruncatingRemainder(left, right) => {
                vec![left.fingerprint(), right.fingerprint()]
            }
            Self::PureFunctionApplication(application) => vec![application.fingerprint()],
            Self::AlgebraicMatch { arms, .. } => {
                arms.iter().map(|arm| arm.body.fingerprint()).collect()
            }
            Self::If {
                then_term,
                else_term,
                ..
            } => vec![then_term.fingerprint(), else_term.fingerprint()],
            Self::RangeFold {
                index,
                initial,
                body,
                ..
            } => {
                let (start, end) = match index {
                    IntegerRangeFoldIndex::Int32 { start, end }
                    | IntegerRangeFoldIndex::UInt64 { start, end } => {
                        (start.fingerprint(), end.fingerprint())
                    }
                    IntegerRangeFoldIndex::Integer { start, end } => {
                        (start.fingerprint(), end.fingerprint())
                    }
                };
                vec![start, end, initial.fingerprint(), body.fingerprint()]
            }
        }
    }

    pub(super) fn shallow_key(&self) -> IntegerShallowKey {
        match self {
            Self::Constant(value) => IntegerShallowKey::Constant(value.clone()),
            Self::Variable(variable) => IntegerShallowKey::Variable(*variable),
            Self::Machine(value) => IntegerShallowKey::Machine(value.id()),
            Self::Negate(value) => IntegerShallowKey::Negate(value.id()),
            Self::Add(left, right) => IntegerShallowKey::Add(left.id(), right.id()),
            Self::Subtract(left, right) => IntegerShallowKey::Subtract(left.id(), right.id()),
            Self::Multiply(left, right) => IntegerShallowKey::Multiply(left.id(), right.id()),
            Self::TruncatingQuotient(left, right) => {
                IntegerShallowKey::TruncatingQuotient(left.id(), right.id())
            }
            Self::TruncatingRemainder(left, right) => {
                IntegerShallowKey::TruncatingRemainder(left.id(), right.id())
            }
            Self::PureFunctionApplication(application) => {
                IntegerShallowKey::PureFunctionApplication(application.id())
            }
            Self::AlgebraicMatch { scrutinee, arms } => IntegerShallowKey::AlgebraicMatch {
                scrutinee: scrutinee.clone(),
                arms: arms.clone(),
            },
            Self::If {
                condition,
                then_term,
                else_term,
            } => IntegerShallowKey::If(condition.clone(), then_term.id(), else_term.id()),
            Self::RangeFold {
                index,
                initial,
                accumulator,
                item,
                body,
            } => IntegerShallowKey::RangeFold(
                match index {
                    IntegerRangeFoldIndex::Int32 { start, end } => {
                        IntegerRangeIdentity::Int32(start.id(), end.id())
                    }
                    IntegerRangeFoldIndex::UInt64 { start, end } => {
                        IntegerRangeIdentity::UInt64(start.id(), end.id())
                    }
                    IntegerRangeFoldIndex::Integer { start, end } => {
                        IntegerRangeIdentity::Integer(start.id(), end.id())
                    }
                },
                initial.id(),
                *accumulator,
                *item,
                body.id(),
            ),
        }
    }
}

/// Exact identity shared by a native node and retained syntax. The optional
/// observation keeps its ID live even when the native node goes away.
pub(super) struct IntegerIdentity {
    pub(super) id: u64,
    /// A content fingerprint over the key's children's stored fingerprints,
    /// fixed by the first interning. Never an id.
    pub(super) fingerprint: u64,
    pub(super) key: IntegerShallowKey,
    pub(super) observation: Option<SharedMachineIntegerTerm>,
}

impl IntegerIdentity {
    pub(super) fn retained(
        key: IntegerShallowKey,
        content: u64,
        observation: Option<SharedMachineIntegerTerm>,
    ) -> Arc<Self> {
        let fingerprint = integer_key_fingerprint(&key);
        integer_interner()
            .lock()
            .expect("Integer interner lock poisoned")
            .intern_identity(key, observation, fingerprint, content)
    }
}

#[derive(Default)]
struct IntegerInterner {
    next_id: u64,
    identities: crate::id_hash::U64Map<Vec<Weak<IntegerIdentity>>>,
    cleanup_queue: VecDeque<(u64, usize)>,
}

static INTEGER_INTERNER: OnceLock<Mutex<IntegerInterner>> = OnceLock::new();

fn integer_interner() -> &'static Mutex<IntegerInterner> {
    INTEGER_INTERNER.get_or_init(Default::default)
}

impl IntegerInterner {
    fn intern_identity(
        &mut self,
        key: IntegerShallowKey,
        observation: Option<SharedMachineIntegerTerm>,
        fingerprint: u64,
        content: u64,
    ) -> Arc<IntegerIdentity> {
        for _ in 0..8 {
            let Some((fingerprint, pointer)) = self.cleanup_queue.pop_front() else {
                break;
            };
            if let Some(bucket) = self.identities.get_mut(&fingerprint) {
                if bucket
                    .iter()
                    .any(|entry| entry.as_ptr() as usize == pointer && entry.strong_count() != 0)
                {
                    self.cleanup_queue.push_back((fingerprint, pointer));
                }
                bucket.retain(|entry| {
                    entry.as_ptr() as usize != pointer || entry.strong_count() != 0
                });
                if bucket.is_empty() {
                    self.identities.remove(&fingerprint);
                }
            }
        }
        let bucket = self.identities.entry(fingerprint).or_default();
        if let Some(identity) = bucket
            .iter()
            .filter_map(Weak::upgrade)
            .find(|entry| entry.key == key)
        {
            return identity;
        }
        let id = self.next_id;
        self.next_id = id
            .checked_add(1)
            .filter(|id| *id < (1 << 63))
            .expect("native Integer node identity exhausted");
        let identity = Arc::new(IntegerIdentity {
            id,
            fingerprint: content,
            key,
            observation,
        });
        bucket.push(Arc::downgrade(&identity));
        self.cleanup_queue
            .push_back((fingerprint, Arc::as_ptr(&identity) as usize));
        identity
    }
}

fn integer_key_fingerprint(key: &IntegerShallowKey) -> u64 {
    let mut hasher = crate::id_hash::FingerprintHasher::default();
    key.hash(&mut hasher);
    hasher.finish()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub enum IntegerComparisonOperator {
    LessThan,
    LessEqual,
    GreaterThan,
    GreaterEqual,
    Equal,
    NotEqual,
}

impl IntegerComparisonOperator {
    fn compare_literals(self, left: &BigInt, right: &BigInt) -> bool {
        charge_binary_bits(left, right);
        self.accepts_order(left.cmp(right))
    }

    pub(in crate::kernel) fn accepts_order(self, order: std::cmp::Ordering) -> bool {
        match self {
            Self::LessThan => order.is_lt(),
            Self::LessEqual => order.is_le(),
            Self::GreaterThan => order.is_gt(),
            Self::GreaterEqual => order.is_ge(),
            Self::Equal => order.is_eq(),
            Self::NotEqual => !order.is_eq(),
        }
    }
}

impl IntegerTerm {
    pub fn var(variable: Variable) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        Self::Variable(variable)
    }

    pub fn constant(value: BigInt) -> Self {
        charge_integer_bits(&value);
        Self::Constant(value)
    }

    pub fn constant_i64(value: i64) -> Self {
        Self::Constant(BigInt::from(value))
    }

    pub fn parse_constant(value: &str) -> Option<Self> {
        BigInt::from_str(value).ok().map(Self::constant)
    }

    pub fn range_fold(
        index: IntegerRangeFoldIndex,
        initial: Self,
        accumulator: Variable,
        item: Variable,
        body: Self,
    ) -> Self {
        // This native API returns one shallow root reading; its children retain
        // common handles. Common producers retain KernelFold directly.
        // TODO(M5): remove once its callers use `range_fold_shared`.
        Self::range_fold_shared(
            index,
            SharedIntegerTerm::intern(initial),
            accumulator,
            item,
            SharedIntegerTerm::intern(body),
        )
        .as_ref()
        .clone()
    }

    /// [`IntegerTerm::range_fold`] over shared children, returning the fold's
    /// shared root without reading its native form.
    pub(crate) fn range_fold_shared(
        index: IntegerRangeFoldIndex,
        initial: SharedIntegerTerm,
        accumulator: Variable,
        item: Variable,
        body: SharedIntegerTerm,
    ) -> SharedIntegerTerm {
        let native = Self::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        };
        let fold = KernelFold::import_integer(&mut KernelTermImport::default(), &native)
            .expect("Integer fold producer");
        KernelTermExport::default()
            .integer(&fold.into_term())
            .expect("Integer fold result reading")
    }

    /// Apply the checked empty-range or one-element fold law when both
    /// endpoints are concrete. Symbolic and reversed ranges remain opaque;
    /// this helper never enumerates a range.
    #[cfg(test)]
    pub(crate) fn range_fold_empty_or_step(
        index: &IntegerRangeFoldIndex,
        initial: &Self,
        accumulator: Variable,
        item: Variable,
        body: &Self,
    ) -> Result<Option<Self>, crate::kernel::reasoning::IntegerPureSubstitutionError> {
        if matches!(index, IntegerRangeFoldIndex::Integer { .. }) && accumulator == item {
            return Err(crate::kernel::reasoning::IntegerPureSubstitutionError::UnsupportedCarrier);
        }
        let (start, end) = match index {
            IntegerRangeFoldIndex::Int32 { start, end } => {
                let literal = |endpoint: &SharedIntegerRangeEndpoint| {
                    let root = endpoint.machine_operand().producer();
                    MachineOperandView::Shared(root)
                        .written_word32()
                        .map(|bits| i64::from(bits as i32))
                };
                (literal(start), literal(end))
            }
            IntegerRangeFoldIndex::UInt64 { start, end } => {
                let constant = |endpoint: &SharedIntegerRangeEndpoint| {
                    let root = endpoint.machine_operand().producer();
                    i64::try_from(MachineOperandView::Shared(root).written_unsigned64_constant()?)
                        .ok()
                };
                (constant(start), constant(end))
            }
            IntegerRangeFoldIndex::Integer { start, end } => (
                start.as_const().and_then(|value| value.to_i64()),
                end.as_const().and_then(|value| value.to_i64()),
            ),
        };
        let (Some(start), Some(end)) = (start, end) else {
            return Ok(None);
        };
        if start >= end {
            return Ok(Some(initial.clone()));
        }
        if end == start + 1 {
            return Ok(Some(
                crate::kernel::reasoning::instantiate_integer_range_fold_step(
                    body,
                    accumulator,
                    initial,
                    item,
                    &Self::constant_i64(start),
                    index.machine_item_type(),
                )?,
            ));
        }
        Ok(None)
    }

    pub(crate) fn if_then_else_stored(
        condition: crate::kernel::StoredConditionTerm,
        then_term: Self,
        else_term: Self,
    ) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        match condition.producer_view().constant() {
            Some(true) => then_term,
            Some(false) => else_term,
            None => {
                let then_term = SharedIntegerTerm::intern(then_term);
                let else_term = SharedIntegerTerm::intern(else_term);
                if then_term == else_term {
                    return then_term.as_ref().clone();
                }
                Self::If {
                    condition,
                    then_term,
                    else_term,
                }
            }
        }
    }

    pub fn as_const(&self) -> Option<&BigInt> {
        match self {
            Self::Constant(value) => Some(value),
            _ => None,
        }
    }

    #[cfg(test)]
    pub(crate) fn negate(value: Self) -> Self {
        match value {
            Self::Constant(value) => {
                charge_integer_bits(&value);
                Self::Constant(-value)
            }
            Self::Negate(inner) => inner.as_ref().clone(),
            value => Self::Negate(SharedIntegerTerm::intern(value)),
        }
    }

    pub(crate) fn add(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_binary_bits(left, right);
            return Self::Constant(left + right);
        }
        if left.as_const().is_some_and(Zero::is_zero) {
            return right;
        }
        if right.as_const().is_some_and(Zero::is_zero) {
            return left;
        }
        Self::Add(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }

    pub(crate) fn subtract(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_binary_bits(left, right);
            return Self::Constant(left - right);
        }
        if right.as_const().is_some_and(Zero::is_zero) {
            return left;
        }
        Self::Subtract(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }

    pub(crate) fn truncating_quotient(left: Self, right: Self) -> Self {
        Self::truncating_division(left, right, false)
    }

    pub(crate) fn truncating_remainder(left: Self, right: Self) -> Self {
        Self::truncating_division(left, right, true)
    }

    fn truncating_division(left: Self, right: Self, remainder: bool) -> Self {
        if let Some(value) = Self::truncating_division_literal(&left, &right, remainder) {
            return value;
        }
        Self::raw_truncating_division(left.into(), right.into(), remainder)
    }

    pub(crate) fn truncating_division_shared(
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
        remainder: bool,
    ) -> Self {
        if let Some(value) = Self::truncating_division_literal(&left, &right, remainder) {
            return value;
        }
        Self::raw_truncating_division(left, right, remainder)
    }

    fn truncating_division_literal(left: &Self, right: &Self, remainder: bool) -> Option<Self> {
        let (Self::Constant(a), Self::Constant(b)) = (left, right) else {
            return None;
        };
        if b.is_zero() {
            return None;
        }
        // Charge before arbitrary precision division.
        charge_multiply_bits(a, b);
        Some(Self::Constant(if remainder { a % b } else { a / b }))
    }

    fn raw_truncating_division(
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
        remainder: bool,
    ) -> Self {
        // Do not cancel x/x or simplify 0/x before execution's zero guard.
        if remainder {
            Self::TruncatingRemainder(left, right)
        } else {
            Self::TruncatingQuotient(left, right)
        }
    }

    pub(crate) fn multiply(left: Self, right: Self) -> Self {
        if let (Self::Constant(left), Self::Constant(right)) = (&left, &right) {
            charge_multiply_bits(left, right);
            return Self::Constant(left * right);
        }
        if left.as_const().is_some_and(Zero::is_zero) || right.as_const().is_some_and(Zero::is_zero)
        {
            return Self::Constant(BigInt::zero());
        }
        if left.as_const().is_some_and(One::is_one) {
            return right;
        }
        if right.as_const().is_some_and(One::is_one) {
            return left;
        }
        Self::Multiply(
            SharedIntegerTerm::intern(left),
            SharedIntegerTerm::intern(right),
        )
    }
}

impl From<i64> for IntegerTerm {
    fn from(value: i64) -> Self {
        Self::constant_i64(value)
    }
}

impl fmt::Display for IntegerTerm {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut seen = std::collections::BTreeSet::new();
        fmt_integer_term(self, formatter, &mut seen)
    }
}

fn fmt_integer_term(
    term: &IntegerTerm,
    formatter: &mut fmt::Formatter<'_>,
    seen: &mut std::collections::BTreeSet<u64>,
) -> fmt::Result {
    match term {
        IntegerTerm::Constant(value) => write!(formatter, "{value}"),
        IntegerTerm::Variable(variable) => write!(formatter, "i{}", variable.0),
        IntegerTerm::Machine(value) => write!(formatter, "machine_integer#{}", value.id()),
        IntegerTerm::Negate(value) => {
            write!(formatter, "(-")?;
            fmt_integer_shared(value, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Add(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " + ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Subtract(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " - ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::Multiply(left, right) => {
            write!(formatter, "(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, " * ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::TruncatingQuotient(left, right)
        | IntegerTerm::TruncatingRemainder(left, right) => {
            let name = if matches!(term, IntegerTerm::TruncatingQuotient(_, _)) {
                "truncating_quotient"
            } else {
                "truncating_remainder"
            };
            write!(formatter, "{name}(")?;
            fmt_integer_shared(left, formatter, seen)?;
            write!(formatter, ", ")?;
            fmt_integer_shared(right, formatter, seen)?;
            write!(formatter, ")")
        }
        IntegerTerm::PureFunctionApplication(application) => {
            let name = application.name();
            let arguments = application.arguments();
            write!(formatter, "{name}(")?;
            for (index, argument) in arguments.iter().enumerate() {
                if index != 0 {
                    write!(formatter, ", ")?;
                }
                write!(formatter, "{argument:?}")?;
            }
            write!(formatter, ")")
        }
        IntegerTerm::AlgebraicMatch { scrutinee, arms } => {
            write!(formatter, "match {:?} {{", scrutinee)?;
            for arm in arms {
                write!(formatter, " {} => ", arm.variant)?;
                fmt_integer_shared(&arm.body, formatter, seen)?;
                write!(formatter, ",")?;
            }
            write!(formatter, " }}")
        }
        IntegerTerm::If {
            condition,
            then_term,
            else_term,
        } => {
            write!(formatter, "if {condition:?} {{ ")?;
            fmt_integer_shared(then_term, formatter, seen)?;
            write!(formatter, " }} else {{ ")?;
            fmt_integer_shared(else_term, formatter, seen)?;
            write!(formatter, " }}")
        }
        IntegerTerm::RangeFold {
            index,
            initial,
            accumulator,
            item,
            body,
        } => {
            write!(formatter, "fold({index:?}; ")?;
            fmt_integer_shared(initial, formatter, seen)?;
            write!(formatter, ", i{} / i{} => ", accumulator.0, item.0)?;
            fmt_integer_shared(body, formatter, seen)?;
            write!(formatter, ")")
        }
    }
}

fn fmt_integer_shared(
    term: &SharedIntegerTerm,
    formatter: &mut fmt::Formatter<'_>,
    seen: &mut std::collections::BTreeSet<u64>,
) -> fmt::Result {
    if !seen.insert(term.id()) {
        return write!(formatter, "#{}", term.id());
    }
    fmt_integer_term(term.as_ref(), formatter, seen)
}

impl IntegerComparisonOperator {
    pub(crate) fn condition(self, left: IntegerTerm, right: IntegerTerm) -> StoredConditionTerm {
        if let (Some(a), Some(b)) = (left.as_const(), right.as_const()) {
            return StoredConditionTerm::constant(self.compare_literals(a, b));
        }
        self.written(left.into(), right.into())
    }

    /// Build a lookup key in the requested direction. A previously interned
    /// comparison can retain a different producer's written spelling.
    pub(crate) fn written_lookup(
        self,
        left: &SharedIntegerTerm,
        right: &SharedIntegerTerm,
    ) -> StoredConditionTerm {
        self.written(left.clone(), right.clone())
    }

    /// Keep the comparison spelling, including when both operands are literals.
    pub(crate) fn written(
        self,
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
    ) -> StoredConditionTerm {
        let root =
            KernelTerm::integer_comparison(self, [left.0, right.0]).expect("Integer operands");
        StoredConditionTerm::from_root(root).expect("Integer comparison")
    }
}

impl StoredConditionTerm {
    pub(crate) fn integer_comparison(
        operator: IntegerComparisonOperator,
        left: SharedIntegerTerm,
        right: SharedIntegerTerm,
    ) -> Self {
        if let [
            KernelTermNode::IntegerLiteral(a),
            KernelTermNode::IntegerLiteral(b),
        ] = [left.root().node(), right.root().node()]
        {
            return Self::constant(operator.compare_literals(a, b));
        }
        operator.written(left, right)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn full_argument_output_is_distinct_from_selecting_one_slot() {
        let _session = crate::kernel::VerificationSession::enter();
        let arguments = [998_977, 998_978].map(|id| {
            PureFunctionArgument::from(crate::kernel::test_terms::int32_variable_value(id))
        });
        let application = SharedPureApplication::retained_slot_fixture(
            "check_slot_output".into(),
            &[998_977, 998_978].map(|id| {
                ApplicationSlot::scalar_fixture(crate::kernel::test_terms::int32_variable_value(id))
            }),
            crate::kernel::DeclaredResultType::none(),
        );
        assert!(!application.has_native_call_output());
        assert_eq!(application.argument(1), &arguments[1]);
        assert!(!application.has_native_call_output());
        assert_eq!(application.arguments(), &arguments);
        assert!(application.has_native_call_output());
    }

    #[test]
    fn machine_output_counters_detect_the_first_boxed_argument_only() {
        use crate::kernel::{ExecutionValue, RetainedProgramValue, test_terms as roots};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt128,
        ] {
            let weak = {
                // Use an admitted widening cast for the 128-bit output.
                // Both shapes own their input root.
                let root = if format == MachineIntegerType::UInt128 {
                    KernelTerm::machine_cast_shared(
                        MachineCastSpelling::Generic,
                        MachineIntegerType::UInt16,
                        format,
                        roots::machine_variable(MachineIntegerType::UInt16, Variable(998_972)),
                    )
                } else {
                    roots::machine_binary(
                        format,
                        MachineBinaryOp::Add,
                        roots::machine_variable(format, Variable(998_972)),
                        roots::machine_literal(format, 3),
                    )
                };
                let observed = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                let owner = RetainedProgramValue::from(ExecutionValue::Shared(root.clone()));
                let before = KernelTermExport::machine_export_count();
                assert!(!observed.has_boxed_operand());
                assert!(!root.has_exported_machine_leaf());
                let first = owner.old_form();
                assert_eq!(first.program_type(), format.program_type());
                assert!(observed.has_boxed_operand());
                assert!(root.has_exported_machine_leaf());
                assert!(!root.has_cached_native_argument());
                assert!(std::ptr::eq(first, owner.old_form()));
                assert_eq!(KernelTermExport::machine_export_count(), before + 1);
                root.downgrade()
            };
            assert!(
                weak.upgrade().is_none(),
                "output retained its own root for {format:?}"
            );
        }
    }

    #[test]
    fn observation_storage_keys_follow_shared_operands_before_native_output() {
        use crate::kernel::test_terms::{int32_add, int32_literal, int32_variable};
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let literal = int32_literal(3);
        let name = int32_variable(995_813);
        let sum = int32_add(name.clone(), literal.clone());
        let other = int32_add(name.clone(), int32_literal(4));
        let exports = KernelTermExport::machine_export_count();
        for root in [literal, name, sum] {
            let observed = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
            let held = KernelTerm::machine_observation_leaf(ty, observed.clone());
            let key = held.scalar_storage_key();
            assert_eq!(key, root.scalar_storage_key());
            assert_ne!(key, other.scalar_storage_key());
            assert!(!observed.has_boxed_operand());
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    /// A Click call root is built from its application and keyed by it, so
    /// observing it, alone or inside a larger term, keeps its written
    /// arguments. Re-spelling a pointer argument as an observed pointer gave
    /// one call two identities, which a condition re-ask alternated between
    /// without end (`rbtree_refold_to_root`).
    #[test]
    fn observing_a_click_call_root_keeps_its_written_pointer_argument() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let pointer = Pointer::new(
            Address::symbolic(Variable(995_812)),
            ProgramType::Int32Pointer,
        );
        let application = SharedPureApplication::intern_carried(
            "pointer_consistent".into(),
            vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))],
            crate::kernel::DeclaredResultType::int32(),
        );
        let call = SharedMachineIntegerTerm::from_click_application(format, application.clone());
        assert_eq!(
            call.captured_machine_application().unwrap().payload_id(),
            application.payload_id()
        );
        assert!(!application.has_native_call_output());
        let root = call
            .identity_root()
            .expect("a Click call is its root")
            .clone();
        assert!(matches!(root.node(), KernelTermNode::Call { .. }));
        assert_eq!(observation_identity::normalize(&root), root);
        let sum = KernelTerm::machine_binary_shared(
            format,
            MachineBinaryOp::Add,
            [root.clone(), root.clone()],
        );
        let observed = observation_identity::normalize(&sum);
        assert_eq!(observed.children(), [root.clone(), root.clone()].as_slice());
        assert_eq!(
            SharedMachineIntegerTerm::observe_shared(format, root)
                .unwrap()
                .id(),
            call.id()
        );
    }

    #[test]
    fn a_click_call_keeps_its_application_identity_and_stores_its_call_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let declared = crate::kernel::DeclaredResultType::int32();
        let application = SharedPureApplication::intern_declared(
            "stored_click_call".into(),
            vec![PureFunctionArgument::Value(
                crate::kernel::test_terms::int32_variable_value(997_731),
            )],
            declared,
        );
        let ty = MachineIntegerType::Int32;
        let expected = SharedMachineIntegerTerm::from_shared(
            ty,
            KernelTermImport::default().machine_call(ty, &application),
        )
        .expect("call root");
        let stored_call = SharedMachineIntegerTerm::from_click_application(ty, application.clone());
        assert_eq!(stored_call, expected);
        for stored in [
            stored_call.clone(),
            crate::kernel::SharedAddressOffset::exact_index(expected.shared_operand().unwrap()),
            SharedMachineIntegerTerm::observe_shared(
                ty,
                expected.shared_operand().unwrap().clone(),
            )
            .unwrap(),
        ] {
            assert_eq!(stored.id(), stored_call.id());
            assert_eq!(stored.shared_operand(), expected.shared_operand());
            assert!(matches!(
                stored.operand_view(),
                MachineOperandView::Shared(_)
            ));
            let selected = stored
                .captured_machine_application()
                .expect("selected call");
            assert_eq!(selected.payload_id(), application.payload_id());
            assert_eq!(selected.name(), "stored_click_call");
            assert_eq!(selected.argument(0), application.argument(0));
            assert!(!selected.has_native_call_output());
        }
    }

    #[test]
    fn a_click_call_of_a_fold_binder_is_its_own_shared_root() {
        let _session = crate::kernel::VerificationSession::enter();
        let application = SharedPureApplication::intern_carried(
            "binder_click_call".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                crate::kernel::StoredMachineTerm::variable(
                    MachineIntegerType::Int32,
                    Variable::spec_fold_binder(0),
                ),
            ))],
            crate::kernel::DeclaredResultType::int32(),
        );
        let stored = SharedMachineIntegerTerm::from_click_application(
            MachineIntegerType::Int32,
            application,
        );
        assert!(matches!(
            stored.operand_view(),
            MachineOperandView::Shared(_)
        ));
        assert!(
            stored
                .shared_operand()
                .expect("call root")
                .mentions_binder()
        );
    }

    #[test]
    fn rebuild_mixed_application_slots_preserves_order_carriers_and_producers() {
        use ApplicationSlotRewrite as Rewrite;

        let _session = crate::kernel::VerificationSession::enter();
        let entry = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let point = entry.for_indexed_cell_read();
        let address = Address::symbolic(Variable(997560));
        let read = crate::kernel::test_terms::int32_read_value(point.clone(), address);
        let source = SharedPureApplication::retained_slot_fixture(
            "rebuild_mixed_slots".into(),
            &[
                ApplicationSlot::scalar_fixture(read),
                ApplicationSlot::Input(PureFunctionArgument::from(
                    SharedMachineIntegerTerm::from_shared(
                        MachineIntegerType::UInt64,
                        crate::kernel::test_terms::uint64_literal(1 << 63),
                    )
                    .unwrap(),
                )),
                ApplicationSlot::scalar_fixture(crate::kernel::test_terms::int32_literal_value(5)),
            ],
            crate::kernel::DeclaredResultType::none(),
        );
        let keep = source
            .rebuild_slots(vec![Rewrite::Keep, Rewrite::Keep, Rewrite::Keep])
            .unwrap();
        assert_eq!(keep.payload_id(), source.payload_id());
        assert!(source.rebuild_slots(vec![Rewrite::Keep]).is_none());
        assert!(
            source
                .rebuild_slots(vec![
                    Rewrite::Keep,
                    Rewrite::Keep,
                    Rewrite::BoxedMachine(KernelTerm::machine_word(MachineIntegerType::UInt32, 7)),
                ])
                .is_none()
        );
        assert!(
            source
                .rebuild_slots(vec![
                    Rewrite::Keep,
                    Rewrite::BoxedMachine(KernelTerm::machine_word(MachineIntegerType::UInt64, 7)),
                    Rewrite::Keep,
                ])
                .is_none()
        );

        let root = KernelTerm::int32_literal(7);
        let rebuilt = source
            .rebuild_slots(vec![
                Rewrite::Keep,
                Rewrite::Keep,
                Rewrite::BoxedMachine(root.clone()),
            ])
            .unwrap();
        assert_ne!(rebuilt.payload_id(), source.payload_id());
        assert_eq!(rebuilt.common_argument(2).unwrap().id(), root.id());
        let kept = source.written_machine_argument(0).unwrap();
        let copied = rebuilt.written_machine_argument(0).unwrap();
        assert_eq!(
            kept.producer_root().unwrap().id(),
            copied.producer_root().unwrap().id()
        );
        let kept_root = copied.producer_root().unwrap();
        let (selected, _, _) = MachineOperandView::Shared(&kept_root)
            .written_read_point()
            .unwrap();
        assert!(selected.written_read_key() == point.written_read_key());
        assert!(!source.has_written_scalar_argument_output(0));
        assert!(!rebuilt.has_written_scalar_argument_output(0));
        assert!(!rebuilt.has_written_scalar_argument_output(2));

        let [first, second, last] = rebuilt.arguments() else {
            panic!("kept three selected machine arguments in order");
        };
        let first = first.machine_input().unwrap();
        let shared = second.machine_input().unwrap();
        let word = last.machine_input().unwrap();
        assert_eq!(first.ty(), MachineIntegerType::Int32);
        assert_eq!(first.producer(), &kept_root);
        assert_eq!(shared.ty(), MachineIntegerType::UInt64);
        assert_eq!(
            word.operand_view().written_literal_bits(),
            Some((MachineIntegerType::Int32, 7))
        );
        let native =
            SharedPureApplication::intern(rebuilt.name().into(), rebuilt.arguments().to_vec());
        assert_eq!(rebuilt.id(), native.id());
    }

    use std::collections::BTreeSet;

    /// The shared root a lowering builds for `tree`: leaves as retained
    /// operands, each operation and cast as its shared node over its children.
    /// A machine value has one observation identity whether a producer
    /// supplies it as a boxed tree or as a shared root, so a comparison can
    /// hold the observation handle and compare operands by id.
    #[test]
    fn stored_read_guards_keep_the_selected_conditional_observation() {
        use crate::kernel::{MachineOperandView::Shared, test_terms::int32_literal};
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let memory = intern_memory(SymbolicMemory::new());
        let read = WrittenMachineRead::named(
            ProgramPoint::at(&memory),
            Box::new(Address::symbolic(Variable(954004))),
            LoadKind::Int32,
        );
        let selected = read.producer(format);
        let zero = int32_literal(0);
        let before = KernelTermExport::machine_export_count();
        let explicit = StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::Equal,
            [Shared(&selected), Shared(&zero)],
        );
        let stored = StoredConditionTerm::written_read_equality(format, &read, Shared(&zero));
        let observe = |condition: StoredConditionTerm| {
            let choice = KernelTerm::machine_if_shared(
                format,
                [condition.kernel_operand(), int32_literal(1), zero.clone()],
            );
            let IntegerTerm::Machine(observed) = IntegerTerm::from_machine(format, Shared(&choice))
                .expect("conditional observation")
            else {
                panic!("symbolic choice")
            };
            assert_eq!(observed.ty(), format);
            observed
        };
        assert_eq!(observe(stored), observe(explicit));
        assert!(!selected.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn typed_algebraic_argument_keys_keep_each_written_read() {
        for exact_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let points = [exact_first, !exact_first].map(|exact| {
                if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                }
            });
            let address = Address::symbolic(Variable(993281));
            let algebraic_type =
                KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)])
                    .algebraic_type;
            let calls = points.each_ref().map(|point| {
                let argument = PureFunctionArgument::algebraic(AlgebraicTerm {
                    algebraic_type: algebraic_type.clone(),
                    node: AlgebraicTermNode::Constructor {
                        variant: "Arm".into(),
                        fields: vec![AlgebraicValue::Program(
                            crate::kernel::test_terms::int32_read_value(
                                point.clone(),
                                address.clone(),
                            ),
                        )],
                    },
                });
                SharedPureApplication::intern("selected_read_argument".into(), vec![argument])
            });
            assert_eq!(calls[0].identity(), calls[1].identity());
            for (call, point) in calls.iter().zip(&points).rev() {
                let PureFunctionArgument::Algebraic(value) = call.argument(0) else {
                    panic!("retained constructor");
                };
                let AlgebraicTermNode::Constructor { fields, .. } = &value.node else {
                    panic!("retained constructor");
                };
                let [AlgebraicValue::Program(ProgramValue::Int32(word))] = fields.as_slice() else {
                    panic!("retained read field");
                };
                let (selected, _, _) = word
                    .operand_view()
                    .written_read_point()
                    .expect("selected read");
                assert!(selected.written_read_key() == point.written_read_key());
            }
        }
    }

    #[test]
    fn float_argument_keys_distinguish_written_carriers_and_keep_each_reads_point() {
        for exact_first in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = crate::kernel::ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997553));
            let call = |value| {
                SharedPureApplication::intern(
                    "float_argument".into(),
                    vec![PureFunctionArgument::Value(value)],
                )
            };
            let [first, second] = [exact_first, !exact_first].map(|exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                call(crate::kernel::float32(
                    crate::kernel::KernelTerm::float_read(
                        crate::kernel::KernelFloatType::Float32,
                        at,
                        address.shared().clone(),
                    ),
                ))
            });
            assert_eq!(first, second);
            let key = crate::kernel::execution_value::storage_keys::ScalarStorageKey::captured_call(
                &first,
            );
            assert_eq!(
                key,
                crate::kernel::execution_value::storage_keys::ScalarStorageKey::captured_call(
                    &second
                )
            );
            for application in [&first, &second] {
                let ApplicationArguments::Slots { slots, .. } = &application.0.arguments else {
                    panic!("retained slots");
                };
                let [ApplicationSlot::Scalar { producer, output }] = slots.as_slice() else {
                    panic!("one float slot");
                };
                assert!(output.get().is_none());
                assert!(matches!(
                    producer.root().expect("retained float read").node(),
                    KernelTermNode::FloatRead(_)
                ));
                assert!(!application.has_native_call_output());
            }
            for (application, exact) in [(second, !exact_first), (first, exact_first)] {
                let PureFunctionArgument::Value(ProgramValue::Float32(read)) =
                    application.argument(0)
                else {
                    panic!("written float argument")
                };
                let (at, _, _) = read.root().float_read_parts().expect("float read");
                assert_eq!(at.is_exact_read(), exact);
            }
            let a = call(crate::kernel::float32(
                crate::kernel::KernelFloatType::Float32
                    .written_literal(crate::kernel::MachineIntegerType::UInt32, 0x7fc0_0001),
            ));
            for other in [
                crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x7fc0_0002)),
                crate::kernel::float32(crate::kernel::FloatWord::int32_bits(0x7fc0_0001)),
                crate::kernel::float64(
                    crate::kernel::KernelFloatType::Float64
                        .written_literal(crate::kernel::MachineIntegerType::UInt32, 0x7fc0_0001),
                ),
            ] {
                assert_ne!(a, call(other));
            }
        }
    }

    #[test]
    fn descriptor_only_machine_call_lends_the_selected_slot_before_native_output() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        let _session = crate::kernel::VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let address = Address::symbolic(Variable(998855));
        let class = CAccessClass::Scalar(CScalarClass::Int);
        let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer)
            .with_declared_object_class(Some(class.clone()));
        let arguments = vec![
            PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_selected_read_root(
                    MachineIntegerType::UInt16,
                    crate::kernel::test_terms::machine_read(
                        MachineIntegerType::UInt16,
                        point.clone(),
                        address.clone(),
                        LoadKind::UInt16,
                    ),
                )
                .unwrap(),
            ),
            PureFunctionArgument::ArrayRef {
                point: Some(point.clone()),
                pointer: ProgramValue::Pointer(pointer),
                element_type: ProgramType::Int32,
            },
        ];
        let application = SharedPureApplication::intern_declared(
            "selected_array".into(),
            arguments,
            crate::kernel::DeclaredResultType::int32(),
        );
        let root =
            KernelTermImport::default().machine_call(MachineIntegerType::UInt64, &application);
        let exports = KernelTermExport::machine_export_count();
        assert!(MachineOperandView::Shared(&root).root_width().is_none());
        let call = root.captured_machine_application().unwrap();
        assert_eq!(call.name(), "selected_array");
        assert_eq!(call.arity(), 2);
        let Some(ApplicationArgumentView::Descriptor(argument)) = call.argument_slot(1) else {
            panic!("borrowed array slot");
        };
        assert!(std::ptr::eq(argument, application.argument(1)));
        let PureFunctionArgument::ArrayRef {
            point: Some(at),
            pointer: ProgramValue::Pointer(pointer),
            element_type,
        } = argument
        else {
            panic!("selected array descriptor")
        };
        assert_eq!(*element_type, ProgramType::Int32);
        assert_eq!(pointer.address(), &address);
        assert_eq!(pointer.object_class(), Some(class));
        assert!(at.written_read_key() == point.written_read_key());
        let Some(ApplicationArgumentView::Descriptor(PureFunctionArgument::SharedMachine(word))) =
            call.argument_slot(0)
        else {
            panic!("selected machine descriptor")
        };
        assert_eq!(word.ty(), MachineIntegerType::UInt16);
        let (read, cell, kind) = word.operand_view().written_read_point().unwrap();
        assert!(read.written_read_key() == point.written_read_key());
        assert_eq!((cell, kind), (address, LoadKind::UInt16));
        assert!(!call.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        assert_eq!(call.payload_id(), application.payload_id());
        let observation = SharedMachineIntegerTerm::from_click_application(
            MachineIntegerType::UInt64,
            call.clone(),
        );
        let observed_call = observation.captured_machine_application().unwrap();
        assert_eq!(observed_call.name(), call.name());
        assert_eq!(observed_call.payload_id(), application.payload_id());
        assert!(std::ptr::eq(observed_call.argument(1), argument));
        assert_eq!(observed_call.arguments(), call.arguments());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let observed_call = observed_call.clone();
        let integer: SharedIntegerTerm = IntegerTerm::Machine(observation).into();
        let observed_root = &integer.root().children()[0];
        let operand = MachineOperandView::Shared(observed_root);
        assert!(operand.written_leaf().is_none());
        assert!(operand.word_call().is_none());
        assert!(operand.conditional_view().is_none());
        assert!(operand.integer_address_parts().is_none());
        assert!(operand.counted_application().is_none());
        assert!(operand.written_read_point().is_none());
        assert!(operand.read_point().is_none());
        assert!(observed_root.machine_literal().is_none());
        assert!(!observed_call.has_native_call_output());
    }

    #[test]
    fn equal_array_slot_keys_keep_each_calls_read_selection() {
        for first_exact in [true, false] {
            let _session = crate::kernel::VerificationSession::enter();
            let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
            let point = state.program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(998854)),
                ProgramType::Int32Pointer,
            ));
            let make = |exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let argument = PureFunctionArgument::ArrayRef {
                    point: Some(at),
                    pointer: pointer.clone(),
                    element_type: ProgramType::Int32,
                };
                let application = SharedPureApplication::intern_declared(
                    "selected_read".into(),
                    vec![argument],
                    crate::kernel::DeclaredResultType::int32(),
                );
                let slot = application.common_argument(0).unwrap();
                let root = KernelTermImport::for_exact_field_inputs()
                    .machine_call(MachineIntegerType::Int32, &application);
                let branch = state
                    .clone()
                    .with_retained_local("result", crate::kernel::ExecutionValue::Shared(root));
                let observation = SharedMachineIntegerTerm::from_click_application(
                    MachineIntegerType::Int32,
                    application.clone(),
                );
                (application, slot, branch, observation)
            };
            let first = make(first_exact);
            let second = make(!first_exact);
            assert_eq!(first.0, second.0);
            assert_ne!(first.1, second.1);
            assert_eq!(first.3, second.3);
            assert_eq!(
                KernelTerm::observe_pointer_argument(&first.1),
                KernelTerm::observe_pointer_argument(&second.1)
            );
            for ((application, slot, branch, observation), exact) in
                [(first, first_exact), (second, !first_exact)]
            {
                let raised = branch.locals.get("result").unwrap().clone().into_native();
                let ProgramValue::Int32(word) = raised else {
                    panic!("machine call");
                };
                let exports = KernelTermExport::machine_export_count();
                let (name, mut arguments) = word.operand_view().mixed_call().expect("machine call");
                assert_eq!(name, "selected_read");
                assert_eq!(arguments.len(), 1);
                let Some(ApplicationArgumentView::Descriptor(selected)) = arguments.next() else {
                    panic!("array argument")
                };
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                // A Click call observation is its call root, and keeps its
                // own producer beside the shared identity.
                let producer = observation
                    .captured_machine_application()
                    .expect("stored call observation");
                assert_eq!(producer.payload_id(), application.payload_id());
                assert!(!producer.has_native_call_output());
                assert!(!application.has_native_call_output());
                for argument in [
                    producer.argument(0),
                    selected,
                    application.argument(0),
                    &KernelTermExport::default().argument(&slot).unwrap(),
                ] {
                    let PureFunctionArgument::ArrayRef {
                        point: Some(at), ..
                    } = argument
                    else {
                        panic!("array argument")
                    };
                    assert_eq!(at.is_exact_read(), exact);
                }
            }
        }
    }

    #[test]
    fn equal_integer_address_observations_keep_their_selected_class() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Int, CScalarClass::Char],
            [CScalarClass::Char, CScalarClass::Int],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let address = Address::symbolic(Variable(998942));
            let [first, second] = classes.map(|class| {
                let ty = MachineIntegerType::UInt64;
                let root = KernelTerm::numeric_address_term(
                    ty,
                    &address,
                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                );
                let view = MachineOperandView::Shared(&root);
                assert!(view.observe(MachineIntegerType::UInt128).is_none());
                let Some(IntegerTerm::Machine(observation)) = view.observe(ty) else {
                    panic!("address observation");
                };
                assert!(observation.value_reading().is_none());
                assert!(!root.has_exported_machine_leaf());
                observation
            });
            assert_eq!(first.id(), second.id());
            for (selected, class) in [(&second, classes[1]), (&first, classes[0])] {
                let ty = Some(CAccessClass::Scalar(class));
                let exports = KernelTermExport::machine_export_count();
                let root = selected.producer();
                let integer = SharedIntegerTerm::intern(IntegerTerm::Machine(selected.clone()));
                let Some(IntegerTerm::Machine(recovered)) = integer.root().integer_native_compat()
                else {
                    panic!("retained observation");
                };
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert!(!selected.has_boxed_operand());
                assert!(!selected.producer().has_cached_native_argument());
                assert!(!recovered.has_boxed_operand());
                assert!(!recovered.producer().has_cached_native_argument());
                assert_eq!(recovered.id(), selected.id());
                let argument = PureFunctionArgument::from(selected.clone());
                let imported = KernelTermImport::default().argument(&argument);
                assert_eq!(imported.id(), root.id());
                let expected = SharedPureApplication::identity_for_argument_roots(
                    "address_input",
                    [(root, None)].into_iter(),
                )
                .unwrap();
                let selected_key = SharedPureApplication::identity_for_argument_roots(
                    "address_input",
                    [(root, Some(selected))].into_iter(),
                )
                .unwrap();
                assert_eq!(selected_key, expected);
                assert_eq!(
                    SharedPureApplication::identity_for("address_input", &[argument]),
                    expected
                );
                let other = SharedMachineIntegerTerm::from_selected_address_root(
                    MachineIntegerType::Int64,
                    root,
                )
                .unwrap();
                let signed = KernelTermImport::default()
                    .argument(&PureFunctionArgument::from(other.clone()));
                assert_eq!(signed.ty(), &KernelType::Program(ProgramType::Int64));
                assert!(!other.has_boxed_operand());
                assert!(!other.producer().has_cached_native_argument());
                assert!(!selected.has_boxed_operand());
                assert!(!selected.producer().has_cached_native_argument());
                for producer in [root, recovered.producer(), &imported, &signed] {
                    let KernelTermNode::IntegerAddress {
                        address: pointer,
                        object_class,
                        ..
                    } = producer.node()
                    else {
                        panic!("address producer");
                    };
                    assert_eq!(pointer, address.shared());
                    assert_eq!(*object_class, ty);
                }
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn count_observations_share_lookup_and_keep_the_selected_slice() {
        for first_exact in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = crate::kernel::ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                crate::kernel::Address::symbolic(Variable(994315)),
                ProgramType::Int32Pointer,
            ));
            let make = |exact| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let application = SharedPureApplication::intern(
                    "selected_count".into(),
                    vec![PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: pointer.clone(),
                        element_type: ProgramType::Int32,
                    }],
                );
                let ty = MachineIntegerType::UInt64;
                let root = KernelTerm::application_count(&application);
                let view = MachineOperandView::Shared(&root);
                assert!(view.observe(MachineIntegerType::Int128).is_none());
                let Some(IntegerTerm::Machine(stored)) = view.observe(ty) else {
                    panic!("count observation");
                };
                assert!(stored.value_reading().is_none());
                assert!(!stored.has_boxed_operand());
                assert!(!root.has_exported_machine_leaf());
                let memory = StoredMemoryValue::from(ProgramValue::UInt64(
                    RetainedUInt64::from_exact_root(&root).expect("retained count"),
                ));
                (stored, memory)
            };
            let first = make(first_exact);
            let second = make(!first_exact);
            assert_eq!(first, second);
            for ((stored, memory), exact) in [(second, !first_exact), (first, first_exact)] {
                let application = stored.operand_view().counted_application().unwrap();
                let PureFunctionArgument::ArrayRef {
                    point: Some(at), ..
                } = application.argument(0)
                else {
                    panic!("counted slice")
                };
                assert_eq!(at.is_exact_read(), exact);
                let written = stored.producer();
                let KernelTermNode::ApplicationCount(count) = written.node() else {
                    panic!("selected count payload");
                };
                assert_eq!(count.application.payload_id(), application.payload_id());
                assert!(!stored.has_boxed_operand());
                let value = memory.into_value();
                let root = match &value {
                    crate::kernel::ExecutionValue::Shared(root) => root,
                    crate::kernel::ExecutionValue::Native(ProgramValue::UInt64(word)) => {
                        word.operand_root()
                    }
                    _ => panic!("typed count in memory"),
                };
                let count = MachineOperandView::Shared(root)
                    .counted_application()
                    .unwrap();
                assert_eq!(count.payload_id(), application.payload_id());
            }
        }
    }

    #[test]
    fn retained_inputs_preserve_observation_identity_and_selected_evidence() {
        use crate::kernel::test_terms::{
            binary, int32_literal, int32_variable, int64_literal, machine_variable, uint64_literal,
        };
        use MachineBinaryOp as Op;
        use MachineIntegerType as Ty;
        let _session = crate::kernel::VerificationSession::enter();
        let signed = |id| machine_variable(Ty::Int64, Variable(id));
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Int64From32,
            Ty::Int32,
            Ty::Int64,
            int32_variable(954003),
        );
        let call = KernelTerm::written_word_call(
            Ty::UInt64,
            "observed_leaf".into(),
            [WrittenWordSlot::rewritten_argument(int32_variable(954004)).unwrap()],
        );
        let memory = intern_memory(SymbolicMemory::new().with_block("cells", 16));
        let read = WrittenMachineRead::named(
            ProgramPoint::at(&memory),
            Box::new(Address::new(
                AddressBase::Concrete("cells".into()),
                AddressOffset::constant(4),
            )),
            LoadKind::Int32,
        )
        .producer(Ty::Int32);
        let sum = binary(Ty::Int64, Op::Add, signed(954000), signed(954001));
        let product = binary(Ty::Int64, Op::Multiply, sum, int64_literal(3));
        let cases = [
            (Ty::Int64, signed(954000)),
            (
                Ty::Int64,
                binary(Ty::Int64, Op::Add, signed(954000), int64_literal(1)),
            ),
            (
                Ty::Int64,
                binary(Ty::Int64, Op::Subtract, product, signed(954002)),
            ),
            (Ty::Int64, binary(Ty::Int64, Op::Add, cast, signed(954000))),
            (
                Ty::UInt64,
                binary(Ty::UInt64, Op::Add, call, uint64_literal(1)),
            ),
            (
                Ty::UInt32,
                binary(Ty::Int32, Op::Add, int32_variable(954005), int32_literal(1)),
            ),
            (Ty::Int32, read.clone()),
            (
                Ty::Int32,
                binary(Ty::Int32, Op::Subtract, read, int32_literal(1)),
            ),
        ];
        let exports = KernelTermExport::machine_export_count();
        for (ty, root) in cases {
            let input = KernelTerm::owned_imported_scalar(
                ty.program_type(),
                WrittenWordSlot::rewritten_argument(root.clone()).unwrap(),
            );
            let supplied = SharedMachineIntegerTerm::from_retained_input(ty, &input).unwrap();
            let observed = SharedMachineIntegerTerm::observe_shared(
                ty,
                root.with_machine_observation_type(ty),
            )
            .unwrap();
            assert_eq!(supplied.id(), observed.id(), "{ty:?} {root:?}");
            let selected = supplied.written_producer();
            if let Some(read) = MachineOperandView::Shared(&root).written_read_point() {
                // A selected read keeps its exact point on the producer. Its
                // arithmetic identity need not be the same interned node.
                assert_eq!(selected, &root);
                assert_eq!(supplied.evidence_operand().written_read_point(), Some(read));
            } else {
                assert!(
                    matches!(supplied.evidence_operand(), MachineOperandView::Shared(term) if term == selected),
                    "{ty:?} {root:?}"
                );
            }
            if matches!(
                selected.node().written_word_slot(),
                Some(WrittenWordSlot::Compound(_))
            ) {
                assert!(!selected.written_compound_has_native_output());
            }
            assert_eq!(
                machine_operand_syntax_cmp(
                    supplied.evidence_operand(),
                    MachineOperandView::Shared(&root)
                ),
                std::cmp::Ordering::Equal
            );
            assert_eq!(
                SharedMachineIntegerTerm::from_retained_input(ty, &input)
                    .unwrap()
                    .id(),
                observed.id()
            );
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_observations_are_session_local_and_released_on_reset() {
        use crate::kernel::test_terms::{binary, int64_literal, machine_variable};
        let ty = MachineIntegerType::Int64;
        let root = binary(
            ty,
            MachineBinaryOp::Add,
            machine_variable(ty, Variable(953000)),
            int64_literal(1),
        );
        let input = KernelTerm::owned_imported_scalar(
            ty.program_type(),
            WrittenWordSlot::rewritten_argument(root.clone()).unwrap(),
        );
        let mut costs = Vec::new();
        let mut previous = Weak::<SharedMachineIntegerNode>::new();
        for _ in 0..3 {
            let _session = crate::kernel::VerificationSession::enter();
            assert!(previous.upgrade().is_none());
            let exports = KernelTermExport::machine_export_count();
            let (observation, work) = crate::instrumentation::measure_deterministic_work(|| {
                SharedMachineIntegerTerm::from_retained_input(ty, &input).unwrap()
            });
            assert_eq!(observation.written_producer(), &root);
            let id = observation.id();
            previous = Arc::downgrade(&observation.0);
            drop(observation);
            assert!(previous.upgrade().is_some());
            assert_eq!(
                SharedMachineIntegerTerm::observe_shared(ty, root.clone())
                    .unwrap()
                    .id(),
                id
            );
            assert_eq!(
                SharedMachineIntegerTerm::from_retained_input(ty, &input)
                    .unwrap()
                    .id(),
                id
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            costs.push(work);
        }
        assert!(costs[0] > 0);
        assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
        clear_machine_observation_memo();
        assert!(previous.upgrade().is_none());
    }

    fn shared_node_count(root: &SharedIntegerTerm) -> usize {
        let mut pending = vec![root.clone()];
        let mut seen = BTreeSet::new();
        while let Some(node) = pending.pop() {
            if !seen.insert(node.id()) {
                continue;
            }
            match node.as_ref() {
                IntegerTerm::Constant(_)
                | IntegerTerm::Variable(_)
                | IntegerTerm::Machine(_)
                | IntegerTerm::PureFunctionApplication { .. }
                | IntegerTerm::AlgebraicMatch { .. } => {}
                IntegerTerm::If {
                    then_term,
                    else_term,
                    ..
                } => {
                    pending.push(then_term.clone());
                    pending.push(else_term.clone());
                }
                IntegerTerm::Negate(value) => pending.push(value.clone()),
                crate::kernel::binary_integer_term!(left, right) => {
                    pending.push(left.clone());
                    pending.push(right.clone());
                }
                IntegerTerm::RangeFold {
                    index,
                    initial,
                    body,
                    ..
                } => {
                    if let IntegerRangeFoldIndex::Integer { start, end } = index {
                        pending.push(start.clone());
                        pending.push(end.clone());
                    }
                    pending.push(initial.clone());
                    pending.push(body.clone());
                }
            }
        }
        seen.len()
    }

    #[test]
    fn opaque_application_alias_chain_stays_shallow() {
        for depth in [8usize, 16, 32, 64] {
            let mut value = IntegerTerm::var(Variable(1));
            for _ in 0..depth {
                let argument = PureFunctionArgument::Integer(value.clone().into());
                value = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
                    "successor".to_string(),
                    vec![argument],
                ));
            }
            assert!(shared_node_count(&value.into()) <= depth + 1);
        }
    }

    #[test]
    fn application_cleanup_revisits_live_entries_and_releases_dead_arguments() {
        let mut interner = PureApplicationInterner {
            buckets: HashMap::new(),
            cleanup: VecDeque::new(),
            next_id: 0,
        };
        let child: SharedIntegerTerm = IntegerTerm::If {
            condition: crate::kernel::StoredConditionTerm::variable(Variable(790_100)),
            then_term: IntegerTerm::constant_i64(31).into(),
            else_term: IntegerTerm::constant_i64(32).into(),
        }
        .into();
        let weak_child = child.downgrade();
        let parent = interner.intern("parent".into(), vec![PureFunctionArgument::Integer(child)]);
        let parent_id = parent.id();
        for _ in 0..16 {
            interner.intern("noise".into(), vec![]);
        }
        assert_eq!(
            interner
                .intern("parent".into(), parent.arguments().to_vec())
                .id(),
            parent_id
        );
        assert!(weak_child.upgrade().is_some());
        drop(parent);
        for _ in 0..16 {
            interner.intern("noise".into(), vec![]);
        }
        assert!(
            weak_child.upgrade().is_none(),
            "dead application key retained its argument DAG"
        );
        assert!(interner.intern("later".into(), vec![]).id() > parent_id);
    }

    #[test]
    fn integer_function_aliases_keep_shallow_application_identity() {
        for depth in [8usize, 16, 32, 64] {
            let mut value: SharedIntegerTerm = IntegerTerm::var(Variable(71_000)).into();
            for _ in 0..depth {
                let application = SharedPureApplication::intern(
                    "successor".to_string(),
                    vec![PureFunctionArgument::Integer(value.clone())],
                );
                value = IntegerTerm::PureFunctionApplication(application).into();
            }
            let duplicate = SharedPureApplication::intern(
                "successor".to_string(),
                vec![PureFunctionArgument::Integer(value.clone())],
            );
            let duplicate_again = SharedPureApplication::intern(
                "successor".to_string(),
                vec![PureFunctionArgument::Integer(value)],
            );
            assert_eq!(duplicate.id(), duplicate_again.id(), "depth {depth}");
        }
    }

    #[test]
    fn doubling_chain_interns_each_logical_level_once() {
        for depth in [8, 16, 32, 64] {
            let mut term = IntegerTerm::var(Variable(20_000));
            for _ in 0..depth {
                term = IntegerTerm::add(term.clone(), term.clone());
            }
            let shared = SharedIntegerTerm::from(term);
            assert_eq!(shared_node_count(&shared), depth + 1);
            assert_eq!(
                shared.id(),
                SharedIntegerTerm::from(shared.as_ref().clone()).id()
            );
        }
    }

    #[test]
    fn range_fold_checked_empty_and_step_laws_do_not_unroll_ranges() {
        let accumulator = Variable(30_000);
        let item = Variable(30_001);
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let initial = IntegerTerm::constant_i64(4);
        for index in [
            IntegerRangeFoldIndex::Int32 {
                start: crate::kernel::test_terms::int32_fold_endpoint(3),
                end: crate::kernel::test_terms::int32_fold_endpoint(3),
            },
            IntegerRangeFoldIndex::Integer {
                start: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
                end: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
            },
        ] {
            assert_eq!(
                IntegerTerm::range_fold_empty_or_step(&index, &initial, accumulator, item, &body,)
                    .unwrap(),
                Some(initial.clone())
            );
        }
        let next = IntegerRangeFoldIndex::Integer {
            start: SharedIntegerTerm::from(IntegerTerm::constant_i64(3)),
            end: SharedIntegerTerm::from(IntegerTerm::constant_i64(4)),
        };
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&next, &initial, accumulator, item, &body)
                .unwrap(),
            Some(IntegerTerm::Add(
                IntegerTerm::constant_i64(4).into(),
                IntegerTerm::constant_i64(3).into(),
            ))
        );
        let reversed = IntegerRangeFoldIndex::Int32 {
            start: crate::kernel::test_terms::int32_fold_endpoint(4),
            end: SharedIntegerRangeEndpoint::from_shared(crate::kernel::test_terms::int32_literal(
                3,
            ))
            .unwrap(),
        };
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&reversed, &initial, accumulator, item, &body,)
                .unwrap(),
            Some(initial)
        );
    }

    #[test]
    fn machine_fold_bounds_use_signed_literals_and_checked_wide_constants_without_export() {
        use crate::kernel::test_terms as t;
        use MachineIntegerType::UInt64;

        let _session = crate::kernel::VerificationSession::enter();
        let wide = |root| {
            let word = SharedMachineIntegerTerm::from_shared(UInt64, root).unwrap();
            SharedIntegerRangeEndpoint::from_shared(KernelTerm::machine_observation_leaf(
                UInt64, word,
            ))
            .unwrap()
        };
        let single = IntegerRangeFoldIndex::Int32 {
            start: t::int32_fold_endpoint(u32::MAX),
            end: t::int32_fold_endpoint(0),
        };
        let empty = IntegerRangeFoldIndex::UInt64 {
            start: wide(t::binary(
                UInt64,
                MachineBinaryOp::Add,
                t::uint64_literal(1),
                t::uint64_literal(2),
            )),
            end: wide(t::uint64_literal(3)),
        };
        let oversized = IntegerRangeFoldIndex::UInt64 {
            start: wide(t::uint64_literal(u64::MAX)),
            end: wide(t::uint64_literal(0)),
        };
        let initial = IntegerTerm::constant_i64(4);
        let body = IntegerTerm::constant_i64(7);
        let exports = KernelTermExport::machine_export_count();
        let reduce = |index| {
            IntegerTerm::range_fold_empty_or_step(
                index,
                &initial,
                Variable(30_007),
                Variable(30_008),
                &body,
            )
            .unwrap()
        };
        assert_eq!(reduce(&single), Some(body.clone()));
        assert_eq!(reduce(&empty), Some(initial.clone()));
        assert_eq!(reduce(&oversized), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn range_fold_rejects_duplicate_integer_binders_for_checked_steps() {
        let binder = Variable(30_010);
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant_i64(0).into(),
            end: IntegerTerm::constant_i64(1).into(),
        };
        let initial = IntegerTerm::constant_i64(0);
        let body = IntegerTerm::var(binder);
        assert_eq!(
            IntegerTerm::range_fold_empty_or_step(&index, &initial, binder, binder, &body),
            Err(crate::kernel::reasoning::IntegerPureSubstitutionError::UnsupportedCarrier)
        );
        assert!(
            crate::kernel::prove_integer_range_fold_append(
                index,
                initial.into(),
                binder,
                binder,
                body.into(),
            )
            .is_none()
        );
    }

    #[test]
    fn range_fold_theorem_laws_keep_exact_guards_and_fold_shapes() {
        let index = IntegerRangeFoldIndex::Integer {
            start: SharedIntegerTerm::from(IntegerTerm::constant_i64(-1)),
            end: SharedIntegerTerm::from(IntegerTerm::constant_i64(7)),
        };
        let body = IntegerTerm::var(Variable(31_000));
        let empty = crate::kernel::prove_integer_range_fold_empty(
            index.clone(),
            IntegerTerm::constant_i64(9).into(),
            Variable(31_000),
            Variable(31_001),
            body.clone().into(),
        );
        let Proposition::Implies(_, conclusion) = empty.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert!(matches!(left.as_ref(), IntegerTerm::RangeFold { .. }));
        assert!(right.as_const().is_some_and(|value| value == &9.into()));
        let append = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::constant_i64(9).into(),
            Variable(31_000),
            Variable(31_001),
            body.into(),
        )
        .expect("well-formed Integer append law");
        let Proposition::Implies(guard, conclusion) = append.proposition() else {
            unreachable!()
        };
        assert!(matches!(guard.as_ref(), Proposition::ConditionIs(_, true)));
        let Some((IntegerComparisonOperator::Equal, [left, _], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::RangeFold { initial, .. } = left.as_ref() else {
            unreachable!()
        };
        assert!(initial.as_const().is_some_and(|value| value == &9.into()));
    }

    #[test]
    fn range_fold_over_equal_terms_carries_the_defining_equations_as_premises() {
        let accumulator = Variable(31_100);
        let item = Variable(31_101);
        let start = Variable(31_102);
        let end = Variable(31_103);
        let index = IntegerRangeFoldIndex::Int32 {
            start: SharedIntegerRangeEndpoint::from_shared(crate::kernel::test_terms::int32_var(
                start,
            ))
            .unwrap(),
            end: SharedIntegerRangeEndpoint::from_shared(crate::kernel::test_terms::int32_var(end))
                .unwrap(),
        };
        let initial = IntegerTerm::constant_i64(0);
        let body = IntegerTerm::var(accumulator);
        let whole = IntegerTerm::PureFunctionApplication(SharedPureApplication::intern(
            "counted".to_string(),
            vec![
                crate::kernel::PureFunctionArgument::Value(crate::kernel::int32(
                    crate::kernel::StoredMachineTerm::variable(
                        crate::kernel::MachineIntegerType::Int32,
                        start,
                    ),
                )),
                crate::kernel::PureFunctionArgument::Value(crate::kernel::int32(
                    crate::kernel::StoredMachineTerm::variable(
                        crate::kernel::MachineIntegerType::Int32,
                        end,
                    ),
                )),
            ],
        ));

        // The empty form carries `whole == fold` beside the ordering guard,
        // and concludes over `whole`, not over the fold.
        let empty = crate::kernel::prove_integer_range_fold_over_equal_terms(
            index.clone(),
            initial.clone(),
            accumulator,
            item,
            body.clone(),
            whole.clone(),
            None,
        )
        .expect("the empty form is always statable");
        let Proposition::Implies(guard, conclusion) = empty.proposition() else {
            unreachable!()
        };
        let Proposition::And(defining, ordering) = guard.as_ref() else {
            unreachable!("the empty form carries the defining equation beside its guard")
        };
        assert!(matches!(
            defining.as_ref().written_integer_comparison().as_ref(),
            Some((crate::kernel::IntegerComparisonOperator::Equal, _, true))
        ));
        assert!(matches!(
            ordering.machine_comparison_kind(),
            Some((MachineIntegerType::Int32, CompareRelation::LessEqual, true))
        ));
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(left.as_ref(), &whole);
        assert!(right.as_const().is_some_and(|value| value == &0.into()));

        // The append form is stated at the predecessor endpoint and restates
        // the shorter fold as the same application one endpoint lower.
        let prior = crate::kernel::integer_range_fold_predecessor_application(&whole, 1)
            .expect("the end argument is an int32 value");
        let append = crate::kernel::prove_integer_range_fold_over_equal_terms(
            index,
            initial,
            accumulator,
            item,
            body,
            whole.clone(),
            Some(prior.clone()),
        )
        .expect("the append form is statable at a symbolic endpoint");
        let Proposition::Implies(guard, conclusion) = append.proposition() else {
            unreachable!()
        };
        let mut premises = Vec::new();
        fn flatten<'a>(proposition: &'a Proposition, into: &mut Vec<&'a Proposition>) {
            match proposition {
                Proposition::And(left, right) => {
                    flatten(left, into);
                    flatten(right, into);
                }
                proposition => into.push(proposition),
            }
        }
        flatten(guard, &mut premises);
        let defining = premises
            .iter()
            .filter(|premise| {
                matches!(
                    premise.written_integer_comparison().as_ref(),
                    Some((crate::kernel::IntegerComparisonOperator::Equal, _, true))
                )
            })
            .count();
        assert_eq!(defining, 2, "both defining equations must be premises");
        assert!(premises.iter().any(|premise| matches!(premise.written_integer_comparison().as_ref(), Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) if (left.as_ref() == &prior))));
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(left.as_ref(), &whole);
        // The right-hand side is the body stepped over the predecessor
        // application, so it mentions `prior` and never the shorter fold.
        assert_eq!(right.as_ref(), &prior);
    }

    #[test]
    fn integer_term_substitution_reaches_the_arithmetic_spine_only() {
        let application = SharedIntegerTerm::from(IntegerTerm::PureFunctionApplication(
            SharedPureApplication::intern("counted".to_string(), Vec::new()),
        ));
        let replacement = SharedIntegerTerm::from(IntegerTerm::constant_i64(7));
        let goal = Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.written(
                SharedIntegerTerm::from(IntegerTerm::constant_i64(0)),
                SharedIntegerTerm::from(IntegerTerm::Add(
                    application.clone(),
                    SharedIntegerTerm::from(IntegerTerm::constant_i64(1)),
                )),
            ),
            true,
        );
        let rewritten = crate::kernel::substitute_integer_term_in_proposition(
            &goal,
            &application,
            &replacement,
        )
        .expect("the application occurs on the arithmetic spine");
        let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [_, right], true)) =
            &rewritten.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::Add(left, _) = right.as_ref() else {
            unreachable!()
        };
        assert_eq!(left, &replacement);
        // A term the walk never reaches leaves the proposition unchanged, and
        // an absent term reports no rewrite rather than a silent copy.
        let absent = SharedIntegerTerm::from(IntegerTerm::constant_i64(42));
        assert!(
            crate::kernel::substitute_integer_term_in_proposition(&goal, &absent, &replacement)
                .is_none()
        );
    }

    #[test]
    fn range_fold_append_theorem_evaluates_both_sides_for_both_carriers() {
        fn eval_bits(term: MachineOperandView<'_>, bits: &BTreeMap<Variable, i64>) -> i64 {
            if let Some(word) = term.written_word32() {
                return i64::from(word as i32);
            }
            if let Some(variable) = term.variable() {
                return bits[variable];
            }
            let Some((MachineIntegerType::Int32, MachineBinaryOp::Add, [left, right])) =
                term.binary()
            else {
                panic!("test evaluator only needs signed constants, variables, and add")
            };
            eval_bits(left, bits) + eval_bits(right, bits)
        }

        fn eval_integer(
            term: &IntegerTerm,
            integers: &mut BTreeMap<Variable, BigInt>,
            bits: &mut BTreeMap<Variable, i64>,
        ) -> BigInt {
            match term {
                IntegerTerm::Constant(value) => value.clone(),
                IntegerTerm::Variable(variable) => integers[variable].clone(),
                IntegerTerm::Machine(machine) => {
                    BigInt::from(eval_bits(machine.operand_view(), bits))
                }
                IntegerTerm::Add(left, right) => {
                    eval_integer(left, integers, bits) + eval_integer(right, integers, bits)
                }
                IntegerTerm::Subtract(left, right) => {
                    eval_integer(left, integers, bits) - eval_integer(right, integers, bits)
                }
                IntegerTerm::Multiply(left, right) => {
                    eval_integer(left, integers, bits) * eval_integer(right, integers, bits)
                }
                IntegerTerm::TruncatingQuotient(left, right) => {
                    eval_integer(left, integers, bits) / eval_integer(right, integers, bits)
                }
                IntegerTerm::TruncatingRemainder(left, right) => {
                    eval_integer(left, integers, bits) % eval_integer(right, integers, bits)
                }
                IntegerTerm::Negate(value) => -eval_integer(value, integers, bits),
                IntegerTerm::PureFunctionApplication(_) => {
                    unreachable!("the range-fold law test evaluator has no pure-function model")
                }
                IntegerTerm::AlgebraicMatch { .. } => {
                    unreachable!("the range-fold law test evaluator has no match model")
                }
                IntegerTerm::If { .. } => {
                    unreachable!("the range-fold law test evaluator has no condition model")
                }
                IntegerTerm::RangeFold {
                    index,
                    initial,
                    accumulator,
                    item,
                    body,
                } => {
                    let (start, end) = match index {
                        IntegerRangeFoldIndex::Int32 { start, end } => (
                            BigInt::from(eval_bits(start.machine_operand().operand_view(), bits)),
                            BigInt::from(eval_bits(end.machine_operand().operand_view(), bits)),
                        ),
                        IntegerRangeFoldIndex::UInt64 { .. } => {
                            unreachable!("the range-fold law test evaluator has no uint64 model")
                        }
                        IntegerRangeFoldIndex::Integer { start, end } => (
                            eval_integer(start, integers, bits),
                            eval_integer(end, integers, bits),
                        ),
                    };
                    let mut value = eval_integer(initial, integers, bits);
                    let mut current = start;
                    while current < end {
                        let old_accumulator = integers.insert(*accumulator, value.clone());
                        let old_integer_item =
                            if matches!(index, IntegerRangeFoldIndex::Integer { .. }) {
                                Some(integers.insert(*item, current.clone()))
                            } else {
                                None
                            };
                        let old_bit_item = if matches!(index, IntegerRangeFoldIndex::Int32 { .. }) {
                            Some(bits.insert(*item, current.to_i64().unwrap()))
                        } else {
                            None
                        };
                        let next = eval_integer(body, integers, bits);
                        value = next;
                        if let Some(previous) = old_accumulator {
                            integers.insert(*accumulator, previous);
                        } else {
                            integers.remove(accumulator);
                        }
                        if let Some(previous) = old_integer_item {
                            if let Some(previous) = previous {
                                integers.insert(*item, previous);
                            } else {
                                integers.remove(item);
                            }
                        }
                        if let Some(previous) = old_bit_item.flatten() {
                            bits.insert(*item, previous);
                        } else if old_bit_item.is_some() {
                            bits.remove(item);
                        }
                        current += 1;
                    }
                    value
                }
            }
        }
        let accumulator = Variable(32_000);
        let item = Variable(32_001);
        for start in [-2_i64, 0, 2] {
            let end = start + 2;
            let index = IntegerRangeFoldIndex::Int32 {
                start: crate::kernel::test_terms::int32_fold_endpoint(start as i32 as u32),
                end: crate::kernel::test_terms::int32_fold_endpoint(end as i32 as u32),
            };
            let body = IntegerTerm::add(
                IntegerTerm::var(accumulator),
                IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(
                        MachineIntegerType::Int32,
                        crate::kernel::test_terms::int32_var(item),
                    )
                    .unwrap(),
                ),
            );
            let theorem = crate::kernel::prove_integer_range_fold_append(
                index,
                IntegerTerm::constant_i64(7).into(),
                accumulator,
                item,
                body.into(),
            )
            .unwrap();
            let Proposition::Implies(_, conclusion) = theorem.proposition() else {
                unreachable!()
            };
            let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
                conclusion.written_integer_comparison()
            else {
                unreachable!()
            };
            assert_eq!(
                eval_integer(&left, &mut BTreeMap::new(), &mut BTreeMap::new()),
                eval_integer(&right, &mut BTreeMap::new(), &mut BTreeMap::new())
            );
        }
        let huge: BigInt = BigInt::from(1_u64) << 100;
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant(huge.clone()).into(),
            end: IntegerTerm::constant(huge + 2).into(),
        };
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let theorem = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::constant_i64(7).into(),
            accumulator,
            item,
            body.into(),
        )
        .unwrap();
        let Proposition::Implies(_, conclusion) = theorem.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, right], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        assert_eq!(
            eval_integer(&left, &mut BTreeMap::new(), &mut BTreeMap::new()),
            eval_integer(&right, &mut BTreeMap::new(), &mut BTreeMap::new())
        );
    }

    #[test]
    fn range_fold_append_keeps_outer_initial_when_item_identity_is_shared() {
        let item = Variable(41_001);
        let accumulator = Variable(41_002);
        let index = IntegerRangeFoldIndex::Integer {
            start: IntegerTerm::constant_i64(0).into(),
            end: IntegerTerm::constant_i64(2).into(),
        };
        let body = IntegerTerm::add(IntegerTerm::var(accumulator), IntegerTerm::var(item));
        let theorem = crate::kernel::prove_integer_range_fold_append(
            index,
            IntegerTerm::var(item).into(),
            accumulator,
            item,
            body.into(),
        )
        .expect("the concrete two-step range has an append theorem");
        let Proposition::Implies(_, conclusion) = theorem.proposition() else {
            unreachable!()
        };
        let Some((IntegerComparisonOperator::Equal, [left, _], true)) =
            conclusion.written_integer_comparison()
        else {
            unreachable!()
        };
        let IntegerTerm::RangeFold { initial, .. } = left.as_ref() else {
            unreachable!()
        };
        assert_eq!(initial.as_ref(), &IntegerTerm::var(item));
    }

    #[test]
    fn range_fold_keeps_shared_bodies_across_nested_depths() {
        for depth in [8, 16, 32, 64] {
            let shared_body = IntegerTerm::add(
                IntegerTerm::var(Variable(9)),
                IntegerTerm::var(Variable(10)),
            );
            let mut term = IntegerTerm::range_fold(
                IntegerRangeFoldIndex::Integer {
                    start: IntegerTerm::constant_i64(0).into(),
                    end: IntegerTerm::var(Variable(8)).into(),
                },
                IntegerTerm::constant_i64(0),
                Variable(9),
                Variable(10),
                shared_body,
            );
            for _ in 1..depth {
                term = IntegerTerm::range_fold(
                    IntegerRangeFoldIndex::Integer {
                        start: IntegerTerm::constant_i64(0).into(),
                        end: IntegerTerm::var(Variable(8)).into(),
                    },
                    term.clone(),
                    Variable(9),
                    Variable(10),
                    term,
                );
            }
            let shared = SharedIntegerTerm::from(term);
            assert_eq!(
                shared.id(),
                SharedIntegerTerm::from(shared.as_ref().clone()).id()
            );
        }
    }

    #[test]
    fn typed_machine_observations_are_canonical_but_signedness_is_distinct() {
        let observe = |ty| {
            let value = crate::kernel::test_terms::machine_variable(ty, Variable(77));
            SharedMachineIntegerTerm::observe_shared(ty, value).unwrap()
        };
        let signed = observe(MachineIntegerType::Int32);
        let signed_again = observe(MachineIntegerType::Int32);
        let unsigned = observe(MachineIntegerType::UInt32);
        assert_eq!(signed.id(), signed_again.id());
        assert_ne!(signed.id(), unsigned.id());
        assert_eq!(signed.ty(), MachineIntegerType::Int32);
        assert_eq!(signed.producer(), signed_again.producer());
    }

    /// Interned identities are allocation counters, so a term's id depends on
    /// what the process interned before it. Its hash must not: `Load`'s order
    /// and slot hash addresses whose offsets hold these terms, and a verdict
    /// that changed with an earlier file's work was traced to that hash.
    #[test]
    fn interned_term_hashes_do_not_depend_on_earlier_allocations() {
        fn hash_of(value: &impl Hash) -> u64 {
            let mut hasher = std::collections::hash_map::DefaultHasher::new();
            value.hash(&mut hasher);
            hasher.finish()
        }
        use crate::kernel::test_terms as t;
        let sum = |id, bits| {
            let root = t::int32_add(t::int32_variable(id), t::int32_literal(bits));
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root).unwrap()
        };
        let build = || {
            let index = sum(912_001, 3);
            let arguments = vec![PureFunctionArgument::Value(t::int32_variable_value(
                912_002,
            ))];
            let name = "stable_hash_call";
            let call = SharedPureApplication::intern(name.into(), arguments.clone());
            let observed = SharedMachineIntegerTerm::from_click_application(
                MachineIntegerType::Int32,
                SharedPureApplication::intern_carried(
                    name.into(),
                    arguments,
                    crate::kernel::DeclaredResultType::int32(),
                ),
            );
            let root = index.shared_operand().cloned();
            (index, call, observed, root)
        };
        let hashes = |terms: &(
            SharedMachineIntegerTerm,
            SharedPureApplication,
            SharedMachineIntegerTerm,
            Option<KernelTerm>,
        )| {
            (
                hash_of(&terms.0),
                hash_of(&terms.1),
                hash_of(&terms.2),
                terms.3.as_ref().map(hash_of),
            )
        };
        let first = build();
        let (first_hashes, first_ids) = (hashes(&first), (first.0.id(), first.1.id()));
        drop(first);
        clear_machine_observation_memo();
        // Unrelated work in between moves every allocation counter on.
        let unrelated: Vec<_> = (0..64)
            .map(|value| {
                (
                    sum(913_000 + value, 1),
                    SharedPureApplication::intern(format!("unrelated_{value}"), Vec::new()),
                )
            })
            .collect();
        let second = build();
        assert_ne!(first_ids, (second.0.id(), second.1.id()));
        assert_eq!(first_hashes, hashes(&second));
        drop(unrelated);
    }

    #[test]
    fn range_endpoints_retain_machine_interner_identity_while_live() {
        let _session = crate::kernel::VerificationSession::enter();
        let first = crate::kernel::test_terms::int32_fold_endpoint(17);
        let first_id = first.id();
        for value in 0..32 {
            let _ = crate::kernel::test_terms::int32_fold_endpoint(value);
        }
        let second = crate::kernel::test_terms::int32_fold_endpoint(17);
        assert_eq!(first_id, second.id());
        let expected = crate::kernel::test_terms::int32_literal(17);
        for endpoint in [first, second] {
            assert_eq!(endpoint.machine_operand().producer(), &expected);
            assert!(
                !endpoint
                    .machine_operand()
                    .producer()
                    .has_cached_machine_leaf()
            );
        }
    }

    #[test]
    fn machine_conversion_preserves_width_and_signedness_for_constants() {
        use crate::kernel::{MachineOperandView, test_terms as t};
        let observe =
            |ty, root: KernelTerm| IntegerTerm::from_machine(ty, MachineOperandView::Shared(&root));
        for (ty, root, expected) in [
            (
                MachineIntegerType::Int32,
                t::int32_literal(u32::MAX),
                BigInt::from(-1),
            ),
            (
                MachineIntegerType::UInt32,
                t::int32_literal(u32::MAX),
                BigInt::from(u32::MAX),
            ),
            (
                MachineIntegerType::UInt64,
                t::uint64_literal(u64::MAX),
                BigInt::from(u64::MAX),
            ),
        ] {
            assert_eq!(observe(ty, root).unwrap().as_const(), Some(&expected));
        }
        assert!(observe(MachineIntegerType::UInt8, t::int32_literal(256)).is_none());
        assert!(observe(MachineIntegerType::Int32, t::int64_literal(i64::MAX)).is_none());
    }

    #[test]
    fn arbitrary_precision_constants_and_exact_operations() {
        let wide = BigInt::one() << 256usize;
        let term = IntegerTerm::add(
            IntegerTerm::constant(wide.clone()),
            IntegerTerm::constant_i64(7),
        );
        assert_eq!(term.as_const(), Some(&(wide + 7)));
        assert_eq!(
            IntegerTerm::negate(IntegerTerm::constant_i64(-3)).as_const(),
            Some(&BigInt::from(3))
        );
        assert_eq!(
            IntegerTerm::multiply(IntegerTerm::constant_i64(-6), IntegerTerm::constant_i64(7))
                .as_const(),
            Some(&BigInt::from(-42))
        );
    }

    #[test]
    fn comparison_constructors_fold_only_root_constants() {
        assert_eq!(
            crate::kernel::IntegerComparisonOperator::LessThan
                .condition(IntegerTerm::constant_i64(2), IntegerTerm::constant_i64(3)),
            StoredConditionTerm::constant(true)
        );
        let x = IntegerTerm::var(Variable(17));
        let equality = IntegerComparisonOperator::Equal.condition(x.clone(), x.clone());
        let shape = crate::kernel::machine_integer::comparison::written_integer_comparison(
            equality.producer_view(),
        );
        assert_eq!(
            shape,
            Some((
                IntegerComparisonOperator::Equal,
                [x.clone().into(), x.into()]
            ))
        );
    }

    #[test]
    fn arithmetic_work_scales_with_numeric_bit_length() {
        let (_, small_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::add(IntegerTerm::constant_i64(1), IntegerTerm::constant_i64(2))
        });
        let wide = BigInt::one() << 1024usize;
        let (_, wide_work) = crate::instrumentation::measure_deterministic_work(|| {
            IntegerTerm::add(
                IntegerTerm::constant(wide.clone()),
                IntegerTerm::constant(wide),
            )
        });
        assert!(wide_work > small_work * 100);
    }

    #[test]
    fn truncating_integer_nodes_fold_exactly_with_signed_remainders() {
        use num_traits::Signed;
        let values = [
            BigInt::from(i128::MIN),
            BigInt::from(i128::MAX),
            BigInt::from(u128::MAX),
            BigInt::from(-7),
            BigInt::from(7),
            BigInt::zero(),
        ];
        for a in &values {
            for b in values.iter().filter(|b| !b.is_zero()) {
                let q = IntegerTerm::truncating_quotient(
                    IntegerTerm::constant(a.clone()),
                    IntegerTerm::constant(b.clone()),
                );
                let r = IntegerTerm::truncating_remainder(
                    IntegerTerm::constant(a.clone()),
                    IntegerTerm::constant(b.clone()),
                );
                let q = q.as_const().unwrap();
                let r = r.as_const().unwrap();
                assert_eq!(a, &(q * b + r));
                assert!(r.abs() < b.abs());
                assert!(r.is_zero() || r.sign() == a.sign());
            }
        }
        assert_eq!(
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant_i64(-7),
                IntegerTerm::constant_i64(3)
            )
            .as_const(),
            Some(&BigInt::from(-2))
        );
        assert_eq!(
            IntegerTerm::truncating_remainder(
                IntegerTerm::constant_i64(-7),
                IntegerTerm::constant_i64(3)
            )
            .as_const(),
            Some(&BigInt::from(-1))
        );
        // Representation arithmetic is unbounded: native MIN/-1 overflow is
        // an execution guard, not a property of the mathematical quotient.
        assert_eq!(
            IntegerTerm::truncating_quotient(
                IntegerTerm::constant(BigInt::from(i128::MIN)),
                IntegerTerm::constant_i64(-1)
            )
            .as_const(),
            Some(&(BigInt::one() << 127usize))
        );
    }

    #[test]
    fn truncating_integer_nodes_do_not_cancel_unguarded_divisors() {
        let x = IntegerTerm::var(Variable(81));
        for (a, b) in [
            (x.clone(), x.clone()),
            (IntegerTerm::constant_i64(0), x),
            (IntegerTerm::constant_i64(7), IntegerTerm::constant_i64(0)),
            (IntegerTerm::constant_i64(0), IntegerTerm::constant_i64(0)),
        ] {
            assert!(matches!(
                IntegerTerm::truncating_quotient(a.clone(), b.clone()),
                IntegerTerm::TruncatingQuotient(_, _)
            ));
            assert!(matches!(
                IntegerTerm::truncating_remainder(a, b),
                IntegerTerm::TruncatingRemainder(_, _)
            ));
        }
    }

    #[test]
    fn truncating_integer_congruence_rewrites_both_operands() {
        let x: SharedIntegerTerm = IntegerTerm::var(Variable(82)).into();
        let y: SharedIntegerTerm = IntegerTerm::var(Variable(83)).into();
        for remainder in [false, true] {
            let term = if remainder {
                IntegerTerm::TruncatingRemainder(x.clone(), y.clone())
            } else {
                IntegerTerm::TruncatingQuotient(x.clone(), y.clone())
            };
            let proposition = Proposition::condition_is(
                crate::kernel::IntegerComparisonOperator::Equal
                    .written(term.into(), IntegerTerm::constant_i64(99).into()),
                true,
            );
            let first = crate::kernel::substitute_integer_term_in_proposition(
                &proposition,
                &x,
                &IntegerTerm::constant_i64(-7).into(),
            )
            .unwrap();
            let rewritten = crate::kernel::substitute_integer_term_in_proposition(
                &first,
                &y,
                &IntegerTerm::constant_i64(3).into(),
            )
            .unwrap();
            let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
                &rewritten.written_integer_comparison()
            else {
                unreachable!()
            };
            assert_eq!(
                left.as_const(),
                Some(&BigInt::from(if remainder { -1 } else { -2 }))
            );
            let zero = crate::kernel::substitute_integer_term_in_proposition(
                &first,
                &y,
                &IntegerTerm::constant_i64(0).into(),
            )
            .unwrap();
            let Some((crate::kernel::IntegerComparisonOperator::Equal, [left, _], true)) =
                &zero.written_integer_comparison()
            else {
                unreachable!()
            };
            assert!(left.as_const().is_none(), "zero substitution stays opaque");
        }
    }

    #[cfg(test)]
    mod scaling_tests {
        include!("../../scaling_tests/kernel/primitives/integer/tests.rs");
    }
}

#[cfg(test)]
mod explicit_input_after_lookup_tests {
    use super::*;

    /// The readings of `widen<uint8, int32>(to_uint8(k))`, of the Integer
    /// observation of it, and then of `to_uint8(k)` itself, optionally after an earlier session kept
    /// `to_uint8(k)` alive and read it first. Interned nodes outlive a
    /// session, so each node's cached reading must be its own, whichever node
    /// was read first.
    fn widened_literal_readings(
        literal: i64,
        seed_earlier_session: bool,
    ) -> (Option<IntegerTerm>, IntegerTerm, Option<IntegerTerm>) {
        let uint8 = MachineIntegerType::UInt8;
        let int32 = MachineIntegerType::Int32;
        let literal_term = || {
            KernelTerm::integer_to_machine(
                uint8,
                KernelTerm::integer_literal(BigInt::from(literal)),
            )
            .expect("Integer operand")
        };
        let direct = || {
            SharedMachineIntegerTerm::from_shared(uint8, literal_term())
                .expect("literal conversion")
        };
        let kept = seed_earlier_session.then(|| {
            let _session = crate::kernel::VerificationSession::enter();
            let kept = direct();
            assert!(kept.value_reading().is_some());
            kept
        });
        let _session = crate::kernel::VerificationSession::enter();
        let widened = SharedMachineIntegerTerm::from_shared(
            int32,
            KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                uint8,
                int32,
                literal_term(),
            ),
        )
        .expect("widening");
        let widened_reading = widened.value_reading().cloned();
        let observed_reading = SharedIntegerTerm::intern(IntegerTerm::Machine(widened))
            .read_through()
            .as_ref()
            .clone();
        let direct_reading = direct().value_reading().cloned();
        drop(kept);
        (widened_reading, observed_reading, direct_reading)
    }

    #[test]
    fn a_reading_does_not_depend_on_an_earlier_session() {
        let readings = |value| {
            let constant = IntegerTerm::constant_i64(value);
            (Some(constant.clone()), constant.clone(), Some(constant))
        };
        assert_eq!(widened_literal_readings(201, false), readings(201));
        assert_eq!(widened_literal_readings(202, true), readings(202));
    }

    #[test]
    fn compound_observation_probes_keep_their_format_and_arena() {
        let signed = MachineIntegerType::Int32;
        let unsigned = MachineIntegerType::UInt32;
        let mut previous = None;
        for [first, second] in [[signed, unsigned], [unsigned, signed]] {
            let _session = crate::kernel::VerificationSession::enter();
            let call = |ty| {
                KernelTerm::written_word_call(
                    ty,
                    "selected_compound_observation".into(),
                    [WrittenWordSlot::rewritten_argument(
                        crate::kernel::test_terms::int32_variable(993279),
                    )
                    .unwrap()],
                )
            };
            let lookup = |ty| {
                SharedMachineIntegerTerm::find_existing(&MachineIntegerKey::word_call(
                    ty,
                    &call(ty),
                ))
            };
            let observe =
                |ty| SharedMachineIntegerTerm::from_selected_word_call(ty, &call(ty)).unwrap();
            let exports = KernelTermExport::machine_export_count();
            assert!(lookup(first).is_none());
            let first_observation = observe(first);
            assert_eq!(lookup(first).as_ref(), Some(&first_observation));
            assert!(lookup(second).is_none());
            let second_observation = observe(second);
            assert_ne!(first_observation, second_observation);
            assert_ne!(previous.as_ref(), Some(&first_observation));
            assert_eq!(observe(first), first_observation);
            let (name, arguments) = first_observation.written_call_parts().unwrap();
            let words = MachineCallWords::Written(arguments);
            assert_eq!(words.argument(0).unwrap().0, None);
            assert!(
                KernelTermImport::default()
                    .machine_word_call(first, name, words)
                    .is_none()
            );
            for observation in [&first_observation, &second_observation] {
                assert!(
                    !observation
                        .written_producer()
                        .node()
                        .written_call_has_native_output()
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            previous = Some(second_observation);
        }
    }

    #[test]
    fn equal_compound_observations_raise_their_own_read_point() {
        let ty = MachineIntegerType::Int32;
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let points = [exact_first, !exact_first].map(|exact| {
                if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                }
            });
            let address = Address::symbolic(Variable(993280));
            let exports = KernelTermExport::machine_export_count();
            let observations = points.each_ref().map(|point| {
                let read = WrittenMachineRead::named(
                    point.clone(),
                    Box::new(address.clone()),
                    LoadKind::Int32,
                );
                let call = KernelTerm::written_word_call(
                    ty,
                    "read_argument_observation".into(),
                    [WrittenWordSlot::Read(read, Default::default())],
                );
                SharedMachineIntegerTerm::from_selected_word_call(ty, &call).unwrap()
            });
            assert_eq!(observations[0], observations[1]);
            for (observation, point) in observations.iter().zip(&points).rev() {
                let Some(("read_argument_observation", [WrittenWordSlot::Read(read, output)])) =
                    observation.written_call_parts()
                else {
                    panic!("one selected read")
                };
                assert_eq!(read.address(), &address);
                assert_eq!(read.kind(), LoadKind::Int32);
                assert!(read.point().written_read_key() == point.written_read_key());
                assert!(output.get().is_none());
                assert!(
                    !observation
                        .written_producer()
                        .node()
                        .written_call_has_native_output()
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn default_observation_borrows_the_existing_structural_producer() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let children = [993273, 993274].map(crate::kernel::test_terms::int32_variable);
        let root =
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Multiply, children.clone());
        let observation = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let structural = observation.written_producer();
        assert_eq!(structural, &root);
        assert_eq!(
            MachineOperandView::Shared(structural).binary_roots(),
            Some((ty, MachineBinaryOp::Multiply, children.each_ref()))
        );
        assert!(std::ptr::eq(structural, observation.producer()));
        let input = KernelTerm::owned_imported_scalar(
            ty.program_type(),
            WrittenWordSlot::rewritten_argument(root).unwrap(),
        );
        let supplied = SharedMachineIntegerTerm::from_retained_input(ty, &input).unwrap();
        assert_eq!(supplied, observation);
        assert_eq!(supplied.written_producer(), structural);
        assert!(std::ptr::eq(observation.producer(), supplied.producer()));
        assert!(!structural.has_exported_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn shared_observation_keeps_a_supplied_operand_without_opening_its_output() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let root = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Multiply,
            [993271, 993272].map(crate::kernel::test_terms::int32_variable),
        );
        let observation = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let lookup = SharedMachineIntegerTerm::observe_shared_same_width(ty, &root).unwrap();
        assert_eq!(lookup, observation);
        assert!(lookup.supplied_root().is_none());
        assert!(!observation.has_boxed_operand());
        let input = KernelTerm::owned_imported_scalar(
            ty.program_type(),
            WrittenWordSlot::rewritten_argument(root.clone()).unwrap(),
        );
        let supplied = SharedMachineIntegerTerm::from_retained_input(ty, &input).unwrap();
        assert_eq!(supplied, observation);
        assert_eq!(supplied.supplied_root(), Some(&root));
        assert_eq!(lookup.written_producer(), &root);
        assert_eq!(
            lookup.operand_view().binary_roots(),
            supplied.evidence_operand().binary_roots()
        );
        let Some(WrittenWordSlot::Produced(producer)) = input.node().written_word_slot() else {
            panic!("retained arithmetic producer")
        };
        assert!(!producer.has_written_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
