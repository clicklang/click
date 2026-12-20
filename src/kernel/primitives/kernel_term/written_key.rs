//! The identity of a written-machine leaf: a key built from the leaf's own
//! parts, so two leaves with one key are one term whichever lowering built
//! them. Every part is compared through a root, an interned key or a handle;
//! a nested slot is compared through its own key, one level down. Nothing
//! here imports, exports or walks a native tree: a part that arrived as a
//! native input was imported once when its leaf was built.
use super::written_word::{WrittenWordCall, WrittenWordInput};
use super::*;
use crate::kernel::RetainedProgramValue;
use crate::kernel::execution_value::{RetainedScalarKey, WrittenOperandLeaf};
use crate::kernel::primitives::integer::ApplicationSlot;

/// The key of a written leaf ([`KernelWrittenMachine`]'s identity).
pub(super) enum LeafKey<'a> {
    /// A word-only call given as the leaf's whole input.
    Call(&'a WrittenWordCall),
    Slot(SlotKey<'a>),
}

impl<'a> LeafKey<'a> {
    pub(super) fn of(input: &'a WrittenWordInput) -> Self {
        match input {
            WrittenWordInput::Call(call) => Self::Call(call),
            WrittenWordInput::Word(slot) => Self::Slot(SlotKey::of(slot)),
        }
    }
}

impl PartialEq for LeafKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Call(left), Self::Call(right)) => same_call(left, right),
            (Self::Slot(left), Self::Slot(right)) => left == right,
            _ => false,
        }
    }
}

impl Hash for LeafKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Call(call) => hash_call(call, state),
            Self::Slot(slot) => slot.hash(state),
        }
    }
}

/// One written slot's key. A read is keyed by its selected read; an address
/// by its handle and the object class an integer-to-pointer cast reads,
/// which address equality ignores; a conversion or cast by its operand's
/// root; a call by its name and its slots' keys.
pub(super) enum SlotKey<'a> {
    Produced(&'a StoredMachineTerm),
    Call(&'a WrittenWordCall),
    MixedCall(&'a WrittenMixedCall),
    Leaf(&'a WrittenOperandLeaf),
    Read(&'a WrittenMachineRead),
    Address(&'a Address, &'a AddressObjectClass),
    IntegerConversion(&'a SharedIntegerTerm, MachineIntegerType),
    Float(&'a KernelTerm),
    BoolCast(MachineIntegerType, &'a KernelTerm),
}

impl<'a> SlotKey<'a> {
    pub(super) fn of(slot: &'a WrittenWordSlot) -> Self {
        match slot {
            WrittenWordSlot::Produced(producer) => Self::Produced(producer),
            WrittenWordSlot::Call(call) => Self::Call(call),
            WrittenWordSlot::MixedCall(call) => Self::MixedCall(call),
            WrittenWordSlot::Leaf(leaf, ..) => Self::Leaf(leaf),
            WrittenWordSlot::Read(read, _) => Self::Read(read),
            WrittenWordSlot::Address(address, class, _) => Self::Address(address, class),
            WrittenWordSlot::IntegerConversion(value, format, _) => {
                Self::IntegerConversion(value, *format)
            }
            WrittenWordSlot::Float(root) => Self::Float(root),
            WrittenWordSlot::BoolCast(format, condition, _) => Self::BoolCast(
                *format,
                condition
                    .root()
                    .expect("a stored condition is a shared root"),
            ),
        }
    }
}

impl PartialEq for SlotKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Produced(left), Self::Produced(right)) => same_producer(left, right),
            (Self::Call(left), Self::Call(right)) => same_call(left, right),
            (Self::MixedCall(left), Self::MixedCall(right)) => {
                let (left_name, left_slots) = left.parts();
                let (right_name, right_slots) = right.parts();
                left_name == right_name
                    && left_slots.len() == right_slots.len()
                    && left_slots
                        .iter()
                        .zip(right_slots)
                        .all(|(left, right)| ArgumentKey::of(left) == ArgumentKey::of(right))
            }
            (Self::Leaf(left), Self::Leaf(right)) => left == right,
            (Self::Read(left), Self::Read(right)) => {
                let (lp, la, lk) = left.written_read_parts();
                let (rp, ra, rk) = right.written_read_parts();
                left.load_payload_id() == right.load_payload_id()
                    && lp.written_read_key() == rp.written_read_key()
                    && la.shared() == ra.shared()
                    && la.base.block_payload() == ra.base.block_payload()
                    && lk == rk
            }
            (Self::Address(left, left_class), Self::Address(right, right_class)) => {
                left.shared() == right.shared()
                    && left.base.block_payload() == right.base.block_payload()
                    && left_class.class() == right_class.class()
            }
            (
                Self::IntegerConversion(left, left_format),
                Self::IntegerConversion(right, right_format),
            ) => left_format == right_format && left == right,
            (Self::Float(left), Self::Float(right)) => left == right,
            (Self::BoolCast(left_format, left), Self::BoolCast(right_format, right)) => {
                left_format == right_format && left == right
            }
            _ => false,
        }
    }
}

impl Hash for SlotKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        std::mem::discriminant(self).hash(state);
        match self {
            Self::Produced(producer) => hash_producer(producer, state),
            Self::Call(call) => hash_call(call, state),
            Self::MixedCall(call) => {
                let (name, slots) = call.parts();
                name.hash(state);
                slots.len().hash(state);
                for slot in slots {
                    ArgumentKey::of(slot).hash(state);
                }
            }
            Self::Leaf(leaf) => leaf.hash(state),
            Self::Read(read) => {
                let (point, address, kind) = read.written_read_parts();
                read.load_id().hash(state);
                point.written_read_key().hash(state);
                address.shared().hash(state);
                address.base.hash_block_payload(state);
                kind.hash(state);
            }
            Self::Address(address, class) => {
                address.shared().hash(state);
                address.base.hash_block_payload(state);
                class.class().hash(state);
            }
            Self::IntegerConversion(value, format) => {
                value.hash(state);
                format.hash(state);
            }
            Self::Float(root) => root.hash(state),
            Self::BoolCast(format, root) => {
                format.hash(state);
                root.hash(state);
            }
        }
    }
}

/// A producer is keyed by its root, or by its interned storage key when it
/// has none.
fn same_producer(left: &StoredMachineTerm, right: &StoredMachineTerm) -> bool {
    match (left.root(), right.root()) {
        (Some(left), Some(right)) => left == right,
        (None, None) => left.storage_key() == right.storage_key(),
        _ => false,
    }
}

fn hash_producer(producer: &StoredMachineTerm, state: &mut impl Hasher) {
    match producer.root() {
        Some(root) => {
            true.hash(state);
            root.hash(state);
        }
        None => {
            false.hash(state);
            producer.storage_key().hash(state);
        }
    }
}

fn same_call(left: &WrittenWordCall, right: &WrittenWordCall) -> bool {
    let (left_name, left_slots) = left.parts();
    let (right_name, right_slots) = right.parts();
    left_name == right_name
        && left_slots.len() == right_slots.len()
        && left_slots
            .iter()
            .zip(right_slots)
            .all(|(left, right)| SlotKey::of(left) == SlotKey::of(right))
}

fn hash_call(call: &WrittenWordCall, state: &mut impl Hasher) {
    let (name, slots) = call.parts();
    name.hash(state);
    slots.len().hash(state);
    for slot in slots {
        SlotKey::of(slot).hash(state);
    }
}

/// A mixed call's argument: an algebraic argument's storage key, a retained
/// scalar's written key, or the handles of an array reference. An algebraic
/// argument's key was built when its call was built.
#[derive(PartialEq, Eq, Hash)]
enum ArgumentKey<'a> {
    Algebraic(&'a crate::kernel::execution_value::storage_keys::AlgebraicStorageKey),
    Scalar(ScalarKey<'a>),
    Machine(&'a SharedMachineIntegerTerm),
    Integer(&'a SharedIntegerTerm),
    Value(&'a ProgramValue),
    ArrayRef(Option<ReadKey<'a>>, &'a ProgramValue, &'a ProgramType),
}

/// A program point's written-read key, compared and hashed through the
/// point's own key.
struct ReadKey<'a>(&'a ProgramPoint);

impl PartialEq for ReadKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.0.written_read_key() == other.0.written_read_key()
    }
}
impl Eq for ReadKey<'_> {}
impl Hash for ReadKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.written_read_key().hash(state);
    }
}

impl<'a> ArgumentKey<'a> {
    fn of(slot: &'a ApplicationSlot) -> Self {
        match slot {
            ApplicationSlot::Scalar { producer, .. } => Self::Scalar(ScalarKey(producer)),
            ApplicationSlot::Input(argument) => match argument {
                crate::kernel::program_argument!(value) => Self::Value(value),
                PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(term)) => {
                    Self::Machine(term)
                }
                PureFunctionArgument::Integer(term) => Self::Integer(term),
                PureFunctionArgument::Algebraic(argument) => {
                    Self::Algebraic(argument.storage_key())
                }
                PureFunctionArgument::ArrayRef {
                    point,
                    pointer,
                    element_type,
                } => Self::ArrayRef(point.as_ref().map(ReadKey), pointer, element_type),
            },
        }
    }
}

/// A retained scalar compared through its written identity
/// ([`RetainedProgramValue::scalar_key`]), never through its storage key
/// alone, which does not keep the written spelling of a read's selection.
struct ScalarKey<'a>(&'a RetainedProgramValue);

impl PartialEq for ScalarKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        same_scalar(&self.0.scalar_key(), &other.0.scalar_key())
    }
}
impl Eq for ScalarKey<'_> {}
impl Hash for ScalarKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        hash_scalar(&self.0.scalar_key(), state);
    }
}

fn same_scalar(left: &RetainedScalarKey<'_>, right: &RetainedScalarKey<'_>) -> bool {
    use RetainedScalarKey as K;
    match (left, right) {
        (K::Root(left), K::Root(right)) => left == right,
        (K::PointerInteger(ln, lp, lk), K::PointerInteger(rn, rp, rk)) => {
            lp == rp && lk == rk && ScalarKey(ln) == ScalarKey(rn)
        }
        (K::Value(left, left_key), K::Value(right, right_key)) => {
            left_key == right_key && left == right
        }
        _ => false,
    }
}

fn hash_scalar(key: &RetainedScalarKey<'_>, state: &mut impl Hasher) {
    use RetainedScalarKey as K;
    std::mem::discriminant(key).hash(state);
    match key {
        K::Root(root) => root.hash(state),
        K::PointerInteger(numeric, pointer, kind) => {
            pointer.hash(state);
            kind.hash(state);
            ScalarKey(numeric).hash(state);
        }
        K::Value(_, key) => key.hash(state),
    }
}
