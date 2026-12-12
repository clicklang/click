//! The identity of a written-machine leaf: a key built from the leaf's own
//! parts, so two leaves with one key are one term whichever lowering built
//! them. Every part is compared through a root, an interned key or a handle;
//! a nested slot is compared through its own key, one level down. Nothing
//! here imports, exports or walks a native tree: a part that arrived as a
//! native input was imported once when its leaf was built.
use super::written_word::compound::WrittenCompound;
use super::written_word::{WrittenWordCall, WrittenWordInput};
use super::*;
use crate::kernel::RetainedProgramValue;
use crate::kernel::execution_value::{
    RetainedScalarKey, WrittenLeafBinary, WrittenOperandLeaf, WrittenProducerView,
};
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
/// root; a call by its name and its slots' keys; a compound by its parts.
pub(super) enum SlotKey<'a> {
    Produced(&'a StoredMachineTerm),
    Call(&'a WrittenWordCall),
    MixedCall(&'a WrittenMixedCall),
    Leaf(&'a WrittenOperandLeaf),
    Count(&'a SharedPureApplication),
    Read(&'a WrittenMachineRead),
    Address(&'a Address, &'a AddressObjectClass),
    IntegerConversion(&'a SharedIntegerTerm, MachineIntegerType),
    FloatArithmetic(&'a StoredFloatArithmetic),
    Binary(&'a WrittenLeafBinary),
    Compound(&'a WrittenCompound),
    BoolCast(MachineIntegerType, &'a KernelTerm),
}

impl<'a> SlotKey<'a> {
    pub(super) fn of(slot: &'a WrittenWordSlot) -> Self {
        match slot {
            WrittenWordSlot::Produced(producer) => Self::Produced(producer),
            WrittenWordSlot::Call(call) => Self::Call(call),
            WrittenWordSlot::MixedCall(call) => Self::MixedCall(call),
            WrittenWordSlot::Leaf(leaf, _) => Self::Leaf(leaf),
            WrittenWordSlot::Count(call, _) => Self::Count(call),
            WrittenWordSlot::Read(read, _) => Self::Read(read),
            WrittenWordSlot::Address(address, class, _) => Self::Address(address, class),
            WrittenWordSlot::IntegerConversion(value, format, _) => {
                Self::IntegerConversion(value, *format)
            }
            WrittenWordSlot::FloatArithmetic(operation, _) => Self::FloatArithmetic(operation),
            WrittenWordSlot::Binary(operation, _) => Self::Binary(operation),
            WrittenWordSlot::Compound(compound) => Self::Compound(compound),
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
            (Self::Count(left), Self::Count(right)) => left == right,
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
            (Self::FloatArithmetic(left), Self::FloatArithmetic(right)) => left == right,
            (Self::Binary(left), Self::Binary(right)) => left.parts() == right.parts(),
            (Self::Compound(left), Self::Compound(right)) => same_compound(left, right),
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
            Self::Count(call) => call.hash(state),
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
            Self::FloatArithmetic(operation) => operation.hash(state),
            Self::Binary(operation) => operation.parts().hash(state),
            Self::Compound(compound) => hash_compound(compound, state),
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
                PureFunctionArgument::Value(value) => Self::Value(value),
                PureFunctionArgument::SharedMachine(term) => Self::Machine(term),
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

/// A compound is keyed by its parts in order: each cast, choice root, fold
/// binder, atom and nested slot key, and each match's declared variants and
/// binding names with its [`MatchKey`].
fn same_compound(left: &WrittenCompound, right: &WrittenCompound) -> bool {
    let (left_parts, right_parts) = (left.parts(), right.parts());
    left_parts.len() == right_parts.len()
        && left.match_keys() == right.match_keys()
        && left_parts
            .iter()
            .zip(right_parts)
            .all(|(left, right)| same_part(left, right))
}

fn same_part(left: &WrittenCompoundPart, right: &WrittenCompoundPart) -> bool {
    use WrittenCompoundPart as Part;
    match (left, right) {
        (Part::Cast(ls, lf, lt), Part::Cast(rs, rf, rt)) => (ls, lf, lt) == (rs, rf, rt),
        (Part::Choice(left), Part::Choice(right)) => left.root() == right.root(),
        (Part::Fold(la, li), Part::Fold(ra, ri)) => (la, li) == (ra, ri),
        (Part::Match(_, left), Part::Match(_, right)) => {
            left.len() == right.len()
                && left.iter().zip(right.iter()).all(|(left, right)| {
                    left.variant == right.variant
                        && left.bindings.len() == right.bindings.len()
                        && (0..left.bindings.len())
                            .all(|index| left.binding_name(index) == right.binding_name(index))
                })
        }
        (Part::Atom(left), Part::Atom(right)) => left == right,
        (Part::Leaf(left), Part::Leaf(right)) => SlotKey::of(left) == SlotKey::of(right),
        _ => false,
    }
}

fn hash_compound(compound: &WrittenCompound, state: &mut impl Hasher) {
    use WrittenCompoundPart as Part;
    let parts = compound.parts();
    parts.len().hash(state);
    compound.match_keys().hash(state);
    for part in parts {
        std::mem::discriminant(part).hash(state);
        match part {
            Part::Cast(spelling, from, to) => (spelling, from, to).hash(state),
            Part::Choice(condition) => condition.root().hash(state),
            Part::Fold(accumulator, item) => (accumulator, item).hash(state),
            Part::Match(_, declarations) => {
                declarations.len().hash(state);
                for declaration in declarations.iter() {
                    declaration.variant.hash(state);
                    declaration.bindings.len().hash(state);
                    for index in 0..declaration.bindings.len() {
                        declaration.binding_name(index).hash(state);
                    }
                }
            }
            Part::Atom(leaf) => leaf.hash(state),
            Part::Leaf(slot) => SlotKey::of(slot).hash(state),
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

fn producer_slot<'a>(producer: &WrittenProducerView<'a>) -> Option<SlotKey<'a>> {
    Some(match *producer {
        WrittenProducerView::Read(read) => SlotKey::Read(read),
        WrittenProducerView::Address(address, class) => SlotKey::Address(address, class),
        WrittenProducerView::MixedCall(_) => return None,
        WrittenProducerView::Binary(binary) => SlotKey::Binary(binary),
        WrittenProducerView::Word(slot) => SlotKey::of(slot),
        WrittenProducerView::IntegerConversion(value, format) => {
            SlotKey::IntegerConversion(value, format)
        }
    })
}

fn same_scalar(left: &RetainedScalarKey<'_>, right: &RetainedScalarKey<'_>) -> bool {
    use RetainedScalarKey as K;
    match (left, right) {
        (K::Root(left), K::Root(right)) => left == right,
        (K::Machine(left_carrier, left), K::Machine(right_carrier, right)) => {
            left_carrier == right_carrier
                && match (left, right) {
                    (
                        WrittenProducerView::MixedCall(left),
                        WrittenProducerView::MixedCall(right),
                    ) => left == right,
                    _ => match (producer_slot(left), producer_slot(right)) {
                        (Some(left), Some(right)) => left == right,
                        _ => false,
                    },
                }
        }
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
        K::Machine(carrier, producer) => {
            carrier.hash(state);
            match producer {
                WrittenProducerView::MixedCall(call) => call.hash(state),
                _ => producer_slot(producer)
                    .expect("a written producer other than a call is a slot")
                    .hash(state),
            }
        }
        K::PointerInteger(numeric, pointer, kind) => {
            pointer.hash(state);
            kind.hash(state);
            ScalarKey(numeric).hash(state);
        }
        K::Value(_, key) => key.hash(state),
    }
}
