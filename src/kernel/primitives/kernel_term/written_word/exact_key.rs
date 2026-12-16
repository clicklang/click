//! Exact written serialization identity for reads and cast chains.
//! This key never decides which read or operand producer an operation uses.
use super::exact_call::ExactCallKey;
use super::*;
use crate::kernel::primitives::descriptor_values::{
    RetainedArithmeticWord, RetainedConditionalWord, RetainedMatchWord,
};
use std::borrow::Cow;
use std::cmp::Ordering;
use std::sync::Arc;

pub(super) const MIXED_CALL_RANK: isize = 7;
pub(super) const READ_RANK: isize = 9;
const ADDRESS_RANK: isize = 10;
const INTEGER_CONVERSION_RANK: isize = 11;
const BOOL_CAST_RANK: isize = 17;
pub(super) const CAST_RANK: isize = 12;
const APPLICATION_COUNT_RANK: isize = 19;
const FLOAT_ARITHMETIC_RANK: isize = 13;

#[derive(Clone, Debug)]
pub(in crate::kernel::primitives) enum ExactWrittenKey<'a> {
    Word(WrittenOperandLeaf),
    Read(Load, LoadKind),
    Cast(Cow<'a, ExactCastKey>),
    Call(Cow<'a, ExactCallKey>),
    ProjectedAddress(Address),
    BooleanCast(MachineIntegerType, StoredConditionTerm),
    ApplicationCount(SharedPureApplication),
    FloatArithmetic(StoredFloatArithmetic),
    IntegerConversion(SharedIntegerTerm, MachineIntegerType),
    MixedCall(ExactMixedCallKey),
    Conditional(Arc<RetainedConditionalWord>),
    Match(Arc<RetainedMatchWord>),
}

#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(in crate::kernel::primitives) struct ExactMixedCallKey {
    name: String,
    arguments: Arc<[PureFunctionArgument]>,
}

impl ExactMixedCallKey {
    fn accepts_argument(argument: &PureFunctionArgument) -> bool {
        // The captured argument keeps its own declared sort and envelope.
        // A complete pointer word still needs its separate checked carrier.
        !matches!(
            argument,
            PureFunctionArgument::Value(ProgramValue::PointerInteger(_))
        )
    }

    fn for_written_arguments(name: &str, arguments: &[PureFunctionArgument]) -> Option<Self> {
        arguments.iter().all(Self::accepts_argument).then(|| Self {
            name: name.into(),
            arguments: arguments.into(),
        })
    }

    fn for_slots(call: &WrittenMixedCall) -> Option<Self> {
        let (name, slots) = call.parts();
        Self::for_inputs(name, slots.iter().map(ApplicationSlot::view))
    }

    pub(super) fn for_inputs<'a>(
        name: &str,
        inputs: impl Iterator<Item = ApplicationArgumentView<'a>>,
    ) -> Option<Self> {
        let arguments = inputs
            .map(|input| match input {
                ApplicationArgumentView::Descriptor(argument)
                    if Self::accepts_argument(argument) =>
                {
                    Some(argument.clone())
                }
                ApplicationArgumentView::Scalar(producer) if !producer.is_pointer_integer() => {
                    // A selected read has its own point and kind. Reuse the
                    // slot's read even when it has no arithmetic leaf spelling.
                    if let Some((format, read)) = producer.written_machine_read() {
                        return Some(PureFunctionArgument::from(
                            SharedMachineIntegerTerm::registered_read_observation(format, &read),
                        ));
                    }
                    // Wide slots keep the supplied descriptor, including the
                    // producer of a nested call. Read it without opening output.
                    if let Some((format, root)) = producer
                        .stored_native_value()
                        .and_then(ProgramValue::written_integer_root)
                        && let Some(word) =
                            SharedMachineIntegerTerm::from_shared(format, root.clone())
                    {
                        return Some(PureFunctionArgument::from(word));
                    }
                    if let Some(word) = producer.retained_uint64_payload() {
                        return Some(PureFunctionArgument::from(ProgramValue::UInt64(word)));
                    }
                    // The boxed machine producer retains its written root,
                    // so reading an admitted leaf need not open slot output.
                    Self::for_root(producer.root()?)
                }
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self {
            name: name.into(),
            arguments,
        })
    }

    /// A numeric conversion of a Click float call retains each argument
    /// with the carrier chosen by the caller.
    fn for_float_call(call: &KernelFloatCall) -> Option<Self> {
        let arguments = call
            .arguments
            .iter()
            .zip(&call.shared_machine_arguments)
            .map(|(root, carrier)| {
                if let Some(carrier) = carrier {
                    return Some(PureFunctionArgument::from(carrier.clone()));
                }
                if let Some(view) = FloatOperandView::from_shared(root) {
                    return Some(PureFunctionArgument::from(
                        view.format().retain(root.clone()),
                    ));
                }
                if let KernelType::Program(ty) = root.ty()
                    && let Some(format) = MachineIntegerType::from_program_type(*ty)
                {
                    return crate::kernel::wrap_machine_root(format, root)
                        .map(PureFunctionArgument::from);
                }
                Self::for_root(root)
            })
            .collect::<Option<_>>()?;
        Some(Self {
            name: call.name.clone(),
            arguments,
        })
    }

    fn for_roots(name: &str, arguments: &[KernelTerm]) -> Option<Self> {
        // Admit children before selecting a call. A shared subexpression
        // is visited once, even if it supplies both arguments at every level.
        let mut written = std::collections::HashMap::new();
        let mut pending = arguments
            .iter()
            .rev()
            .map(|root| (root, false))
            .collect::<Vec<_>>();
        while let Some((root, children_ready)) = pending.pop() {
            if written.contains_key(root) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let argument = if let KernelTermNode::Call { name, arguments } = root.node()
                && root.ty() == &KernelType::Program(ProgramType::UInt64)
            {
                if !children_ready && !arguments.is_empty() {
                    pending.push((root, true));
                    pending.extend(arguments.iter().rev().map(|child| (child, false)));
                    continue;
                }
                if !root.mentions_binder() && root.is_shared_machine_operand() {
                    root.call_identity_with_inputs(Some(&written));
                }
                // The selected inputs came from this root. Recomputing its
                // exact key here would re-enter this walk on each child.
                if let Some(argument) =
                    PureFunctionArgument::selected_machine_input(MachineIntegerType::UInt64, root)
                {
                    argument
                } else {
                    let key = Self {
                        name: name.clone(),
                        arguments: arguments
                            .iter()
                            .map(|child| written.get(child).cloned())
                            .collect::<Option<_>>()?,
                    };
                    PureFunctionArgument::Value(ProgramValue::UInt64(
                        RetainedUInt64::from_keyed_mixed_call(
                            root.clone(),
                            ExactWrittenKey::MixedCall(key),
                        ),
                    ))
                }
            } else {
                Self::for_root(root)?
            };
            written.insert(root, argument);
        }
        Some(Self {
            name: name.into(),
            arguments: arguments
                .iter()
                .map(|root| written.get(root).cloned())
                .collect::<Option<_>>()?,
        })
    }

    pub(super) fn hash_argument_root(root: &KernelTerm, state: &mut impl Hasher) {
        use crate::kernel::execution_value::storage_keys::ArgumentKey;
        if let Some(scalar) = root.written_scalar_slot() {
            scalar.hash_scalar_argument(state);
        } else if let Some(argument) = root.written_argument() {
            argument.hash(state);
        } else if let KernelType::Program(ty) = root.ty()
            && MachineIntegerType::from_program_type(*ty).is_some()
        {
            ArgumentKey::shared(root).hash(state);
        } else if let Some(view) = FloatOperandView::from_shared(root) {
            PureFunctionArgument::hash_program_input(&view.format().retain(root.clone()), state);
        } else {
            Self::for_root(root)
                .expect("non-machine argument field")
                .hash(state);
        }
    }

    fn for_root(root: &KernelTerm) -> Option<PureFunctionArgument> {
        // Complete pointer integers are outside this key. Leave their evidence
        // on the slot for structural hashing, even at a UInt64 use site.
        if root
            .written_scalar_slot()
            .is_some_and(|slot| slot.is_pointer_integer())
        {
            return None;
        }
        if let Some(argument) = root.written_argument() {
            return Self::accepts_argument(argument).then(|| argument.clone());
        }
        if root.ty() == &KernelType::Program(ProgramType::UInt64) {
            return Some(PureFunctionArgument::from(ProgramValue::UInt64(
                RetainedUInt64::from_exact_root(root)?,
            )));
        }
        if let Some(value) = root.boolean_value() {
            return Some(PureFunctionArgument::from(value));
        }
        if let Some(pointer) = root.pointer_payload() {
            return Some(PureFunctionArgument::from(ProgramValue::Pointer(
                pointer.export().ok()?,
            )));
        }
        if let KernelTermNode::ArrayReference {
            point,
            pointer,
            element_type,
        } = root.node()
        {
            return Some(PureFunctionArgument::ArrayRef {
                point: point.clone(),
                pointer: ProgramValue::Pointer(pointer.pointer_payload()?.export().ok()?),
                element_type: *element_type,
            });
        }
        if let KernelTermNode::ProgramParameter { operand } = root.node()
            && matches!(operand.node(), KernelTermNode::Variable(_))
        {
            return Some(PureFunctionArgument::from(
                operand.algebraic_native_value()?.clone(),
            ));
        }
        if let Some(view) = FloatOperandView::from_shared(root) {
            match root.node() {
                KernelTermNode::FloatBinary { .. }
                | KernelTermNode::FloatNegate { .. }
                | KernelTermNode::FloatLiteral { .. }
                | KernelTermNode::Variable(_)
                | KernelTermNode::ImportedScalar(_) => {}
                _ => return None,
            }
            return Some(PureFunctionArgument::from(
                view.format().retain(root.clone()),
            ));
        }
        if let KernelType::Program(ty) = root.ty()
            && let Some(format) = MachineIntegerType::from_program_type(*ty)
        {
            // A boxed machine argument is a leaf or an admitted operator.
            // Keep its selected children when constructing the call key.
            match root.node() {
                KernelTermNode::MachineLiteral(_) | KernelTermNode::ThreadHandle(_) => {}
                KernelTermNode::Variable(_) if root.is_machine_variable() => {}
                KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. } => {
                    RetainedArithmeticWord::from_cast_source(root.clone()).ok()?;
                }
                _ => return None,
            }
            return crate::kernel::wrap_machine_root(format, root).map(PureFunctionArgument::from);
        }
        if root.ty() == &KernelType::Integer {
            return Some(PureFunctionArgument::Integer(SharedIntegerTerm::from_root(
                root.clone(),
            )));
        }
        AlgebraicArgument::is_root_argument(root)
            .then(|| PureFunctionArgument::Algebraic(AlgebraicArgument::from_root(root.clone())))
    }
}

impl Hash for ExactMixedCallKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        MIXED_CALL_RANK.hash(state);
        self.name.hash(state);
        self.arguments.hash(state);
    }
}

#[derive(Clone, Debug)]
pub(in crate::kernel::primitives) struct ExactCastKey {
    casts: Box<[(MachineCastSpelling, MachineIntegerType, MachineIntegerType)]>,
    leaf: ExactLeaf,
}

#[derive(Clone, Debug)]
enum ExactLeaf {
    Word(WrittenOperandLeaf),
    Read(Load, LoadKind),
    Call(ExactCallKey),
    MixedCall(ExactMixedCallKey),
    Arithmetic(RetainedArithmeticWord),
    Scalar(Box<ExactWrittenKey<'static>>),
}

impl ExactLeaf {
    fn rank(&self) -> isize {
        match self {
            Self::Word(leaf) => written_leaf_rank(leaf),
            Self::Read(..) => READ_RANK,
            Self::Call(key) => key.rank(),
            Self::MixedCall(_) => MIXED_CALL_RANK,
            Self::Arithmetic(word) => word.rank(),
            Self::Scalar(atom) => atom.rank(),
        }
    }

    fn compare(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Word(left), Self::Word(right)) => left.cmp(right),
            (Self::Read(left, a), Self::Read(right, b)) => (left, a).cmp(&(right, b)),
            (Self::Call(left), Self::Call(right)) => left.compare(right),
            (Self::MixedCall(left), Self::MixedCall(right)) => left.cmp(right),
            (Self::Arithmetic(left), Self::Arithmetic(right)) => left.cmp(right),
            (Self::Scalar(left), Self::Scalar(right)) => left.cmp(right),
            _ => self.rank().cmp(&other.rank()),
        }
    }

    fn hash(&self, state: &mut impl Hasher) {
        match self {
            Self::Word(leaf) => leaf.hash(state),
            Self::Read(load, kind) => hash_read(load, kind, state),
            Self::Call(call) => call.hash(state),
            Self::MixedCall(call) => call.hash(state),
            Self::Arithmetic(word) => word.hash(state),
            Self::Scalar(atom) => atom.hash(state),
        }
    }

    fn from_native(word: &OldMachineTerm) -> Option<Self> {
        match word {
            OldMachineTerm::MemoryLoad(read) => {
                let (load, kind) = read.identity();
                Some(Self::Read(load, kind))
            }
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                ExactCallKey::from_native(name, arguments).map(Self::Call)
            }
            OldMachineTerm::ClickFunctionApplication {
                name, arguments, ..
            } => ExactMixedCallKey::for_written_arguments(name, arguments).map(Self::MixedCall),
            OldMachineTerm::RetainedBinary {
                format,
                op,
                left,
                right,
            } => {
                let root = KernelTerm::machine_binary_shared(
                    *format,
                    *op,
                    [left.root().clone(), right.root().clone()],
                );
                RetainedArithmeticWord::from_cast_source(root)
                    .ok()
                    .map(Self::Arithmetic)
            }
            OldMachineTerm::RetainedUnary(unary) => {
                RetainedArithmeticWord::from_cast_source(unary.root().clone())
                    .ok()
                    .map(Self::Arithmetic)
            }
            OldMachineTerm::IntegerAddress(address, _) => Some(Self::Scalar(Box::new(
                ExactWrittenKey::ProjectedAddress(address.as_ref().clone()),
            ))),
            OldMachineTerm::IntegerToMachine { value, destination } => {
                Some(Self::Scalar(Box::new(ExactWrittenKey::IntegerConversion(
                    value.clone(),
                    *destination,
                ))))
            }
            word => WrittenOperandLeaf::from_word(word).map(Self::Word),
        }
    }
}

fn written_leaf_rank(leaf: &WrittenOperandLeaf) -> isize {
    match leaf {
        WrittenOperandLeaf::Literal(_) => 0,
        WrittenOperandLeaf::Variable(_) => 1,
        WrittenOperandLeaf::Shared(_) => 18,
    }
}

fn hash_read(load: &Load, kind: &LoadKind, state: &mut impl Hasher) {
    READ_RANK.hash(state);
    // ReadPoint has no hash writes. LoadCell delegates its traits to Load.
    load.hash(state);
    kind.hash(state);
}

impl ExactCastKey {
    pub(super) fn from_parts(parts: &[WrittenCompoundPart]) -> Option<Self> {
        let (terminal, chain) = parts.split_last()?;
        let leaf = match terminal {
            WrittenCompoundPart::Atom(leaf) => ExactLeaf::Word(leaf.clone()),
            WrittenCompoundPart::Leaf(WrittenWordSlot::Read(read, _)) => {
                let (load, kind) = read.identity();
                ExactLeaf::Read(load, kind)
            }
            WrittenCompoundPart::Leaf(WrittenWordSlot::Call(call)) => {
                ExactLeaf::Call(call.exact_key()?.clone())
            }
            WrittenCompoundPart::Leaf(WrittenWordSlot::MixedCall(call)) => {
                ExactLeaf::MixedCall(ExactMixedCallKey::for_slots(call)?)
            }
            WrittenCompoundPart::Leaf(
                slot @ (WrittenWordSlot::Address(..) | WrittenWordSlot::IntegerConversion(..)),
            ) => ExactLeaf::Scalar(Box::new(owned_atom_from_slot(slot)?)),
            WrittenCompoundPart::Leaf(WrittenWordSlot::Produced(producer)) => {
                ExactLeaf::Arithmetic(
                    RetainedArithmeticWord::from_cast_source(producer.root()?.clone()).ok()?,
                )
            }
            _ => return None,
        };
        let casts = chain
            .iter()
            .map(|part| match part {
                WrittenCompoundPart::Cast(spelling, from, to) => Some((*spelling, *from, *to)),
                _ => None,
            })
            .collect::<Option<_>>()?;
        Some(Self { casts, leaf })
    }

    fn compare(&self, other: &Self) -> Ordering {
        for (left, right) in self.casts.iter().zip(&other.casts) {
            let order = left.0.cmp(&right.0);
            if !order.is_eq() {
                return order;
            }
        }
        match self.casts.len().cmp(&other.casts.len()) {
            Ordering::Less => self.leaf.rank().cmp(&CAST_RANK),
            Ordering::Greater => CAST_RANK.cmp(&other.leaf.rank()),
            Ordering::Equal => self.leaf.compare(&other.leaf).then_with(|| {
                // The written cast orders its child before its formats.
                let formats = |&(_, from, to)| (from, to);
                self.casts
                    .iter()
                    .rev()
                    .map(formats)
                    .cmp(other.casts.iter().rev().map(formats))
            }),
        }
    }

    fn hash(&self, state: &mut impl Hasher) {
        for (spelling, _, _) in &self.casts {
            CAST_RANK.hash(state);
            spelling.hash(state);
        }
        self.leaf.hash(state);
        for (_, from, to) in self.casts.iter().rev() {
            from.hash(state);
            to.hash(state);
        }
    }
}

impl<'a> ExactWrittenKey<'a> {
    pub(in crate::kernel::primitives) fn from_slot(slot: &'a WrittenWordSlot) -> Option<Self> {
        match slot {
            WrittenWordSlot::Read(read, _) => {
                let (load, kind) = read.identity();
                Some(Self::Read(load, kind))
            }
            WrittenWordSlot::Compound(compound) => compound
                .exact_cast_key()
                .map(|key| ExactWrittenKey::Cast(Cow::Borrowed(key))),
            _ => None,
        }
    }

    pub(in crate::kernel::primitives) fn mixed_call(
        name: &str,
        arguments: &[PureFunctionArgument],
    ) -> Option<Self> {
        ExactMixedCallKey::for_written_arguments(name, arguments).map(Self::MixedCall)
    }

    pub(in crate::kernel::primitives) fn from_native(word: &OldMachineTerm) -> Option<Self> {
        if let OldMachineTerm::PureFunctionApplication { name, arguments } = word {
            return ExactCallKey::from_native(name, arguments)
                .map(|key| Self::Call(Cow::Owned(key)));
        }
        owned_atom_from_native(word)
    }
}

pub(super) fn owned_atom_from_native(
    mut word: &OldMachineTerm,
) -> Option<ExactWrittenKey<'static>> {
    use ExactWrittenKey as Key;
    if let OldMachineTerm::MemoryLoad(read) = word {
        let (load, kind) = read.identity();
        return Some(Key::Read(load, kind));
    }
    if let OldMachineTerm::ClickFunctionApplication {
        name, arguments, ..
    } = word
    {
        return Key::mixed_call(name, arguments);
    }
    if let OldMachineTerm::FloatArithmetic(operation) = word {
        return Some(Key::FloatArithmetic(operation.clone()));
    }
    if !matches!(word, OldMachineTerm::Cast { .. }) {
        return WrittenOperandLeaf::from_word(word).map(Key::Word);
    }
    let mut casts = Vec::new();
    while let OldMachineTerm::Cast {
        spelling,
        value,
        from,
        to,
    } = word
    {
        casts.push((*spelling, *from, *to));
        word = value;
    }
    Some(Key::Cast(Cow::Owned(ExactCastKey {
        casts: casts.into_boxed_slice(),
        leaf: ExactLeaf::from_native(word)?,
    })))
}
pub(super) fn owned_atom_from_slot(slot: &WrittenWordSlot) -> Option<ExactWrittenKey<'static>> {
    match slot {
        WrittenWordSlot::Leaf(leaf, ..) => Some(ExactWrittenKey::Word(leaf.clone())),
        WrittenWordSlot::MixedCall(call) => {
            ExactMixedCallKey::for_slots(call).map(ExactWrittenKey::MixedCall)
        }
        WrittenWordSlot::Address(address, ..) => {
            Some(ExactWrittenKey::ProjectedAddress(address.as_ref().clone()))
        }
        WrittenWordSlot::IntegerConversion(value, destination, _) => Some(
            ExactWrittenKey::IntegerConversion(value.clone(), *destination),
        ),
        WrittenWordSlot::Float(root) => float_argument_key(root),
        _ => match ExactWrittenKey::from_slot(slot)? {
            ExactWrittenKey::Read(load, kind) => Some(ExactWrittenKey::Read(load, kind)),
            ExactWrittenKey::Cast(key) => Some(ExactWrittenKey::Cast(Cow::Owned(key.into_owned()))),
            _ => None,
        },
    }
}

/// A floating argument of a numeric conversion. A literal's written
/// carrier, a read's load identity and a variable's declaration determine
/// their exact order and hash, independent of the result's signedness.
pub(super) fn float_argument_key(root: &KernelTerm) -> Option<ExactWrittenKey<'static>> {
    use ExactWrittenKey as Key;
    match root.node() {
        KernelTermNode::FloatLiteral { carrier, bits } => {
            Some(Key::Word(WrittenOperandLeaf::Literal(SharedMachineLeaf(
                KernelTerm::written_machine_literal(*carrier, *bits),
            ))))
        }
        KernelTermNode::Variable(_) => Some(Key::Word(WrittenOperandLeaf::Variable(
            RetainedMachineVariable(root.clone()),
        ))),
        KernelTermNode::FloatRead(read) => {
            let kind = FloatOperandView::from_shared(root)?.format().load_kind();
            let (load, kind) = read.written_read(kind).identity();
            Some(Key::Read(load, kind))
        }
        KernelTermNode::FloatNegate { .. } | KernelTermNode::FloatBinary { .. } => {
            Some(Key::FloatArithmetic(StoredFloatArithmetic::from_root(root)))
        }
        KernelTermNode::FloatCall(call) => {
            ExactMixedCallKey::for_float_call(call).map(Key::MixedCall)
        }
        _ => None,
    }
}

pub(in crate::kernel::primitives) fn owned_atom_from_root(
    mut root: &KernelTerm,
) -> Option<ExactWrittenKey<'static>> {
    let mut casts = Vec::new();
    while let KernelTermNode::MachineCast {
        encoding,
        source,
        destination,
        operand,
    } = root.node()
    {
        casts.push((*encoding, *source, *destination));
        root = operand;
    }
    if !casts.is_empty()
        && matches!(
            root.node(),
            KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
        )
    {
        let leaf =
            ExactLeaf::Arithmetic(RetainedArithmeticWord::from_cast_source(root.clone()).ok()?);
        return Some(ExactWrittenKey::Cast(Cow::Owned(ExactCastKey {
            casts: casts.into_boxed_slice(),
            leaf,
        })));
    }
    let atom = match root.node() {
        KernelTermNode::MachineLiteral(_) => {
            ExactWrittenKey::Word(WrittenOperandLeaf::Literal(SharedMachineLeaf(root.clone())))
        }
        KernelTermNode::Variable(_) if root.is_machine_variable() => ExactWrittenKey::Word(
            WrittenOperandLeaf::Variable(RetainedMachineVariable(root.clone())),
        ),
        KernelTermNode::ThreadHandle(_) => {
            ExactWrittenKey::Word(WrittenOperandLeaf::Shared(SharedMachineLeaf(root.clone())))
        }
        KernelTermNode::IntegerAddress { address, .. } => {
            ExactWrittenKey::ProjectedAddress(address.written().ok()?.clone())
        }
        // An owned read interned as its typed descriptor keys by the read
        // its written slot would hold.
        KernelTermNode::MemoryLoad { .. } => {
            let read = root.owned_integer_read()?;
            let (load, kind) = read.borrowed_identity();
            ExactWrittenKey::Read(load.clone(), kind)
        }
        KernelTermNode::FloatConvert {
            source,
            destination,
            ..
        } if KernelFloatType::from_program_type(*source).is_some()
            && MachineIntegerType::from_program_type(*destination).is_some() =>
        {
            ExactWrittenKey::Call(Cow::Owned(ExactCallKey::from_conversion(root)?))
        }
        KernelTermNode::IntegerToMachine {
            destination,
            operand,
        } => ExactWrittenKey::IntegerConversion(
            SharedIntegerTerm::from_root(operand.clone()),
            *destination,
        ),
        KernelTermNode::Call { name, arguments } => {
            ExactWrittenKey::MixedCall(ExactMixedCallKey::for_roots(name, arguments)?)
        }
        node @ KernelTermNode::WrittenMachine(_) => {
            if let Some(ExactWrittenKey::Call(key)) = node.exact_written_call_key() {
                ExactWrittenKey::Call(Cow::Owned(key.into_owned()))
            } else {
                owned_atom_from_slot(node.written_word_slot()?)?
            }
        }
        _ => return None,
    };
    if casts.is_empty() {
        return Some(atom);
    }
    let leaf = match atom {
        ExactWrittenKey::Word(leaf) => ExactLeaf::Word(leaf),
        ExactWrittenKey::Read(load, kind) => ExactLeaf::Read(load, kind),
        ExactWrittenKey::Call(key) => ExactLeaf::Call(key.into_owned()),
        ExactWrittenKey::MixedCall(call) => ExactLeaf::MixedCall(call),
        atom @ (ExactWrittenKey::ProjectedAddress(_) | ExactWrittenKey::IntegerConversion(..)) => {
            ExactLeaf::Scalar(Box::new(atom))
        }
        ExactWrittenKey::Cast(key) => {
            casts.extend_from_slice(&key.casts);
            key.into_owned().leaf
        }
        _ => return None,
    };
    Some(ExactWrittenKey::Cast(Cow::Owned(ExactCastKey {
        casts: casts.into_boxed_slice(),
        leaf,
    })))
}

impl ExactWrittenKey<'_> {
    pub(in crate::kernel::primitives) fn rank(&self) -> isize {
        match self {
            Self::Word(leaf) => written_leaf_rank(leaf),
            Self::Read(..) => READ_RANK,
            Self::MixedCall(_) => MIXED_CALL_RANK,
            Self::Cast(_) => CAST_RANK,
            Self::Call(key) => key.rank(),
            Self::Conditional(_) => RetainedConditionalWord::RANK,
            Self::Match(_) => RetainedMatchWord::RANK,
            Self::ProjectedAddress(_) => ADDRESS_RANK,
            Self::BooleanCast(..) => BOOL_CAST_RANK,
            Self::ApplicationCount(_) => APPLICATION_COUNT_RANK,
            Self::FloatArithmetic(_) => FLOAT_ARITHMETIC_RANK,
            Self::IntegerConversion(..) => INTEGER_CONVERSION_RANK,
        }
    }
}

impl Ord for ExactWrittenKey<'_> {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Read(left, a), Self::Read(right, b)) => (left, a).cmp(&(right, b)),
            (Self::MixedCall(left), Self::MixedCall(right)) => left.cmp(right),
            (Self::Cast(left), Self::Cast(right)) => left.compare(right),
            (Self::Call(left), Self::Call(right)) => left.compare(right),
            (Self::Conditional(left), Self::Conditional(right)) => left.cmp(right),
            (Self::Match(left), Self::Match(right)) => left.cmp(right),
            (Self::Word(left), Self::Word(right)) => left.cmp(right),
            (Self::ProjectedAddress(left), Self::ProjectedAddress(right)) => left.cmp(right),
            (Self::BooleanCast(a, left), Self::BooleanCast(b, right)) => (a, left).cmp(&(b, right)),
            (Self::ApplicationCount(left), Self::ApplicationCount(right)) => left.cmp(right),
            (Self::FloatArithmetic(left), Self::FloatArithmetic(right)) => left.cmp(right),
            (Self::IntegerConversion(left, a), Self::IntegerConversion(right, b)) => {
                (left, a).cmp(&(right, b))
            }
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for ExactWrittenKey<'_> {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Eq for ExactWrittenKey<'_> {}
impl PartialEq for ExactWrittenKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Hash for ExactWrittenKey<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Self::Word(leaf) => leaf.hash(state),
            Self::Read(load, kind) => hash_read(load, kind, state),
            Self::MixedCall(call) => call.hash(state),
            Self::Cast(key) => key.hash(state),
            Self::Call(key) => key.hash(state),
            Self::Conditional(key) => key.hash(state),
            Self::Match(key) => key.hash(state),
            Self::ProjectedAddress(address) => {
                ADDRESS_RANK.hash(state);
                address.hash(state);
            }
            Self::BooleanCast(format, guard) => {
                BOOL_CAST_RANK.hash(state);
                format.hash(state);
                guard.hash(state);
            }
            Self::ApplicationCount(application) => {
                APPLICATION_COUNT_RANK.hash(state);
                application.hash(state);
            }
            Self::FloatArithmetic(operation) => {
                FLOAT_ARITHMETIC_RANK.hash(state);
                operation.hash(state);
            }
            Self::IntegerConversion(value, destination) => {
                INTEGER_CONVERSION_RANK.hash(state);
                value.hash(state);
                destination.hash(state);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::VerificationSession;

    #[derive(Default)]
    struct HashWrites(Vec<Vec<u8>>);

    impl Hasher for HashWrites {
        fn write(&mut self, bytes: &[u8]) {
            self.0.push(bytes.to_vec());
        }

        fn finish(&self) -> u64 {
            0
        }
    }

    fn hash_writes(value: &impl Hash) -> Vec<Vec<u8>> {
        let mut writes = HashWrites::default();
        value.hash(&mut writes);
        writes.0
    }

    #[test]
    fn predicate_word_calls_keep_nested_cast_and_fold_hash_fields() {
        use crate::kernel::{
            MachineIntegerType::{Int32, UInt32},
            test_terms as roots,
        };
        let _session = VerificationSession::enter();
        let [acc, item] = [Variable(719_087), Variable(719_088)];
        let fold = roots::int32_range_fold(
            acc,
            item,
            [
                roots::int32_literal(0),
                roots::int32_literal(3),
                roots::int32_literal(7),
                roots::machine_variable(Int32, acc),
            ],
        );
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            Int32,
            UInt32,
            fold.clone(),
        );
        let call = roots::word_call(UInt32, "nested_word", vec![cast.clone()]);
        let constant = |bits: u128| (0isize, Int32, bits);
        let inner = (
            5isize,
            constant(0),
            constant(3),
            constant(7),
            acc,
            item,
            (1isize, acc),
        );
        let outer = (12isize, MachineCastSpelling::Generic, inner, Int32, UInt32);
        let before = KernelTermExport::machine_export_count();
        for (root, fields) in [
            (&cast, hash_writes(&outer)),
            (&call, hash_writes(&(6isize, "nested_word", [outer]))),
        ] {
            let word = PredicateWord::from_operand(MachineOperandView::Shared(root));
            assert_eq!(hash_writes(&word), fields);
            assert!(!root.has_cached_machine_leaf());
        }
        assert!(!fold.has_cached_machine_leaf());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn predicate_mixed_hash_keeps_pointer_integer_evidence_without_projecting_slots() {
        use crate::kernel::{PointerIntegerKind, PointerIntegerValue, test_terms as roots};
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let word = PureFunctionArgument::from(ProgramValue::PointerInteger(PointerIntegerValue {
            numeric: Box::new(ProgramValue::uint64_literal(17)),
            pointer: Box::new(Pointer::new(
                Address::symbolic(Variable(719_089)),
                ProgramType::Int32Pointer,
            )),
            kind: PointerIntegerKind::unchanged_word(),
        }));
        let arguments = [
            word,
            PureFunctionArgument::from(roots::int32_literal_value(21)),
        ];
        let name = "keeps_complete_pointer";
        let application = SharedPureApplication::slot_fixture(
            name.into(),
            &[
                crate::kernel::ApplicationSlot::new(arguments[0].clone()),
                crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_literal_value(21)),
            ],
        );
        let root = KernelTermImport::for_exact_field_inputs().machine_call(format, &application);
        let ordinary = KernelTermImport::default().machine_call(format, &application);
        assert!(!application.has_written_scalar_argument_output(0));
        assert!(
            !application
                .written_scalar_argument(0)
                .unwrap()
                .has_pointer_integer_output()
        );
        let written = roots::written_mixed_slots(
            format,
            name,
            [
                crate::kernel::ApplicationSlot::new(arguments[0].clone()),
                crate::kernel::ApplicationSlot::scalar_fixture(roots::int32_literal_value(21)),
            ],
            DeclaredResultType::int32(),
        );
        let before = KernelTermExport::machine_export_count();
        let expected = hash_writes(&(7isize, name, arguments));
        for input in [&root, &ordinary, &written] {
            let predicate = PredicateWord::from_operand(MachineOperandView::Shared(input));
            assert_eq!(hash_writes(&predicate), expected);
            assert!(!input.has_cached_machine_leaf());
        }
        let call = written.node().written_word_mixed_call().unwrap();
        assert!(!call.has_native_output());
        assert!(call.parts().1.iter().all(|slot| matches!(slot,
            ApplicationSlot::Scalar { producer, output } if output.get().is_none()
                && !producer.has_pointer_integer_output())));
        assert!(!application.has_native_call_output());
        assert!(!application.has_written_scalar_argument_output(0));
        assert!(!application.has_written_scalar_argument_output(1));
        assert!(
            !application
                .written_scalar_argument(0)
                .unwrap()
                .has_pointer_integer_output()
        );
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn retained_uint64_conditional_matches_written_order_and_hash() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let guard = StoredConditionTerm::variable(Variable(719_015));
        use crate::kernel::test_terms::{machine_if, uint64_literal};
        let roots = [(7, 13), (13, 7)]
            .map(|(yes, no)| machine_if(&guard, uint64_literal(yes), uint64_literal(no)));
        let exports = KernelTermExport::machine_export_count();
        let values = roots
            .each_ref()
            .map(|root| RetainedUInt64::from_exact_root(root).expect("conditional"));
        assert_eq!(values[0].cmp(&values[1]), Ordering::Less);
        assert_ne!(values[0], values[1]);
        for ((yes, no), value) in [(7u128, 13u128), (13, 7)].into_iter().zip(&values) {
            let fields = (4isize, &guard, (0isize, format, yes), (0isize, format, no));
            assert_eq!(hash_writes(&fields), hash_writes(value));
            let root = value.operand_root();
            assert_eq!(
                hash_writes(&fields),
                hash_writes(&PredicateWord::Root(root))
            );
            assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
            assert_eq!(RetainedUInt64::from_exact_root(root).as_ref(), Some(value));
            assert!(!root.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn retained_uint64_match_matches_binding_order_and_hash_writes() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::UInt64)]);
        let ids = [Variable(719_016), Variable(719_017)];
        let exports = KernelTermExport::machine_export_count();
        let values = ids.map(|id| {
            let variable = crate::kernel::test_terms::uint64_var(id);
            let root = KernelMatch::test_arm(
                KernelTermImport::default().algebraic(&scrutinee),
                vec![variable.clone()],
                Default::default(),
                variable,
            )
            .into_term();
            RetainedUInt64::from_exact_root(&root).expect("bound match")
        });
        assert_ne!(values[0], values[1]);
        assert_eq!(values[0].cmp(&values[1]), Ordering::Less);
        for (id, value) in ids.into_iter().zip(&values) {
            let bindings = [AlgebraicValue::Program(format.symbolic_value(id))];
            let arms = [("Arm", bindings, (1isize, id))];
            assert_eq!(hash_writes(&(8isize, &scrutinee, arms)), hash_writes(value));
            let root = value.operand_root();
            assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
            assert_eq!(RetainedUInt64::from_exact_root(root).as_ref(), Some(value));
            assert!(!root.has_cached_native_argument());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn uint64_descriptor_read_keys_as_its_written_read_without_export() {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let reads = [997_571, 997_572].map(|variable| {
            WrittenMachineRead::named(
                point.clone().for_exact_read(),
                Box::new(Address::symbolic(Variable(variable))),
                LoadKind::Bits64,
            )
        });
        let values = reads
            .clone()
            .map(|read| RetainedUInt64::from_read(read).expect("registered UInt64"));
        let roots = values.each_ref().map(RetainedUInt64::operand_root);
        let others = [
            crate::kernel::test_terms::uint64_literal(3),
            crate::kernel::test_terms::uint64_var(Variable(997_573)),
        ];
        let exports = KernelTermExport::machine_export_count();
        let loads = reads.each_ref().map(|read| read.borrowed_identity().0);
        for (load, root) in loads.iter().zip(roots) {
            assert!(matches!(root.node(), KernelTermNode::MemoryLoad { .. }));
            let predicate = PredicateWord::Root(root);
            assert_eq!(
                hash_writes(&(9isize, load, LoadKind::Bits64)),
                hash_writes(&predicate)
            );
            for (right, other_root) in loads.iter().zip(roots) {
                assert_eq!(
                    predicate.cmp(&PredicateWord::Root(other_root)),
                    load.cmp(right)
                );
            }
            for other in &others {
                assert_eq!(
                    predicate.cmp(&PredicateWord::Root(other)),
                    Ordering::Greater
                );
                assert_eq!(PredicateWord::Root(other).cmp(&predicate), Ordering::Less);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for root in roots {
            assert!(!root.has_cached_machine_leaf());
        }
    }

    #[test]
    fn written_predicate_cast_and_read_keys_keep_field_order_and_producers_cold() {
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        use MachineIntegerType::{Int32, Int64, UInt32};
        use WrittenCompoundPart::{Atom, Cast, Leaf};
        let _session = VerificationSession::enter();
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let first = Address::symbolic(Variable(997_552));
        let second = Address::symbolic(Variable(997_553));
        let read = |at, cell: &Address, kind| {
            WrittenWordSlot::Read(
                WrittenMachineRead::named(at, Box::new(cell.clone()), kind),
                Default::default(),
            )
        };
        let exact = || read(point.clone().for_exact_read(), &first, LoadKind::Int32);
        let indexed = || {
            read(
                point.clone().for_indexed_cell_read(),
                &first,
                LoadKind::Int32,
            )
        };
        let generic = MachineCastSpelling::Generic;
        let extension = MachineCastSpelling::Int64From32;
        let literal = || {
            Atom(WrittenOperandLeaf::Literal(SharedMachineLeaf(
                int32_literal(17),
            )))
        };
        let shared = Atom(WrittenOperandLeaf::Shared(SharedMachineLeaf(
            int32_literal(17),
        )));
        let cast = |parts| {
            KernelTerm::from_written_word_slot(
                Int64,
                WrittenWordSlot::Compound(Arc::new(WrittenCompound::from_parts(parts))),
            )
        };
        let head = || Cast(generic, Int32, Int64);
        let operands = [
            cast(vec![head(), literal()]),
            cast(vec![head(), shared]),
            cast(vec![head(), Leaf(exact())]),
            cast(vec![head(), Leaf(indexed())]),
            cast(vec![
                head(),
                Leaf(read(
                    point.clone().for_exact_read(),
                    &first,
                    LoadKind::UInt32,
                )),
            ]),
            cast(vec![
                head(),
                Leaf(read(
                    point.clone().for_exact_read(),
                    &second,
                    LoadKind::Int32,
                )),
            ]),
            cast(vec![Cast(extension, Int32, Int64), literal()]),
            cast(vec![
                head(),
                head(),
                Atom(int32_variable(997_554).written_operand_leaf().unwrap()),
            ]),
            cast(vec![Cast(generic, UInt32, Int64), literal()]),
            KernelTerm::from_written_word_slot(Int64, exact()),
            KernelTerm::from_written_word_slot(Int64, indexed()),
        ];
        let predicates = operands.each_ref().map(PredicateWord::Root);
        let leaves = [
            int32_literal(1),
            int32_variable(997_556),
            KernelTerm::thread_handle(ThreadHandleId(71)),
        ];
        let selected = (
            9isize,
            Load::at(point.clone().for_exact_read(), &first),
            LoadKind::Int32,
        );
        let unsigned = (9isize, selected.1.clone(), LoadKind::UInt32);
        let other = (
            9isize,
            Load::at(point.clone().for_exact_read(), &second),
            LoadKind::Int32,
        );
        let literal_fields = (0isize, Int32, 17u128);
        let shared_fields = (18isize, Int32, 17u128);
        let inner = (12isize, generic, (1isize, Variable(997_554)), Int32, Int64);
        let fields = [
            hash_writes(&(12isize, generic, literal_fields, Int32, Int64)),
            hash_writes(&(12isize, generic, shared_fields, Int32, Int64)),
            hash_writes(&(12isize, generic, &selected, Int32, Int64)),
            hash_writes(&(12isize, generic, &selected, Int32, Int64)),
            hash_writes(&(12isize, generic, &unsigned, Int32, Int64)),
            hash_writes(&(12isize, generic, &other, Int32, Int64)),
            hash_writes(&(12isize, extension, literal_fields, Int32, Int64)),
            hash_writes(&(12isize, generic, inner, Int32, Int64)),
            hash_writes(&(12isize, generic, literal_fields, UInt32, Int64)),
            hash_writes(&selected),
            hash_writes(&selected),
        ];
        // Reads precede casts. Casts compare spelling, then the operand
        // (literal, read, nested cast, shared leaf), then format pairs.
        let order = [1, 7, 3, 3, 4, 5, 8, 6, 2, 0, 0];
        let keys = operands.each_ref().map(|root| {
            ExactWrittenKey::from_slot(root.node().written_word_slot().unwrap()).unwrap()
        });
        let exports = KernelTermExport::machine_export_count();
        assert_ne!(keys[0], keys[1]);
        let storage = |i: usize| {
            crate::kernel::execution_value::storage_keys::ScalarStorageKey::for_written_slot(
                operands[i].node().written_word_slot().unwrap(),
            )
        };
        assert_eq!(storage(0), storage(1));
        assert_eq!(storage(2), storage(3));
        assert_eq!(keys[2], keys[3]);
        assert_ne!(keys[2], keys[4]);
        assert_ne!(keys[2], keys[5]);
        for (i, predicate) in predicates.iter().enumerate() {
            assert_eq!(hash_writes(predicate), fields[i], "predicate {i}");
            assert_eq!(hash_writes(&keys[i]), fields[i], "key {i}");
            for (leaf, rank) in leaves.iter().zip([0isize, 1, 18]) {
                let leaf = PredicateWord::Root(leaf);
                let outer = if i < 9 { 12isize } else { 9 };
                assert_eq!(predicate.cmp(&leaf), outer.cmp(&rank));
                assert_eq!(leaf.cmp(predicate), rank.cmp(&outer));
            }
            for (j, other) in predicates.iter().enumerate() {
                let expected = order[i].cmp(&order[j]);
                assert_eq!(predicate.cmp(other), expected, "predicate {i} against {j}");
                assert_eq!(keys[i] == keys[j], expected.is_eq());
                assert_eq!(keys[i].cmp(&keys[j]), expected, "key {i} against {j}");
            }
        }
        for (root, exact) in [(&operands[2], true), (&operands[3], false)] {
            let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot() else {
                panic!("cast slot");
            };
            let [
                _,
                WrittenCompoundPart::Leaf(WrittenWordSlot::Read(read, output)),
            ] = compound.parts()
            else {
                panic!("read cast");
            };
            assert_eq!(read.written_read_parts().0.is_exact_read(), exact);
            assert!(output.get().is_none());
            assert!(!compound.has_native_output());
        }
        for (root, exact) in [(&operands[9], true), (&operands[10], false)] {
            let Some(crate::kernel::IntegerReadForm::Slot(read, output)) = root.integer_read_form()
            else {
                panic!("read slot");
            };
            assert_eq!(read.written_read_parts().0.is_exact_read(), exact);
            assert!(output.get().is_none());
        }
        assert_ne!(operands[2], operands[3]);
        assert_ne!(operands[9], operands[10]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    #[test]
    fn mixed_call_keys_keep_constructor_fields_and_array_points_on_their_selected_roots() {
        let _session = VerificationSession::enter();
        let mut constructor =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        constructor.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![AlgebraicValue::Program(
                crate::kernel::test_terms::int32_variable_value(997_691),
            )],
        };
        let term = KernelTermImport::default().algebraic(&constructor);
        let pointer = Pointer::new(
            Address::symbolic(Variable(997_692)),
            ProgramType::Int32Pointer,
        );
        let base = KernelTerm::shared_pointer_value(pointer.shared().clone());
        let point = crate::kernel::ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let array =
            |point| KernelTerm::shared_array_reference(point, base.clone(), ProgramType::Int32);
        let at_entry = array(Some(point));
        let timeless = array(None);
        let number: SharedIntegerTerm = IntegerTerm::constant_i64(13).into();
        let roots = [
            term.clone(),
            at_entry.clone(),
            number.root().clone(),
            base.clone(),
        ];
        let before = KernelTermExport::machine_export_count();
        let key = ExactMixedCallKey::for_roots("lookup", &roots).unwrap();
        let PureFunctionArgument::Algebraic(retained) = &key.arguments[0] else {
            panic!("constructor argument");
        };
        assert_eq!(retained.root(), Some(&term));
        let other = ExactMixedCallKey::for_roots(
            "lookup",
            &[term.clone(), timeless, number.root().clone(), base.clone()],
        )
        .unwrap();
        assert_ne!(key, other);
        let writes = hash_writes(&key);
        assert!(roots.iter().all(|root| !root.has_cached_native_argument()));
        assert_eq!(KernelTermExport::machine_export_count(), before);
        let mut export = KernelTermExport::default();
        let expected = roots.each_ref().map(|root| export.argument(root).unwrap());
        let written = ExactMixedCallKey::for_written_arguments("lookup", &expected).unwrap();
        assert_eq!(key, written);
        assert_eq!(writes, hash_writes(&written));
    }

    #[test]
    fn mixed_call_keys_preserve_the_selected_read_in_every_machine_slot() {
        use crate::kernel::{ExecutionState, test_terms as roots};

        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let exports = KernelTermExport::machine_export_count();
        let formats = [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt8,
            MachineIntegerType::Int16,
            MachineIntegerType::UInt16,
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
            MachineIntegerType::Int128,
            MachineIntegerType::UInt128,
        ];
        for format in formats {
            let mut keys = Vec::new();
            for variable in [Variable(1_099_397), Variable(1_099_398)] {
                let kind = LoadKind::of_type(format.program_type()).unwrap();
                let read = roots::read_root(
                    format,
                    point.clone().for_exact_read(),
                    Address::symbolic(variable),
                    kind,
                );
                let argument =
                    PureFunctionArgument::from(roots::machine_value(format, read.clone()));
                let expected =
                    ExactWrittenKey::mixed_call("read_key", std::slice::from_ref(&argument))
                        .unwrap();
                let value = ProgramValue::machine_call(
                    MachineIntegerType::UInt64,
                    "read_key".into(),
                    vec![argument],
                )
                .unwrap();
                let (_, root) = value.written_integer_root().unwrap();
                let call = root.node().written_word_mixed_call().unwrap();
                let actual = root.exact_written_scalar_atom().expect("selected read key");
                assert_eq!(actual, expected, "{format:?}");
                assert_eq!(hash_writes(&actual), hash_writes(&expected), "{format:?}");
                let held = roots::written_mixed_slots(
                    MachineIntegerType::UInt64,
                    "read_key",
                    [crate::kernel::ApplicationSlot::scalar_fixture(
                        roots::machine_value(format, read.clone()),
                    )],
                    crate::kernel::DeclaredResultType::declared(
                        crate::kernel::KernelType::Program(crate::kernel::ProgramType::UInt64),
                    ),
                );
                let selected = held
                    .exact_written_scalar_atom()
                    .expect("selected scalar key");
                assert_eq!(actual, selected, "{format:?}");
                assert_eq!(hash_writes(&actual), hash_writes(&selected), "{format:?}");
                assert!(
                    !held
                        .node()
                        .written_word_mixed_call()
                        .unwrap()
                        .has_native_output()
                );
                let ExactWrittenKey::MixedCall(key) = &selected else {
                    panic!("mixed key")
                };
                let [PureFunctionArgument::SharedMachine(word)] = key.arguments.as_ref() else {
                    panic!("shared read argument for {format:?}");
                };
                assert_eq!(word.ty(), format);
                let original = read.owned_integer_read().unwrap();
                let retained = word.producer().borrowed_read_descriptor().unwrap();
                assert_eq!(retained, original.written_read_parts());
                assert!(!call.has_native_output());
                assert!(!read.has_exported_machine_leaf());
                keys.push(actual);
            }
            assert_ne!(keys[0], keys[1]);
            assert!(!keys[0].cmp(&keys[1]).is_eq());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn mixed_call_keys_keep_repeated_uint64_producers_and_refuse_opaque_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let pair = |child: KernelTerm| {
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::UInt64),
                "pair".into(),
                vec![child.clone(), child],
            )
        };
        let leaf = crate::kernel::test_terms::uint64_literal(37);
        let call = pair(leaf.clone());
        let nested = pair(call.clone());
        let inputs = [nested.clone(), leaf.clone(), call.clone(), nested.clone()];
        let exports = KernelTermExport::machine_export_count();
        let key = ExactMixedCallKey::for_roots("nested", &inputs).unwrap();
        let from_roots = SharedPureApplication::identity_for_argument_roots(
            "pair",
            [(&call, None), (&call, None)].into_iter(),
        )
        .unwrap();
        assert_eq!(nested.call_application_identity(), Some(&from_roots));
        for (argument, original) in key.arguments.iter().zip(&inputs) {
            let PureFunctionArgument::SharedMachine(word) = argument else {
                panic!("expected a UInt64 producer");
            };
            assert_eq!(word.ty(), format);
            assert_eq!(word.producer(), original);
            use crate::kernel::execution_value::storage_keys::{ArgumentKey, ProgramStorageKey};
            let expected = ArgumentKey::Program(ProgramStorageKey::machine(format, original));
            assert_eq!(ArgumentKey::native(argument), expected);
            assert_eq!(hash_writes(argument), hash_writes(&expected));
            assert!(!original.has_cached_native_argument());
            assert!(!original.has_cached_machine_leaf());
        }
        let opaque =
            ProgramValue::uint64_literal(37).complete_word(Address::symbolic(Variable(997_697)));
        let bad = KernelTermImport::default().argument(&PureFunctionArgument::Value(opaque));
        assert!(ExactMixedCallKey::for_roots("nested", &[pair(pair(bad))]).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn mixed_call_keys_keep_the_selected_arithmetic_producer() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let name = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(997_696));
        let sum = KernelTerm::machine_binary_shared(
            format,
            crate::kernel::MachineBinaryOp::Add,
            [name.clone(), KernelTerm::int32_literal(3)],
        );
        let exports = KernelTermExport::machine_export_count();
        let key = ExactMixedCallKey::for_roots("boxed", &[sum.clone(), name.clone(), sum.clone()])
            .unwrap();
        for (argument, original) in key.arguments.iter().zip([&sum, &name, &sum]) {
            let PureFunctionArgument::SharedMachine(word) = argument else {
                panic!("retained Int32 argument");
            };
            assert_eq!(word.ty(), MachineIntegerType::Int32);
            assert_eq!(word.producer().id(), original.id());
            let expected = PureFunctionArgument::Value(crate::kernel::test_terms::int32_value(
                original.clone(),
            ));
            assert_eq!(argument, &expected);
            assert_eq!(hash_writes(argument), hash_writes(&expected));
            assert!(!original.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn imported_float_call_keys_borrow_nested_slots_and_preserve_refusals() {
        let _session = VerificationSession::enter();
        let format = KernelFloatType::Float32;
        let convert = |slot| {
            let inner = WrittenWordSlot::untyped_call("inner".into(), [slot]);
            let input = KernelTerm::opaque_float_call(format, "opaque".into(), vec![inner]);
            KernelTerm::numeric_float_convert(ProgramType::Int32, format.program_type(), input)
                .unwrap()
        };
        let literal = |bits| {
            WrittenWordSlot::rewritten_argument(crate::kernel::test_terms::int32_literal(bits))
                .unwrap()
        };
        let roots = [
            convert(literal(3)),
            convert(literal(3)),
            convert(literal(4)),
        ];
        let before = KernelTermExport::machine_export_count();
        let keys = roots
            .each_ref()
            .map(|root| owned_atom_from_root(root).expect("nested conversion"));
        assert_eq!(keys[0], keys[1]);
        assert_eq!(hash_writes(&keys[0]), hash_writes(&keys[1]));
        assert_ne!(keys[0], keys[2]);
        for root in &roots {
            let (_, input) = root.numeric_conversion_parts().unwrap();
            let outer = input.node().written_word_call_input().unwrap();
            let [WrittenWordSlot::Call(inner)] = outer.parts().1 else {
                panic!("nested call")
            };
            let [WrittenWordSlot::Leaf(_, output)] = inner.parts().1 else {
                panic!("literal")
            };
            assert!(
                !outer.has_native_output() && !inner.has_native_output() && output.get().is_none()
            );
        }
        let refused = convert(WrittenWordSlot::IntegerConversion(
            IntegerTerm::constant_i64(7).into(),
            MachineIntegerType::Int32,
            Default::default(),
        ));
        assert!(owned_atom_from_root(&refused).is_none());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }

    #[test]
    fn ordered_call_key_hashes_each_field_and_preserves_selected_unsized_slots() {
        let _session = VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let address = Address::symbolic(Variable(997_691));
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let variable = Variable(997_692);
        let leaf = crate::kernel::test_terms::uint64_var(variable);
        let slot = |root| WrittenWordSlot::rewritten_argument(root).unwrap();
        let signed = || slot(KernelTerm::int32_literal(7));
        let unsigned = || slot(KernelTerm::machine_word(MachineIntegerType::UInt32, 7));
        let nested = |args| WrittenWordSlot::untyped_call("g".into(), args);
        let read = |at| {
            WrittenWordSlot::Read(
                WrittenMachineRead::named(at, Box::new(address.clone()), kind),
                Default::default(),
            )
        };
        let named = || nested(vec![slot(leaf.clone())]);
        let outer = |name: &str, args| KernelTerm::written_word_call(format, name.into(), args);
        let cast = KernelTerm::machine_cast_shared(
            MachineCastSpelling::Generic,
            MachineIntegerType::Int32,
            format,
            KernelTerm::int32_literal(7),
        );
        let roots = [
            outer("f", vec![]),
            outer(
                "f",
                vec![nested(vec![read(point.clone().for_exact_read())]), signed()],
            ),
            outer(
                "f",
                vec![
                    nested(vec![read(point.clone().for_indexed_cell_read())]),
                    signed(),
                ],
            ),
            outer("f", vec![nested(vec![]), unsigned()]),
            outer("f", vec![named()]),
            outer("f", vec![named(), unsigned()]),
            outer("f", vec![unsigned(), named()]),
            outer("g", vec![signed()]),
            outer(
                "h",
                vec![StoredMachineTerm::from_root(cast).unwrap().into()],
            ),
        ];
        let signed = (0isize, MachineIntegerType::Int32, 7u128);
        let unsigned = (0isize, MachineIntegerType::UInt32, 7u128);
        let header = |name: &'static str, arity: usize| (6isize, name, arity);
        let selected = (
            header("g", 1),
            (9isize, Load::at(point.for_exact_read(), &address), kind),
        );
        let named = (header("g", 1), (1isize, variable));
        let cast = (
            12isize,
            MachineCastSpelling::Generic,
            signed,
            MachineIntegerType::Int32,
            format,
        );
        let fields = [
            hash_writes(&header("f", 0)),
            hash_writes(&(header("f", 2), &selected, signed)),
            hash_writes(&(header("f", 2), &selected, signed)),
            hash_writes(&(header("f", 2), header("g", 0), unsigned)),
            hash_writes(&(header("f", 1), named)),
            hash_writes(&(header("f", 2), named, unsigned)),
            hash_writes(&(header("f", 2), unsigned, named)),
            hash_writes(&(header("g", 1), signed)),
            hash_writes(&(header("h", 1), cast)),
        ];
        // Empty argument lists precede extensions. A literal sorts before
        // a nested call, and a variable before a read within that call.
        let order = [0, 5, 5, 2, 3, 4, 1, 6, 7];
        let admitted = roots
            .each_ref()
            .map(|root| RetainedUInt64::from_written_call(root.clone()).unwrap());
        let same_predicate = |root: &KernelTerm| {
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [
                    MachineOperandView::Shared(root),
                    MachineOperandView::Shared(&leaf),
                ],
            )
        };
        let exports = KernelTermExport::machine_export_count();
        for (i, root) in roots.iter().enumerate() {
            let key = root.node().exact_written_call_key().unwrap();
            assert_eq!(fields[i], hash_writes(&key));
            assert_eq!(fields[i], hash_writes(&admitted[i]));
            for (j, other) in roots.iter().enumerate() {
                let expected = order[i].cmp(&order[j]);
                assert_eq!(
                    admitted[i].cmp(&admitted[j]),
                    expected,
                    "call {i} against {j}"
                );
                assert_eq!(
                    PredicateWord::Root(root).cmp(&PredicateWord::Root(other)),
                    expected
                );
            }
        }
        assert_eq!(admitted[1], admitted[2]);
        for (root, exact_read) in [(&roots[1], true), (&roots[2], false)] {
            let (_, slots) = MachineOperandView::Shared(root).word_call().unwrap();
            assert!(matches!(slots.nested_call(0), Some((None, "g", _))));
            assert_eq!(
                slots.argument(1).unwrap().0,
                Some(MachineIntegerType::Int32)
            );
            let Some(WrittenWordSlot::Call(inner)) = slots.retained_word_slot(0) else {
                panic!("an unsized child call");
            };
            let [WrittenWordSlot::Read(read, output)] = inner.parts().1 else {
                panic!("the selected read");
            };
            assert_eq!(read.written_read_parts().0.is_exact_read(), exact_read);
            assert!(output.get().is_none());
            assert!(!inner.has_native_output());
        }

        let stored = same_predicate(&roots[1]);
        assert_eq!(stored, same_predicate(&roots[2]));
        assert_eq!(
            hash_writes(&stored),
            hash_writes(&same_predicate(&roots[2]))
        );
        assert_eq!(
            StoredConditionTerm::machine_comparison_lookup(
                format,
                CompareRelation::LessThan,
                [
                    MachineOperandView::Shared(&roots[2]),
                    MachineOperandView::Shared(&leaf)
                ],
            )(&stored),
            Ordering::Equal
        );
        assert!(
            roots
                .iter()
                .all(|root| !root.node().written_call_has_native_output())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        // The existing explicit DTO output uses the same word. Warming the
        // native output must not replace the selected key or affect the hash.
        assert_eq!(
            ExecutionValue::Shared(roots[1].clone()).into_native(),
            ProgramValue::UInt64(admitted[1].clone())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(fields[1], hash_writes(&admitted[1]));
        assert_eq!(stored, same_predicate(&roots[2]));
    }

    #[test]
    fn word_call_key_refuses_a_read_without_an_owned_identity_even_after_export() {
        let _session = VerificationSession::enter();
        let state = crate::kernel::ExecutionState::new().begin_function_entry_memory();
        let site = state.program_point().for_exact_read();
        let address = Address::symbolic(Variable(997_693));
        let format = MachineIntegerType::UInt64;
        let kind = LoadKind::of_type(format.program_type()).unwrap();
        let read = KernelMemoryRead::at(site, &address).scalar_operand(format, kind);
        let root = KernelTerm::written_word_call(
            format,
            "f".into(),
            [StoredMachineTerm::from_root(read.clone()).unwrap().into()],
        );
        let exports = KernelTermExport::machine_export_count();
        assert!(RetainedUInt64::from_written_call(root.clone()).is_err());
        assert!(!read.has_cached_machine_leaf());
        assert!(!root.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Caching the descriptor interns its load, but
        // no read site built it: the read stays unowned.
        read.cache_descriptor_read().unwrap();
        let warm = KernelTerm::written_word_call(
            format,
            "g".into(),
            [StoredMachineTerm::from_root(read).unwrap().into()],
        );
        assert!(RetainedUInt64::from_written_call(warm.clone()).is_err());
        assert!(!warm.node().written_call_has_native_output());
    }

    #[test]
    fn cast_key_stream_and_cache_scale_with_the_written_chain() {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let leaf = crate::kernel::test_terms::int64_var(Variable(997_558));
        let leaf_writes =
            hash_writes(&ExactWrittenKey::Word(leaf.written_operand_leaf().unwrap())).len();
        for depth in [8, 64, 512] {
            let mut parts = Vec::with_capacity(depth + 1);
            parts.extend(
                (0..depth).map(|_| {
                    WrittenCompoundPart::Cast(MachineCastSpelling::Generic, format, format)
                }),
            );
            parts.push(WrittenCompoundPart::Atom(
                leaf.written_operand_leaf().unwrap(),
            ));
            let compound = WrittenCompound::from_parts(parts);
            let root = KernelTerm::from_written_word_input(
                format,
                WrittenWordInput::Word(WrittenWordSlot::Compound(Arc::new(compound))),
            );
            let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot() else {
                panic!("cast chain");
            };
            let key = compound.exact_cast_key().unwrap();
            assert!(std::ptr::eq(key, compound.exact_cast_key().unwrap()));
            assert_eq!(key.casts.len(), depth);
            assert_eq!(
                hash_writes(&PredicateWord::Root(&root)).len(),
                leaf_writes + 4 * depth
            );
            assert!(!compound.has_native_output());
        }
    }
}
