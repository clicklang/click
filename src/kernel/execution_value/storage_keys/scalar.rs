//! Scalar storage identity follows the native variant and field order.
//! Shared arithmetic projects each selected DAG node once.
use super::*;
use crate::kernel::primitives::{ApplicationSlot, WrittenCompoundPart, WrittenWordSlot};
use crate::kernel::{MachineCastSpelling, MachineUnaryOp};
use std::rc::Rc;

#[derive(Clone, Debug)]
pub(crate) struct ScalarStorageKey(Arc<ScalarKeyData>);
#[derive(Debug)]
struct ScalarKeyData {
    shape: ScalarShape,
    fingerprint: u64,
    /// The interner epoch this key is canonical in, or 0. A key is canonical
    /// when it was interned in that epoch and every scalar child is canonical
    /// in it too. Two canonical keys of one epoch are equal exactly when they
    /// are the same allocation. The epoch never orders, hashes or prints a key.
    epoch: u64,
}
#[derive(Debug, Hash)]
enum ScalarShape {
    Atom(ScalarAtom),
    WordBinary(MachineBinaryOp, MachineIntegerType, [ScalarStorageKey; 2]),
    WordUnary(MachineIntegerType, MachineUnaryOp, ScalarStorageKey),
    If(ConditionStorageKey, [ScalarStorageKey; 2]),
    Fold([ScalarStorageKey; 4], Variable, Variable),
    Match(AlgebraicStorageKey, Vec<MatchArmKey>),
    Address(AddressKey),
    IntegerConversion(SharedIntegerTerm, MachineIntegerType),
    Cast(
        MachineCastSpelling,
        ScalarStorageKey,
        MachineIntegerType,
        MachineIntegerType,
    ),
    BoolCast(MachineIntegerType, ConditionStorageKey),
    Negate(bool, ScalarStorageKey),
    Binary(bool, FloatBinaryOperator, [ScalarStorageKey; 2]),
    Application(String, Vec<ScalarStorageKey>),
    Call(String, Vec<ArgumentKey>),
}
const WORD_BINARY_RANK: u8 = 2;

/// The discriminants also preserve the native atom hash used in memory content
/// identity. Reads and counts own their lookup identity alone.
#[repr(isize)]
#[derive(Clone, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(in crate::kernel) enum ScalarAtom {
    Constant(MachineIntegerType, u128) = 0,
    Variable(Variable) = 1,
    Read(Load, LoadKind) = 9,
    ThreadHandle(ThreadHandleId) = 18,
    ApplicationCount(Arc<PureApplicationIdentity>) = 19,
}

impl KernelTerm {
    /// Hash the native discriminant, operator, format and children in declaration
    /// order when both operands are written leaves. Resource quantity addition
    /// produces this shape before the fact enters the content index.
    pub(in crate::kernel) fn hash_leaf_binary_as_word(&self, state: &mut impl Hasher) -> bool {
        let KernelTermNode::MachineBinary {
            format,
            operator,
            arguments,
        } = self.node()
        else {
            return false;
        };
        let [Some(left), Some(right)] = arguments
            .each_ref()
            .map(|child| crate::kernel::MachineOperandView::Shared(child).written_leaf())
        else {
            return false;
        };
        ScalarStorageKey::hash_written_binary(*operator, *format, [left, right], state);
        true
    }
}

impl ScalarAtom {
    pub(in crate::kernel) fn written(leaf: WrittenMachineLeaf) -> Self {
        match leaf {
            WrittenMachineLeaf::Literal(format, bits) => Self::Constant(format, bits),
            WrittenMachineLeaf::Variable(variable) => Self::Variable(variable),
            WrittenMachineLeaf::ThreadHandle(id) => Self::ThreadHandle(id),
        }
    }

    // TODO(M5-delete): keys an old word still passed by `MachineOperandView::Old`
    // callers (assumptions, memory history, integer imports).
    pub(in crate::kernel) fn native(word: &OldMachineTerm) -> Option<Self> {
        if let Some(leaf) = MachineOperandView::from(word).written_leaf() {
            return Some(Self::written(leaf));
        }
        match word {
            OldMachineTerm::PureApplicationCount(application) => {
                Some(Self::ApplicationCount(application.identity()))
            }
            OldMachineTerm::RetainedVariable(variable) => {
                Some(Self::Variable(*variable.variable()))
            }
            OldMachineTerm::MemoryLoad(_, cell, kind) => {
                Some(Self::Read(cell.load().clone(), *kind))
            }
            _ => None,
        }
    }

    fn literal(literal: &KernelMachineLiteral) -> Self {
        let (format, bits) = literal.written_bits();
        Self::Constant(format, bits)
    }

    pub(in crate::kernel) fn cmp_word_binary(&self) -> Ordering {
        self.rank().cmp(&WORD_BINARY_RANK)
    }

    fn rank(&self) -> u8 {
        match self {
            Self::Constant(..) => 0,
            Self::Variable(_) => 1,
            Self::Read(..) => 9,
            Self::ThreadHandle(_) => 18,
            Self::ApplicationCount(_) => 19,
        }
    }
}
#[derive(Debug, Hash)]
struct MatchArmKey {
    variant: String,
    bindings: Vec<AlgebraicStorageKey>,
    body: ScalarStorageKey,
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) enum ArgumentKey {
    Program(ProgramStorageKey),
    Integer(SharedIntegerTerm),
    Algebraic(AlgebraicStorageKey),
    /// An array argument; its read state is none for an array read at no state.
    Array(ArrayArgumentKey),
}

#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) struct ArrayArgumentKey {
    state: Option<ArrayReadStateKey>,
    pointer: ProgramStorageKey,
    element_type: ProgramType,
}

impl ArrayArgumentKey {
    pub(in crate::kernel) fn native(
        point: Option<&ProgramPoint>,
        pointer: &ProgramValue,
        element_type: ProgramType,
    ) -> Self {
        Self {
            state: point.map(ArrayReadStateKey::of),
            pointer: ProgramStorageKey::native(pointer),
            element_type,
        }
    }
}

/// Memory-named reads compare by memory contents across arenas. A selected
/// version is named by its read key and does not need the producer's path.
#[derive(Clone, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(in crate::kernel) enum ArrayReadStateKey {
    Memory(SharedMemory),
    Selected(crate::kernel::program_point::ReadKey),
}

impl ArrayReadStateKey {
    pub(in crate::kernel) fn of(point: &ProgramPoint) -> Self {
        if point.read_version_id().is_some() {
            Self::Selected(point.read_key())
        } else {
            Self::Memory(point.seen_memory())
        }
    }
}

impl ArgumentKey {
    /// A typed machine word argument keys as the program value it denotes, the
    /// same key a `Value` argument holding that word gets.
    ///
    /// Transitional: integer words have two argument forms, `Value` and
    /// `SharedMachine`, while `SharedMachine` cannot carry exact producer
    /// payloads. This keys both forms alike and goes when `Value` stops
    /// carrying machine-integer words (roadmap/kernel-term-split.md).
    pub(in crate::kernel) fn shared_machine(value: &SharedMachineIntegerTerm) -> Self {
        let memo = SHARED_MACHINE_KEYS.with(|keys| keys.borrow().get(&value.id()).cloned());
        let key = memo.unwrap_or_else(|| {
            let key = match value.operand_view() {
                MachineOperandView::Old(word) => ScalarStorageKey::native(word),
                MachineOperandView::Shared(root) => root.scalar_storage_key(),
            };
            SHARED_MACHINE_KEYS.with(|keys| keys.borrow_mut().insert(value.id(), key.clone()));
            key
        });
        Self::Program(ProgramStorageKey::Scalar(value.ty().program_type(), key))
    }
    pub(in crate::kernel) fn native(value: &PureFunctionArgument) -> Self {
        match value {
            PureFunctionArgument::Value(value) => Self::Program(ProgramStorageKey::native(value)),
            PureFunctionArgument::SharedMachine(value) => Self::shared_machine(value),
            PureFunctionArgument::Integer(value) => Self::Integer(value.clone()),
            PureFunctionArgument::Algebraic(value) => {
                Self::Algebraic(AlgebraicStorageKey::argument_native(value))
            }
            PureFunctionArgument::ArrayRef {
                point,
                pointer,
                element_type,
            } => Self::Array(ArrayArgumentKey::native(
                point.as_ref(),
                pointer,
                *element_type,
            )),
        }
    }

    fn matches_native(&self, value: &PureFunctionArgument) -> bool {
        if let (
            Self::Program(ProgramStorageKey::Scalar(carrier, _)),
            PureFunctionArgument::Value(value),
        ) = (self, value)
            && *carrier != value.program_type()
        {
            return false;
        }
        *self == Self::native(value)
    }

    pub(in crate::kernel) fn shared(root: &KernelTerm) -> Self {
        if let Some(producer) = root.written_machine_slot() {
            return Self::Program(producer.storage_key().clone());
        }
        if let Some(value) = root.written_argument() {
            return Self::native(value);
        }
        match root.node() {
            KernelTermNode::ObservedPointer(value) => Self::shared(value.source()),
            KernelTermNode::ArrayReference {
                point,
                pointer,
                element_type,
            } => Self::Array(ArrayArgumentKey {
                state: point.as_ref().map(ArrayReadStateKey::of),
                pointer: ProgramStorageKey::shared(pointer),
                element_type: *element_type,
            }),
            _ => match root.ty() {
                KernelType::Integer => Self::Integer(SharedIntegerTerm::from_root(root.clone())),
                KernelType::Algebraic(_) => Self::Algebraic(algebraic_for_root(root)),
                _ => Self::Program(ProgramStorageKey::shared(root)),
            },
        }
    }
}
impl ScalarStorageKey {
    pub(super) fn captured_call(application: &SharedPureApplication) -> Self {
        let keys = (0..application.arity())
            .map(|index| {
                if let Some(value) = application.written_scalar_argument(index) {
                    ArgumentKey::Program(value.storage_key().clone())
                } else {
                    ArgumentKey::native(application.argument(index))
                }
            })
            .collect();
        Self::new(ScalarShape::Call(application.name().into(), keys))
    }

    pub(super) fn written_rank(&self) -> u8 {
        self.0.shape.rank()
    }

    pub(super) fn into_boolean(self) -> BooleanStorageKey {
        BooleanStorageKey(match &self.0.shape {
            ScalarShape::BoolCast(format, condition) => {
                BooleanKeyKind::Cast(*format, condition.clone())
            }
            _ => BooleanKeyKind::Word(self),
        })
    }

    fn written_call_shape(name: &str, slots: &[WrittenWordSlot]) -> ScalarShape {
        // A word-only argument can itself be an unsized call. Build its
        // complete key once, bottom up, without recursing on the call depth.
        let mut pending = vec![(name, slots.iter(), Vec::with_capacity(slots.len()))];
        loop {
            let (_, inputs, keys) = pending.last_mut().expect("written call");
            if let Some(input) = inputs.next() {
                if let WrittenWordSlot::Call(call) = input {
                    let (name, slots) = call.parts();
                    pending.push((name, slots.iter(), Vec::with_capacity(slots.len())));
                } else {
                    keys.push(Self::for_written_slot(input));
                }
                continue;
            }
            let (name, _, keys) = pending.pop().expect("completed written call");
            let shape = ScalarShape::Application(name.into(), keys);
            let Some((_, _, parent)) = pending.last_mut() else {
                return shape;
            };
            parent.push(Self::new(shape));
        }
    }

    /// Follow the selected call's original arguments during exact substitution.
    pub(in crate::kernel) fn word_call_arguments(&self) -> &[Self] {
        let ScalarShape::Application(_, keys) = &self.0.shape else {
            unreachable!("word-only call key")
        };
        keys
    }

    pub(in crate::kernel) fn for_written_call(name: &str, slots: &[WrittenWordSlot]) -> Self {
        Self::new(Self::written_call_shape(name, slots))
    }

    pub(in crate::kernel) fn for_written_slot(slot: &WrittenWordSlot) -> Self {
        match slot {
            WrittenWordSlot::Call(call) => {
                let (name, slots) = call.parts();
                Self::for_written_call(name, slots)
            }
            WrittenWordSlot::MixedCall(call) => {
                let (name, slots) = call.parts();
                let keys = slots.iter().map(|slot| match slot {
                    ApplicationSlot::Scalar { producer, .. } => {
                        ArgumentKey::Program(producer.storage_key().clone())
                    }
                    ApplicationSlot::Input(argument) => ArgumentKey::native(argument),
                });
                Self::new(ScalarShape::Call(name.into(), keys.collect()))
            }
            WrittenWordSlot::Leaf(leaf, _) => Self::written_leaf(leaf.leaf()),
            WrittenWordSlot::Read(read, _) => {
                let (load, kind) = read.identity();
                Self::from_atom(ScalarAtom::Read(load, kind))
            }
            WrittenWordSlot::Address(address, _, _) => Self::integer_address(address),
            WrittenWordSlot::IntegerConversion(value, destination, _) => {
                Self::integer_conversion(value, *destination)
            }
            WrittenWordSlot::Float(root) => root.scalar_storage_key(),
            WrittenWordSlot::Compound(operation) => Self::written_compound(operation.parts()),
            WrittenWordSlot::BoolCast(to, value, _) => Self::new(ScalarShape::BoolCast(
                *to,
                ConditionStorageKey::stored(value),
            )),
            WrittenWordSlot::Produced(producer) => producer.storage_key().clone(),
        }
    }

    pub(in crate::kernel) fn hash_word_operand(&self, state: &mut impl Hasher) {
        if let Some(atom) = self.atom() {
            atom.hash(state);
        } else {
            self.hash(state);
        }
    }

    /// Hash a stored descriptor using its ordering key. A binary word
    /// contributes its operator, format and the immediate child keys, so
    /// sharing a deep subtree never expands its hash into a tree walk.
    pub(in crate::kernel) fn hash_stored_word(&self, state: &mut impl Hasher) {
        match &self.0.shape {
            ScalarShape::WordBinary(op, format, [left, right]) => {
                isize::from(WORD_BINARY_RANK).hash(state);
                op.hash(state);
                format.hash(state);
                left.hash_word_operand(state);
                right.hash_word_operand(state);
            }
            ScalarShape::WordUnary(..) => {
                isize::from(self.written_rank()).hash(state);
                self.hash(state);
            }
            _ => self.hash_word_operand(state),
        }
    }

    /// Preserve the historical memory hash of a compact 32-bit binary word.
    pub(in crate::kernel) fn hash_word32_operand(&self, state: &mut impl Hasher) {
        if let ScalarShape::WordBinary(op, format, [left, right]) = &self.0.shape
            && let (Some(left), Some(right)) = (left.atom(), right.atom())
            && [left, right].iter().all(|atom| {
                matches!(
                    atom,
                    ScalarAtom::Constant(..)
                        | ScalarAtom::Variable(_)
                        | ScalarAtom::ThreadHandle(_)
                )
            })
        {
            isize::from(WORD_BINARY_RANK).hash(state);
            op.hash(state);
            format.hash(state);
            left.hash(state);
            right.hash(state);
        } else {
            self.hash_word_operand(state);
        }
    }

    /// A variable written inside an arithmetic operator exports its declaration,
    /// even when the source root also has a logical Boolean interpretation.
    pub(in crate::kernel) fn written_arithmetic_child(root: &KernelTerm) -> Self {
        if root.ty() == &KernelType::Bool
            && let KernelTermNode::Variable(name) = root.node()
        {
            return Self::from_atom(ScalarAtom::Variable(*name));
        }
        root.scalar_storage_key()
    }

    pub(in crate::kernel) fn word_unary(
        format: MachineIntegerType,
        op: MachineUnaryOp,
        child: &KernelTerm,
    ) -> Self {
        Self::new(ScalarShape::WordUnary(
            format,
            op,
            Self::written_arithmetic_child(child),
        ))
    }
    pub(in crate::kernel) fn float_arithmetic(
        format: KernelFloatType,
        node: &KernelTermNode,
    ) -> Self {
        let wide = format == KernelFloatType::Float64;
        let shape = match node {
            KernelTermNode::FloatNegate { operand } => {
                ScalarShape::Negate(wide, operand.scalar_storage_key())
            }
            KernelTermNode::FloatBinary {
                operator,
                arguments,
            } => ScalarShape::Binary(
                wide,
                *operator,
                arguments.each_ref().map(KernelTerm::scalar_storage_key),
            ),
            _ => unreachable!("float arithmetic"),
        };
        Self::new(shape)
    }

    fn written_compound(parts: &[WrittenCompoundPart]) -> Self {
        use WrittenCompoundPart as Part;

        let mut keys = Vec::new();
        for part in parts.iter().rev() {
            let key = match part {
                Part::Cast(spelling, from, to) => Self::new(ScalarShape::Cast(
                    *spelling,
                    keys.pop().expect("cast operand"),
                    *from,
                    *to,
                )),
                Part::Choice(condition) => Self::new(ScalarShape::If(
                    ConditionStorageKey::stored(condition),
                    [
                        keys.pop().expect("then branch"),
                        keys.pop().expect("else branch"),
                    ],
                )),
                Part::Fold(accumulator, item) => Self::new(ScalarShape::Fold(
                    [
                        keys.pop().expect("fold start"),
                        keys.pop().expect("fold end"),
                        keys.pop().expect("fold initial value"),
                        keys.pop().expect("fold body"),
                    ],
                    *accumulator,
                    *item,
                )),
                Part::Match(scrutinee, declarations) => {
                    let arms = declarations
                        .iter()
                        .map(|arm| MatchArmKey {
                            variant: arm.variant.clone(),
                            bindings: arm.bindings.iter().map(|binding| binding.key()).collect(),
                            body: keys.pop().expect("match arm"),
                        })
                        .collect();
                    Self::new(ScalarShape::Match(scrutinee.storage_key(), arms))
                }
                Part::Atom(leaf) => Self::written_leaf(leaf.leaf()),
                Part::Leaf(slot) => Self::for_written_slot(slot),
            };
            keys.push(key);
        }
        keys.pop().expect("written compound key")
    }

    pub(in crate::kernel) fn hash_written_binary(
        op: MachineBinaryOp,
        format: MachineIntegerType,
        [left, right]: [WrittenMachineLeaf; 2],
        state: &mut impl Hasher,
    ) {
        isize::from(WORD_BINARY_RANK).hash(state);
        op.hash(state);
        format.hash(state);
        ScalarAtom::written(left).hash(state);
        ScalarAtom::written(right).hash(state);
    }

    pub(in crate::kernel) fn written_leaf(leaf: WrittenMachineLeaf) -> Self {
        Self::new(ScalarShape::Atom(ScalarAtom::written(leaf)))
    }

    pub(in crate::kernel) fn from_atom(atom: ScalarAtom) -> Self {
        Self::new(ScalarShape::Atom(atom))
    }

    #[cfg(test)]
    pub(in crate::kernel) fn mixed_call(application: &SharedPureApplication) -> Self {
        let slots = (0..application.arity())
            .map(|index| {
                if let Some(value) = application.written_scalar_argument(index) {
                    ArgumentKey::Program(value.storage_key().clone())
                } else {
                    ArgumentKey::native(application.argument(index))
                }
            })
            .collect();
        Self::new(ScalarShape::Call(application.name().to_owned(), slots))
    }

    pub(in crate::kernel) fn integer_conversion(
        value: &SharedIntegerTerm,
        destination: MachineIntegerType,
    ) -> Self {
        Self::new(ScalarShape::IntegerConversion(value.clone(), destination))
    }

    pub(in crate::kernel) fn integer_address(address: &Address) -> Self {
        Self::new(ScalarShape::Address(AddressKey::native(address)))
    }

    pub(in crate::kernel) fn atom(&self) -> Option<&ScalarAtom> {
        match &self.0.shape {
            ScalarShape::Atom(word) => Some(word),
            _ => None,
        }
    }

    pub(in crate::kernel) fn fingerprint(&self) -> u64 {
        self.0.fingerprint
    }

    /// Compare with a borrowed atom without interning a key for it.
    pub(in crate::kernel) fn cmp_atom(&self, atom: &ScalarAtom) -> Ordering {
        match self.atom() {
            Some(value) => value.cmp(atom),
            None => self.0.shape.rank().cmp(&atom.rank()),
        }
    }

    /// Hash-conses `shape` in the current session's interner. Its children
    /// were built before it, so a shape whose scalar children are all
    /// canonical in the current epoch equals an interned shape exactly when
    /// its other fields are equal and its scalar children are the same
    /// allocations: one shallow comparison per candidate with the same
    /// fingerprint, never a walk of the scalar subtrees.
    fn new(shape: ScalarShape) -> Self {
        crate::instrumentation::record_deterministic_work(1);
        let mut hash = std::collections::hash_map::DefaultHasher::new();
        shape.hash(&mut hash);
        let fingerprint = hash.finish();
        INTERNED.with(|interned| {
            let mut interned = interned.borrow_mut();
            let epoch = interned.epoch;
            let mut canonical = true;
            shape.for_each_scalar_child(|child| canonical &= child.0.epoch == epoch);
            if !canonical {
                return Self(Arc::new(ScalarKeyData {
                    shape,
                    fingerprint,
                    epoch: 0,
                }));
            }
            let bucket = interned.nodes.entry(fingerprint).or_default();
            // The probe is part of building the key, already charged above;
            // only fingerprint collisions add work.
            for (index, candidate) in bucket.iter().enumerate() {
                if index > 0 {
                    crate::instrumentation::record_deterministic_work(1);
                }
                if candidate.0.shape.shallow_equal(&shape) {
                    return candidate.clone();
                }
            }
            let key = Self(Arc::new(ScalarKeyData {
                shape,
                fingerprint,
                epoch,
            }));
            bucket.push(key.clone());
            key
        })
    }
    pub(in crate::kernel) fn matches_written_read(&self, read: &WrittenMachineRead) -> bool {
        let (load, kind) = read.borrowed_identity();
        matches!(&self.0.shape, ScalarShape::Atom(ScalarAtom::Read(actual, actual_kind))
            if actual == load && *actual_kind == kind)
    }

    /// Check a bucket entry against a borrowed native word. Only the selected
    /// syntax is read, and common shapes need no second storage key.
    // TODO(M5-delete): matches an old word for `NumericWordKey::compound`'s
    // bucket lookup; dies with `MachineOperandView::Old`.
    pub(in crate::kernel) fn matches_native(&self, word: &OldMachineTerm) -> bool {
        let mut pending = vec![(self, word)];
        while let Some((key, word)) = pending.pop() {
            match (&key.0.shape, word) {
                (ScalarShape::Atom(atom), word) => {
                    if ScalarAtom::native(word).as_ref() != Some(atom) {
                        return false;
                    }
                }
                (
                    ScalarShape::WordBinary(op, format, children),
                    OldMachineTerm::RetainedBinary {
                        op: written_op,
                        format: written_format,
                        left,
                        right,
                    },
                ) if op == written_op && format == written_format => {
                    if &children[0] != left.key() || &children[1] != right.key() {
                        return false;
                    }
                }
                (ScalarShape::WordUnary(..), OldMachineTerm::RetainedUnary(unary)) => {
                    if key != unary.storage_key() {
                        return false;
                    }
                }
                (
                    ScalarShape::Cast(spelling, child, from, to),
                    OldMachineTerm::Cast {
                        spelling: written_spelling,
                        value,
                        from: written_from,
                        to: written_to,
                    },
                ) if (spelling, from, to) == (written_spelling, written_from, written_to) => {
                    pending.push((child, value));
                }
                (
                    ScalarShape::Match(scrutinee, arms),
                    OldMachineTerm::AlgebraicMatch {
                        scrutinee: written,
                        arms: written_arms,
                    },
                ) if arms.len() == written_arms.len() => {
                    if !scrutinee.matches_native_term(written) {
                        return false;
                    }
                    for (arm, written_arm) in arms.iter().zip(written_arms).rev() {
                        if arm.variant != written_arm.variant
                            || arm.bindings.len() != written_arm.bindings.len()
                            || !arm
                                .bindings
                                .iter()
                                .zip(&written_arm.bindings)
                                .all(|(binding, word)| binding.matches_native_field(word))
                        {
                            return false;
                        }
                        pending.push((&arm.body, &written_arm.body));
                    }
                }
                (
                    ScalarShape::Fold(children, acc, index),
                    OldMachineTerm::RangeFold {
                        start,
                        end,
                        initial,
                        accumulator,
                        item,
                        body,
                    },
                ) if (acc, index) == (accumulator, item) => {
                    pending.extend(
                        children
                            .iter()
                            .zip([start, end, initial, body].map(Box::as_ref))
                            .rev(),
                    );
                }
                (
                    ScalarShape::If(condition, children),
                    OldMachineTerm::If {
                        condition: written,
                        then_term,
                        else_term,
                    },
                ) if *condition == ConditionStorageKey::stored(written) => {
                    pending.extend([
                        (&children[1], else_term.as_ref()),
                        (&children[0], then_term.as_ref()),
                    ]);
                }
                (
                    ScalarShape::Application(name, keys),
                    OldMachineTerm::PureFunctionApplication {
                        name: written,
                        arguments,
                    },
                ) if name == written && keys.len() == arguments.len() => {
                    pending.extend(keys.iter().zip(arguments).rev());
                }
                (
                    ScalarShape::Call(name, keys),
                    OldMachineTerm::ClickFunctionApplication {
                        name: written,
                        arguments,
                        ..
                    },
                ) if name == written && keys.len() == arguments.len() => {
                    if !keys
                        .iter()
                        .zip(arguments)
                        .rev()
                        .all(|(key, arg)| key.matches_native(arg))
                    {
                        return false;
                    }
                }
                _ => {
                    if *key != Self::native(word) {
                        return false;
                    }
                }
            }
        }
        true
    }

    // TODO(M5-delete): keys an old word for `MachineOperandView::Old`,
    // `ImportedScalar` and written-call callers; dies with them.
    pub(in crate::kernel) fn native(value: &OldMachineTerm) -> Self {
        #[derive(Clone, Copy)]
        enum Task<'a> {
            Term(&'a OldMachineTerm),
            Argument(&'a PureFunctionArgument),
            Application(&'a str, usize),
            Call(&'a str, usize),
            If(&'a crate::kernel::StoredConditionTerm),
            Fold(Variable, Variable),
            Match(&'a AlgebraicTerm, &'a [AlgebraicBitvectorMatchArm]),
            Cast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
        }
        let mut pending = vec![Task::Term(value)];
        let mut values = Vec::new();
        let mut arguments = Vec::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Term(OldMachineTerm::RetainedBinary {
                    op,
                    format,
                    left,
                    right,
                }) => {
                    values.push(Self::new(ScalarShape::WordBinary(
                        *op,
                        *format,
                        [left.key().clone(), right.key().clone()],
                    )));
                }
                Task::Term(OldMachineTerm::RetainedUnary(unary)) => {
                    values.push(unary.storage_key().clone());
                }
                Task::Term(OldMachineTerm::If {
                    condition,
                    then_term,
                    else_term,
                }) => {
                    pending.extend([
                        Task::If(condition),
                        Task::Term(else_term),
                        Task::Term(then_term),
                    ]);
                }
                Task::Term(OldMachineTerm::RangeFold {
                    start,
                    end,
                    initial,
                    accumulator,
                    item,
                    body,
                }) => {
                    pending.push(Task::Fold(*accumulator, *item));
                    pending.extend([body, initial, end, start].map(|term| Task::Term(term)));
                }
                Task::Term(OldMachineTerm::AlgebraicMatch { scrutinee, arms }) => {
                    pending.push(Task::Match(scrutinee, arms));
                    pending.extend(arms.iter().rev().map(|arm| Task::Term(&arm.body)));
                }
                Task::Term(OldMachineTerm::IntegerAddress(address, _)) => {
                    values.push(Self::integer_address(address));
                }
                Task::Term(OldMachineTerm::IntegerToMachine { value, destination }) => {
                    values.push(Self::new(ScalarShape::IntegerConversion(
                        value.clone(),
                        *destination,
                    )));
                }
                Task::Term(OldMachineTerm::Cast {
                    spelling,
                    value,
                    from,
                    to,
                }) => {
                    pending.extend([Task::Cast(*spelling, *from, *to), Task::Term(value)]);
                }
                Task::Term(OldMachineTerm::BoolCast { to, value }) => {
                    values.push(Self::new(ScalarShape::BoolCast(
                        *to,
                        ConditionStorageKey::stored(value),
                    )));
                }
                Task::Term(OldMachineTerm::FloatArithmetic(operation)) => {
                    values.push(operation.storage_key().clone());
                }
                Task::Term(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
                    pending.push(Task::Application(name, arguments.len()));
                    pending.extend(arguments.iter().rev().map(Task::Term));
                }
                Task::Term(OldMachineTerm::ClickFunctionApplication {
                    name, arguments, ..
                }) => {
                    pending.push(Task::Call(name, arguments.len()));
                    pending.extend(arguments.iter().rev().map(Task::Argument));
                }
                Task::Term(OldMachineTerm::RetainedVariable(variable)) => {
                    let variable = variable.variable();
                    values.push(Self::new(ScalarShape::Atom(ScalarAtom::Variable(
                        *variable,
                    ))));
                }
                Task::Term(
                    OldMachineTerm::SharedLeaf(leaf) | OldMachineTerm::RetainedLiteral(leaf),
                ) => {
                    values.push(Self::written_leaf(leaf.written()));
                }
                Task::Term(OldMachineTerm::MemoryLoad(_, cell, kind)) => {
                    values.push(Self::new(ScalarShape::Atom(ScalarAtom::Read(
                        cell.load().clone(),
                        *kind,
                    ))));
                }
                Task::Term(OldMachineTerm::PureApplicationCount(application)) => {
                    values.push(Self::new(ScalarShape::Atom(ScalarAtom::ApplicationCount(
                        application.identity(),
                    ))));
                }
                Task::Argument(value) => arguments.push(ArgumentKey::native(value)),
                Task::If(guard) => {
                    let no = values.pop().unwrap();
                    let yes = values.pop().unwrap();
                    values.push(Self::new(ScalarShape::If(
                        ConditionStorageKey::stored(guard),
                        [yes, no],
                    )));
                }
                Task::Fold(accumulator, item) => {
                    let children = values
                        .split_off(values.len() - 4)
                        .try_into()
                        .expect("fold children");
                    values.push(Self::new(ScalarShape::Fold(children, accumulator, item)));
                }
                Task::Match(scrutinee, arms) => {
                    let bodies = values.split_off(values.len() - arms.len());
                    let arms = arms
                        .iter()
                        .zip(bodies)
                        .map(|(arm, body)| MatchArmKey {
                            variant: arm.variant.clone(),
                            bindings: arm
                                .bindings
                                .iter()
                                .map(AlgebraicStorageKey::native_field)
                                .collect(),
                            body,
                        })
                        .collect();
                    values.push(Self::new(ScalarShape::Match(
                        AlgebraicStorageKey::native(scrutinee),
                        arms,
                    )));
                }
                Task::Cast(spelling, source, destination) => {
                    let child = values.pop().unwrap();
                    values.push(Self::new(ScalarShape::Cast(
                        spelling,
                        child,
                        source,
                        destination,
                    )));
                }
                Task::Application(name, n) => {
                    let children = values.split_off(values.len() - n);
                    values.push(Self::new(ScalarShape::Application(name.into(), children)));
                }
                Task::Call(name, n) => {
                    let children = arguments.split_off(arguments.len() - n);
                    values.push(Self::new(ScalarShape::Call(name.into(), children)));
                }
            }
        }
        values.pop().expect("scalar key")
    }
    pub(in crate::kernel) fn shared(root: &KernelTerm) -> Self {
        if root.ty() == &KernelType::Bool
            || (root.ty() == &KernelType::Program(ProgramType::Bool)
                && root.written_argument().is_some())
        {
            return match BooleanStorageKey::shared(root).0 {
                BooleanKeyKind::Word(word) => word,
                BooleanKeyKind::Cast(to, condition) => {
                    Self::new(ScalarShape::BoolCast(to, condition))
                }
            };
        }
        if let Some(producer) = root.written_scalar_slot()
            && !producer.is_pointer_integer()
        {
            let ProgramStorageKey::Scalar(_, key) = producer.storage_key() else {
                unreachable!("scalar argument carrier");
            };
            return key.clone();
        }
        let float = FloatOperandView::from_shared(root);
        Self::new(match root.node() {
            KernelTermNode::MachineBinary {
                format,
                operator,
                arguments,
            } => ScalarShape::WordBinary(
                *operator,
                *format,
                arguments.each_ref().map(Self::written_arithmetic_child),
            ),
            KernelTermNode::MachineUnary {
                format,
                operator,
                operand,
            } => {
                ScalarShape::WordUnary(*format, *operator, Self::written_arithmetic_child(operand))
            }
            KernelTermNode::If {
                arguments: [guard, yes, no],
            } => ScalarShape::If(
                guard.condition_storage_key(),
                [yes.scalar_storage_key(), no.scalar_storage_key()],
            ),
            KernelTermNode::Fold(fold) => ScalarShape::Fold(
                fold.arguments
                    .each_ref()
                    .map(KernelTerm::scalar_storage_key),
                fold.accumulator,
                fold.item,
            ),
            KernelTermNode::Match(matched) => ScalarShape::Match(
                algebraic_for_root(&matched.arguments[0]),
                matched
                    .arms
                    .iter()
                    .zip(&matched.arguments[1..])
                    .map(|(arm, body)| MatchArmKey {
                        variant: arm.variant.clone(),
                        bindings: arm
                            .bindings
                            .iter()
                            .map(AlgebraicStorageKey::field)
                            .collect(),
                        body: body.scalar_storage_key(),
                    })
                    .collect(),
            ),
            KernelTermNode::MemoryLoad {
                point,
                address,
                kind,
                ..
            } => {
                let load = root.selected_read_load().cloned().unwrap_or_else(|| {
                    let cell = address.export().expect("retained read address");
                    Load::at(point.clone(), &cell)
                });
                ScalarShape::Atom(ScalarAtom::Read(load, *kind))
            }
            KernelTermNode::FloatRead(read) => {
                let kind = float.expect("floating read").format().load_kind();
                let (load, kind) = read.written_read(kind).identity();
                ScalarShape::Atom(ScalarAtom::Read(load, kind))
            }
            KernelTermNode::IntegerAddress { address, .. } => {
                ScalarShape::Address(AddressKey::shared(address))
            }
            KernelTermNode::IntegerToMachine {
                destination,
                operand,
            } => ScalarShape::IntegerConversion(
                SharedIntegerTerm::from_root(operand.clone()),
                *destination,
            ),
            KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } => {
                let (source, destination) =
                    encoding.legacy_formats().unwrap_or((*source, *destination));
                ScalarShape::Cast(*encoding, operand.scalar_storage_key(), source, destination)
            }
            KernelTermNode::BoolCast {
                destination,
                operand,
            } => ScalarShape::BoolCast(*destination, operand.condition_storage_key()),
            KernelTermNode::FloatNegate { .. } | KernelTermNode::FloatBinary { .. } => {
                return Self::float_arithmetic(
                    float.expect("float arithmetic").format(),
                    root.node(),
                );
            }
            KernelTermNode::FloatConvert {
                source,
                destination,
                operand,
            } => {
                let destination = float.map_or(*destination, |view| view.format().program_type());
                let name = format!(
                    "c_{}_to_{}",
                    crate::kernel::program_type_spelling(*source),
                    crate::kernel::program_type_spelling(destination)
                );
                ScalarShape::Application(name, vec![operand.scalar_storage_key()])
            }
            KernelTermNode::FloatCall(call) => ScalarShape::Call(
                call.name.clone(),
                call.arguments
                    .iter()
                    .zip(&call.shared_machine_arguments)
                    .map(|(root, carrier)| match carrier {
                        Some(carrier) => ArgumentKey::shared_machine(carrier),
                        None => ArgumentKey::shared(root),
                    })
                    .collect(),
            ),
            KernelTermNode::MachineWordCall { name, arguments } => ScalarShape::Application(
                name.clone(),
                arguments
                    .iter()
                    .map(KernelTerm::scalar_storage_key)
                    .collect(),
            ),
            KernelTermNode::Call { name, arguments } => ScalarShape::Call(
                name.clone(),
                arguments.iter().map(ArgumentKey::shared).collect(),
            ),
            KernelTermNode::Variable(variable) => {
                ScalarShape::Atom(ScalarAtom::Variable(*variable))
            }
            KernelTermNode::MachineLiteral(literal) => {
                ScalarShape::Atom(ScalarAtom::literal(literal))
            }
            KernelTermNode::FloatLiteral { carrier, bits } => {
                ScalarShape::Atom(ScalarAtom::Constant(*carrier, *bits))
            }
            KernelTermNode::ApplicationCount(count) => {
                ScalarShape::Atom(ScalarAtom::ApplicationCount(count.application.identity()))
            }
            KernelTermNode::ThreadHandle(id) => ScalarShape::Atom(ScalarAtom::ThreadHandle(*id)),
            node if let Some(slot) = node.written_word_slot() => {
                return Self::for_written_slot(slot);
            }
            node if let Some((name, slots)) = node.written_word_slots() => {
                Self::written_call_shape(name, slots)
            }
            KernelTermNode::MachineObservationInput { observation, .. }
                if let Some((name, slots)) = observation.written_call_parts() =>
            {
                Self::written_call_shape(name, slots)
            }
            KernelTermNode::ImportedScalar(input) => {
                return input.stored_word_key();
            }
            _ => {
                if let Some(view) = float {
                    return Self::native(view.old_form().expect("float atom key"));
                }
                if let Some(value) = root.retained_machine_input() {
                    return Self::native(value);
                }
                // Selected shapes without a key projection keep their written order.
                return Self::native(&KernelTermExport::machine(root).expect("machine key"));
            }
        })
    }
}
impl ScalarShape {
    fn rank(&self) -> u8 {
        match self {
            Self::WordBinary(..) => WORD_BINARY_RANK,
            Self::WordUnary(..) => 3,
            Self::If(..) => 4,
            Self::Fold(..) => 5,
            Self::Match(..) => 8,
            Self::Address(..) => 10,
            Self::IntegerConversion(..) => 11,
            Self::Cast(..) => 12,
            Self::BoolCast(..) => BOOL_CAST_RANK,
            Self::Application(..) => PURE_APPLICATION_RANK,
            Self::Call(..) => CLICK_APPLICATION_RANK,
            Self::Negate(false, _) => FLOAT32_NEGATE_RANK,
            Self::Binary(false, ..) => FLOAT32_BINARY_RANK,
            Self::Negate(true, _) => FLOAT64_NEGATE_RANK,
            Self::Binary(true, ..) => FLOAT64_BINARY_RANK,
            Self::Atom(value) => value.rank(),
        }
    }
}
impl Hash for ScalarStorageKey {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.0.fingerprint.hash(state);
    }
}
impl PartialEq for ScalarStorageKey {
    fn eq(&self, other: &Self) -> bool {
        if self.0.epoch != 0 && self.0.epoch == other.0.epoch {
            return Arc::ptr_eq(&self.0, &other.0);
        }
        self.0.fingerprint == other.0.fingerprint && self.cmp(other).is_eq()
    }
}
impl Eq for ScalarStorageKey {}
impl PartialOrd for ScalarStorageKey {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ScalarStorageKey {
    fn cmp(&self, other: &Self) -> Ordering {
        if let (Some(left), Some(right)) = (self.atom(), other.atom())
            && matches!(left, ScalarAtom::Constant(..) | ScalarAtom::Variable(_))
            && matches!(right, ScalarAtom::Constant(..) | ScalarAtom::Variable(_))
        {
            // The native leaf comparison is fixed-width. Only compound
            // operands need the bounded traversal below.
            return left.cmp(right);
        }
        // A range endpoint such as i + 1 has a fixed-size native key.
        // Compare its fields in exactly the same order as the worklist,
        // without allocating a traversal stack and a visited set for
        // each comparison in the ordered range indexes.
        fn leaf_pair(
            key: &ScalarStorageKey,
        ) -> Option<(
            MachineBinaryOp,
            MachineIntegerType,
            &ScalarAtom,
            &ScalarAtom,
        )> {
            let ScalarShape::WordBinary(op, format, [left, right]) = &key.0.shape else {
                return None;
            };
            let leaf = |atom: &ScalarAtom| {
                matches!(atom, ScalarAtom::Constant(..) | ScalarAtom::Variable(_))
            };
            let (left, right) = (left.atom()?, right.atom()?);
            (leaf(left) && leaf(right)).then_some((*op, *format, left, right))
        }
        if let (Some(left), Some(right)) = (leaf_pair(self), leaf_pair(other)) {
            return left.cmp(&right);
        }
        enum Task<'a> {
            Term(&'a ScalarStorageKey, &'a ScalarStorageKey),
            Argument(&'a ArgumentKey, &'a ArgumentKey),
            Arm(&'a MatchArmKey, &'a MatchArmKey),
            Order(Ordering),
        }
        let mut pending = vec![Task::Term(self, other)];
        let mut seen = std::collections::HashSet::new();
        while let Some(task) = pending.pop() {
            let (a, b) = match task {
                Task::Order(order) if !order.is_eq() => return order,
                Task::Order(_) => continue,
                Task::Argument(
                    ArgumentKey::Program(ProgramStorageKey::Scalar(at, a)),
                    ArgumentKey::Program(ProgramStorageKey::Scalar(bt, b)),
                ) if at == bt => (a, b),
                Task::Argument(a, b) => {
                    let order = a.cmp(b);
                    if !order.is_eq() {
                        return order;
                    }
                    continue;
                }
                Task::Arm(a, b) => {
                    let order = (&a.variant, &a.bindings).cmp(&(&b.variant, &b.bindings));
                    if !order.is_eq() {
                        return order;
                    }
                    (&a.body, &b.body)
                }
                Task::Term(a, b) => (a, b),
            };
            if Arc::ptr_eq(&a.0, &b.0) || !seen.insert((Arc::as_ptr(&a.0), Arc::as_ptr(&b.0))) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            let rank = a.0.shape.rank().cmp(&b.0.shape.rank());
            if !rank.is_eq() {
                return rank;
            }
            match (&a.0.shape, &b.0.shape) {
                (ScalarShape::Atom(a), ScalarShape::Atom(b)) => {
                    let cmp = a.cmp(b);
                    if !cmp.is_eq() {
                        return cmp;
                    }
                }
                (ScalarShape::WordBinary(ao, af, a), ScalarShape::WordBinary(bo, bf, b)) => {
                    let order = (ao, af).cmp(&(bo, bf));
                    if !order.is_eq() {
                        return order;
                    }
                    pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Term(a, b)));
                }
                (ScalarShape::WordUnary(af, ao, a), ScalarShape::WordUnary(bf, bo, b)) => {
                    let order = (af, ao).cmp(&(bf, bo));
                    if !order.is_eq() {
                        return order;
                    }
                    pending.push(Task::Term(a, b));
                }
                (ScalarShape::If(ag, a), ScalarShape::If(bg, b)) => {
                    let order = ag.cmp(bg);
                    if !order.is_eq() {
                        return order;
                    }
                    pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Term(a, b)));
                }
                (ScalarShape::Fold(a, acc_a, item_a), ScalarShape::Fold(b, acc_b, item_b)) => {
                    // Start, end and initial precede both binders and the body.
                    pending.push(Task::Term(&a[3], &b[3]));
                    pending.push(Task::Order((acc_a, item_a).cmp(&(acc_b, item_b))));
                    pending.extend(
                        a[..3]
                            .iter()
                            .zip(&b[..3])
                            .rev()
                            .map(|(a, b)| Task::Term(a, b)),
                    );
                }
                (ScalarShape::Match(a, aa), ScalarShape::Match(b, ba)) => {
                    let order = a.cmp(b);
                    if !order.is_eq() {
                        return order;
                    }
                    pending.push(Task::Order(aa.len().cmp(&ba.len())));
                    pending.extend(aa.iter().zip(ba).rev().map(|(a, b)| Task::Arm(a, b)));
                }
                (ScalarShape::Address(a), ScalarShape::Address(b)) => {
                    let order = a.cmp(b);
                    if !order.is_eq() {
                        return order;
                    }
                }
                (ScalarShape::IntegerConversion(a, af), ScalarShape::IntegerConversion(b, bf)) => {
                    let order = (a, af).cmp(&(b, bf));
                    if !order.is_eq() {
                        return order;
                    }
                }
                (ScalarShape::Cast(ak, a, af, at), ScalarShape::Cast(bk, b, bf, bt)) => {
                    let order = ak.cmp(bk);
                    if !order.is_eq() {
                        return order;
                    }
                    // The written operand precedes the source and destination.
                    pending.push(Task::Order((af, at).cmp(&(bf, bt))));
                    pending.push(Task::Term(a, b));
                }
                (ScalarShape::BoolCast(af, a), ScalarShape::BoolCast(bf, b)) => {
                    let order = (af, a).cmp(&(bf, b));
                    if !order.is_eq() {
                        return order;
                    }
                }
                (ScalarShape::Negate(_, a), ScalarShape::Negate(_, b)) => {
                    pending.push(Task::Term(a, b))
                }
                (ScalarShape::Binary(_, ao, a), ScalarShape::Binary(_, bo, b)) => {
                    let cmp = ao.cmp(bo);
                    if !cmp.is_eq() {
                        return cmp;
                    }
                    pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Term(a, b)));
                }
                (ScalarShape::Application(an, a), ScalarShape::Application(bn, b)) => {
                    let cmp = an.cmp(bn);
                    if !cmp.is_eq() {
                        return cmp;
                    }
                    pending.push(Task::Order(a.len().cmp(&b.len())));
                    pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Term(a, b)));
                }
                (ScalarShape::Call(an, a), ScalarShape::Call(bn, b)) => {
                    let cmp = an.cmp(bn);
                    if !cmp.is_eq() {
                        return cmp;
                    }
                    pending.push(Task::Order(a.len().cmp(&b.len())));
                    pending.extend(a.iter().zip(b).rev().map(|(a, b)| Task::Argument(a, b)));
                }
                _ => unreachable!("same scalar key rank"),
            }
        }
        Ordering::Equal
    }
}

impl Drop for ScalarStorageKey {
    fn drop(&mut self) {
        fn take(key: &mut ScalarStorageKey, pending: &mut Vec<ScalarStorageKey>) {
            if let Some(data) = Arc::get_mut(&mut key.0) {
                match std::mem::replace(
                    &mut data.shape,
                    ScalarShape::Atom(ScalarAtom::Constant(MachineIntegerType::Int32, 0)),
                ) {
                    ScalarShape::Negate(_, child)
                    | ScalarShape::WordUnary(_, _, child)
                    | ScalarShape::Cast(_, child, _, _) => pending.push(child),
                    ScalarShape::Binary(_, _, children)
                    | ScalarShape::WordBinary(_, _, children)
                    | ScalarShape::If(_, children) => pending.extend(children),
                    ScalarShape::Fold(children, ..) => pending.extend(children),
                    ScalarShape::Match(_, arms) => {
                        pending.extend(arms.into_iter().map(|arm| arm.body))
                    }
                    ScalarShape::Application(_, children) => pending.extend(children),
                    ScalarShape::Call(_, args) => {
                        for arg in args {
                            if let ArgumentKey::Program(ProgramStorageKey::Scalar(_, child)) = arg {
                                pending.push(child);
                            }
                        }
                    }
                    ScalarShape::Atom(_)
                    | ScalarShape::Address(_)
                    | ScalarShape::IntegerConversion(..)
                    | ScalarShape::BoolCast(..) => {}
                }
            }
        }
        let mut pending = Vec::new();
        take(self, &mut pending);
        while let Some(mut child) = pending.pop() {
            take(&mut child, &mut pending);
        }
    }
}

fn has_scalar_key(root: &KernelTerm) -> bool {
    root.written_machine_slot().is_none()
        && root.written_argument().is_none()
        && matches!(root.ty(), KernelType::Program(ty)
            if MachineIntegerType::from_program_type(*ty).is_some()
                || KernelFloatType::from_program_type(*ty).is_some())
}

thread_local! {
    static SCALAR_KEYS: std::cell::RefCell<
        crate::id_hash::U64Map<(ScalarStorageKey, Rc<crate::instrumentation::MemoCharge>)>,
    > = Default::default();
}
pub(super) fn clear_session_key_memos() {
    SCALAR_KEYS.with(|keys| keys.borrow_mut().clear());
    SHARED_MACHINE_KEYS.with(|keys| keys.borrow_mut().clear());
    let previous = INTERNED.with(|interned| std::mem::take(&mut *interned.borrow_mut()));
    drop(previous);
}

/// The canonical scalar keys of one epoch, by fingerprint. Epochs come from a
/// process-wide counter, so keys interned on another thread or before a
/// clear are never mistaken for canonical keys of this one.
struct Interner {
    epoch: u64,
    nodes: crate::id_hash::U64Map<Vec<ScalarStorageKey>>,
}

impl Default for Interner {
    fn default() -> Self {
        static NEXT_EPOCH: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(1);
        Self {
            epoch: NEXT_EPOCH.fetch_add(1, std::sync::atomic::Ordering::Relaxed),
            nodes: Default::default(),
        }
    }
}

thread_local! {
    static INTERNED: std::cell::RefCell<Interner> = Default::default();
    /// Scalar keys of typed machine arguments, by observation id, for this session.
    static SHARED_MACHINE_KEYS: std::cell::RefCell<crate::id_hash::U64Map<ScalarStorageKey>> =
        Default::default();
}

impl ScalarShape {
    fn for_each_scalar_child(&self, mut visit: impl FnMut(&ScalarStorageKey)) {
        match self {
            Self::Negate(_, child) | Self::WordUnary(_, _, child) | Self::Cast(_, child, _, _) => {
                visit(child)
            }
            Self::Binary(_, _, children)
            | Self::WordBinary(_, _, children)
            | Self::If(_, children) => children.iter().for_each(visit),
            Self::Fold(children, ..) => children.iter().for_each(visit),
            Self::Match(_, arms) => arms.iter().for_each(|arm| visit(&arm.body)),
            Self::Application(_, children) => children.iter().for_each(visit),
            Self::Call(_, arguments) => {
                for argument in arguments {
                    if let ArgumentKey::Program(ProgramStorageKey::Scalar(_, child)) = argument {
                        visit(child);
                    }
                }
            }
            Self::Atom(_) | Self::Address(_) | Self::IntegerConversion(..) | Self::BoolCast(..) => {
            }
        }
    }

    /// One shallow comparison, field for field as `Ord` compares: the same
    /// rank, equal non-scalar fields, and the same allocation for each
    /// scalar child.
    fn shallow_equal(&self, other: &Self) -> bool {
        if self.rank() != other.rank() {
            return false;
        }
        fn same(left: &ScalarStorageKey, right: &ScalarStorageKey) -> bool {
            Arc::ptr_eq(&left.0, &right.0)
        }
        fn all_same<'a>(
            left: impl ExactSizeIterator<Item = &'a ScalarStorageKey>,
            right: impl ExactSizeIterator<Item = &'a ScalarStorageKey>,
        ) -> bool {
            left.len() == right.len() && left.zip(right).all(|(left, right)| same(left, right))
        }
        fn same_argument(left: &ArgumentKey, right: &ArgumentKey) -> bool {
            match (left, right) {
                (
                    ArgumentKey::Program(ProgramStorageKey::Scalar(left_type, left)),
                    ArgumentKey::Program(ProgramStorageKey::Scalar(right_type, right)),
                ) => left_type == right_type && same(left, right),
                (ArgumentKey::Program(ProgramStorageKey::Scalar(..)), ArgumentKey::Program(_))
                | (ArgumentKey::Program(_), ArgumentKey::Program(ProgramStorageKey::Scalar(..))) => {
                    false
                }
                _ => left == right,
            }
        }
        match (self, other) {
            (Self::Atom(a), Self::Atom(b)) => a == b,
            (Self::WordBinary(ao, af, a), Self::WordBinary(bo, bf, b)) => {
                ao == bo && af == bf && all_same(a.iter(), b.iter())
            }
            (Self::WordUnary(af, ao, a), Self::WordUnary(bf, bo, b)) => {
                af == bf && ao == bo && same(a, b)
            }
            (Self::If(ac, a), Self::If(bc, b)) => ac == bc && all_same(a.iter(), b.iter()),
            (Self::Fold(a, ax, ay), Self::Fold(b, bx, by)) => {
                ax == bx && ay == by && all_same(a.iter(), b.iter())
            }
            (Self::Match(ak, a), Self::Match(bk, b)) => {
                ak == bk
                    && a.len() == b.len()
                    && a.iter().zip(b).all(|(a, b)| {
                        a.variant == b.variant && a.bindings == b.bindings && same(&a.body, &b.body)
                    })
            }
            (Self::Address(a), Self::Address(b)) => a == b,
            (Self::IntegerConversion(a, af), Self::IntegerConversion(b, bf)) => a == b && af == bf,
            (Self::Cast(asp, a, af, at), Self::Cast(bsp, b, bf, bt)) => {
                asp == bsp && af == bf && at == bt && same(a, b)
            }
            (Self::BoolCast(af, a), Self::BoolCast(bf, b)) => af == bf && a == b,
            // Like `Ord`, the width flag is read only through the rank.
            (Self::Negate(_, a), Self::Negate(_, b)) => same(a, b),
            (Self::Binary(_, ao, a), Self::Binary(_, bo, b)) => {
                ao == bo && all_same(a.iter(), b.iter())
            }
            (Self::Application(an, a), Self::Application(bn, b)) => {
                an == bn && all_same(a.iter(), b.iter())
            }
            (Self::Call(an, a), Self::Call(bn, b)) => {
                an == bn && a.len() == b.len() && a.iter().zip(b).all(|(a, b)| same_argument(a, b))
            }
            _ => false,
        }
    }
}
/// The children whose keys a root's key is built from.
fn scalar_key_children(root: &KernelTerm) -> Vec<&KernelTerm> {
    match root.node() {
        KernelTermNode::FloatNegate { operand }
        | KernelTermNode::MachineUnary { operand, .. }
        | KernelTermNode::MachineCast { operand, .. }
        | KernelTermNode::FloatConvert { operand, .. } => vec![operand],
        KernelTermNode::FloatBinary { arguments, .. }
        | KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
        KernelTermNode::If { arguments } => arguments[1..].iter().collect(),
        KernelTermNode::Fold(fold) => fold.arguments.iter().collect(),
        KernelTermNode::Match(matched) => matched.arguments[1..].iter().collect(),
        KernelTermNode::FloatCall(call) => call
            .arguments
            .iter()
            .zip(&call.shared_machine_arguments)
            .filter_map(|(child, carrier)| {
                (carrier.is_none() && has_scalar_key(child)).then_some(child)
            })
            .collect(),
        KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
        KernelTermNode::Call { arguments, .. } => arguments
            .iter()
            .filter(|child| has_scalar_key(child))
            .collect(),
        _ => Vec::new(),
    }
}
pub(super) fn for_root(source: &KernelTerm) -> ScalarStorageKey {
    use crate::instrumentation::MemoCharge;
    SCALAR_KEYS.with(|keys| {
        let charge_of = |root: &KernelTerm| keys.borrow().get(&root.id()).map(|(_, c)| c.clone());
        let mut pending = vec![(source, false)];
        while let Some((root, finish)) = pending.pop() {
            if let Some(charge) = charge_of(root) {
                MemoCharge::hit(&charge);
                continue;
            }
            if let KernelTermNode::MachineObservationInput { .. } = root.node() {
                let producer = root.retained_observation_producer();
                if matches!(
                    producer.node(),
                    KernelTermNode::Fold(_)
                        | KernelTermNode::ApplicationCount(_)
                        | KernelTermNode::MemoryLoad { .. }
                        | KernelTermNode::IntegerAddress { .. }
                ) {
                    let entry = keys.borrow().get(&producer.id()).cloned();
                    if let Some(entry) = entry {
                        MemoCharge::hit(&entry.1);
                        keys.borrow_mut().insert(root.id(), entry);
                    } else {
                        pending.extend([(root, true), (producer, false)]);
                    }
                    continue;
                }
            }
            let children = scalar_key_children(root);
            if !finish && !children.is_empty() {
                pending.push((root, true));
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let consulted = children
                .into_iter()
                .filter_map(charge_of)
                .collect::<Vec<_>>();
            let entry = MemoCharge::compute(consulted, || ScalarStorageKey::shared(root));
            keys.borrow_mut().insert(root.id(), entry);
        }
        keys.borrow()
            .get(&source.id())
            .expect("scalar storage key")
            .0
            .clone()
    })
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/execution_value/storage_keys/scalar.rs");
}
