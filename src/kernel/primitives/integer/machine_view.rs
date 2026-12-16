//! Borrowed root views of machine operands. Inspecting a shared root never
//! requests its boxed expansion; child observations retain child handles.
use super::*;
use crate::kernel::constant_i64;
use crate::kernel::constant_u32;
use crate::kernel::{IntegerReadForm, MachineCastSpelling, ProgramPoint, WrittenCompoundPart};

// Only written machine variables are cached. Registered-load dependencies are
// resolved by each collector against its current registry, never cached here.
thread_local! {
    static SHARED_MACHINE_READ_USES: std::cell::RefCell<HashMap<(u64, Option<u32>), crate::persistent::PersistentMap<(u64, Option<u32>), KernelTerm>>> = Default::default();
    static SHARED_MACHINE_READS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>> = Default::default();
    static SHARED_MACHINE_CONVERSIONS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>> = Default::default();
    static SHARED_MACHINE_CARRIERS: std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentSet<Variable>>> = Default::default();
}

pub(crate) fn clear_shared_machine_variable_cache() {
    super::operand_correspondence::clear();
    clear_shared_value_readings();
    KernelTerm::clear_cast_checks();
    SHARED_MACHINE_CARRIERS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_CONVERSIONS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READS.with(|cache| cache.borrow_mut().clear());
    SHARED_MACHINE_READ_USES.with(|cache| cache.borrow_mut().clear());
}

impl KernelTerm {
    /// Follow selected occurrences through observation and operator slots.
    /// An arithmetic key can be shared by several distinct producers.
    pub(in crate::kernel) fn written_machine_producer(&self) -> &Self {
        let mut root = self;
        loop {
            root = match root.node() {
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    observation.written_producer()
                }
                node => match node.written_word_slot() {
                    Some(WrittenWordSlot::Produced(value)) => value.operand_root(),
                    Some(WrittenWordSlot::Float(value)) => value,
                    _ => return root,
                },
            };
            crate::instrumentation::record_deterministic_work(1);
        }
    }

    /// Borrow the completed syntax summary when another reader already indexed this root.
    pub(in crate::kernel) fn cached_machine_syntax_variables(
        &self,
    ) -> Option<crate::persistent::PersistentSet<Variable>> {
        SHARED_MACHINE_CARRIERS.with(|cache| cache.borrow().get(&self.id()).cloned())
    }
}

/// Written variables of the shared arithmetic storage fragment. This summary
/// reads no proof facts or load registry; callers resolve dependencies in their
/// own collection mode after the cache borrow has ended. Partial summaries are
/// never cached when the caller's budget is exhausted.
pub(crate) fn shared_machine_syntax_variables(
    root: &KernelTerm,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentSet<Variable>> {
    SHARED_MACHINE_CARRIERS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let result = match term.node() {
                KernelTermNode::Variable(variable) => {
                    crate::persistent::PersistentSet::default().with_value(*variable)
                }
                KernelTermNode::ThreadHandle(_)
                | KernelTermNode::MachineLiteral(_)
                | KernelTermNode::IntegerToMachine { .. }
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::BoolCast { .. }
                | KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::ApplicationCount(_)
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::MemoryLoad { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => Default::default(),
                KernelTermNode::MachineWordCall { arguments, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.extend(arguments.iter().map(|child| (child, false)));
                        continue;
                    }
                    let mut result = crate::persistent::PersistentSet::default();
                    for child in arguments {
                        let vars = &cache[&child.id()];
                        if result.is_empty() {
                            result = vars.clone();
                            continue;
                        }
                        if result.shares_root_with(vars) {
                            continue;
                        }
                        for var in vars.iter() {
                            if !visit() {
                                return None;
                            }
                            result = result.with_value(*var);
                        }
                    }
                    result
                }
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((operand, false));
                        continue;
                    }
                    cache[&operand.id()].clone()
                }
                KernelTermNode::MachineBinary {
                    arguments: [left, right],
                    ..
                }
                | KernelTermNode::If {
                    arguments: [_, left, right],
                } => {
                    if !finish {
                        pending.push((term, true));
                        pending.push((right, false));
                        pending.push((left, false));
                        continue;
                    }
                    let (left, right) = (&cache[&left.id()], &cache[&right.id()]);
                    let (large, small) = if left.len() >= right.len() {
                        (left, right)
                    } else {
                        (right, left)
                    };
                    let mut result = large.clone();
                    if !large.shares_root_with(small) {
                        for variable in small.iter() {
                            if !visit() {
                                return None;
                            }
                            result = result.with_value(*variable);
                        }
                    }
                    result
                }
                _ => unreachable!("shared machine observation storage fragment"),
            };
            cache.insert(term.id(), result);
        }
        Some(cache[&root.id()].clone())
    })
}

/// Conversion leaves carry scoped Integer payloads. Keep those separate from
/// scalar variable names so collectors apply their existing carrier/binder rules.
/// This memo contains syntax only; load registries are read by each caller.
pub(crate) fn shared_machine_conversion_leaves(
    root: &KernelTerm,
    visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    if !root.has_machine_conversions() {
        return Some(Default::default());
    }
    shared_machine_selected_leaves(
        root,
        &SHARED_MACHINE_CONVERSIONS,
        |node| {
            matches!(
                node,
                KernelTermNode::IntegerToMachine { .. }
                    | KernelTermNode::FloatConvert { .. }
                    | KernelTermNode::BoolCast { .. }
                    | KernelTermNode::MachineObservationInput { .. }
                    | KernelTermNode::ApplicationCount(_)
                    | KernelTermNode::WrittenMachine(_)
                    | KernelTermNode::IntegerAddress { .. }
                    | KernelTermNode::Call { .. }
                    | KernelTermNode::If { .. }
                    | KernelTermNode::Fold(_)
                    | KernelTermNode::Match(_)
            )
        },
        visit,
    )
}

/// Selected scalar read nodes. Their addresses and states remain borrowed;
/// this syntax summary reads neither registry metadata nor proof facts.
pub(crate) fn shared_machine_read_leaves(
    root: &KernelTerm,
    visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    if !root.has_machine_reads() {
        return Some(Default::default());
    }
    shared_machine_selected_leaves(
        root,
        &SHARED_MACHINE_READS,
        |node| matches!(node, KernelTermNode::MemoryLoad { .. }),
        visit,
    )
}

type SharedLeafCache =
    std::cell::RefCell<crate::id_hash::U64Map<crate::persistent::PersistentMap<u64, KernelTerm>>>;
fn shared_machine_selected_leaves(
    root: &KernelTerm,
    cache: &'static std::thread::LocalKey<SharedLeafCache>,
    is_leaf: fn(&KernelTermNode) -> bool,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<u64, KernelTerm>> {
    cache.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, false)];
        while let Some((term, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            if cache.contains_key(&term.id()) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::If { arguments } => arguments[1..].iter().collect(),
                KernelTermNode::MachineWordCall { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineBinary { arguments, .. } => arguments.iter().collect(),
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![operand],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, true));
                pending.extend(children.into_iter().map(|c| (c, false)));
                continue;
            }
            let mut result = crate::persistent::PersistentMap::default();
            if is_leaf(term.node()) {
                // The retained guard crosses the existing Boolean dependency
                // boundary on its own; neither selected word arm is exported.
                let leaf = if let KernelTermNode::If { arguments } = term.node() {
                    KernelTerm::bool_cast(MachineIntegerType::UInt8, arguments[0].clone())
                        .expect("conditional Bool guard")
                } else {
                    term.clone()
                };
                result.insert(leaf.id(), leaf);
            }
            for child in children {
                let entries = &cache[&child.id()];
                if result.is_empty() {
                    result = entries.clone();
                    continue;
                }
                if result.shares_root_with(entries) {
                    continue;
                }
                let smaller = if result.len() < entries.len() {
                    let smaller = result;
                    result = entries.clone();
                    smaller
                } else {
                    entries.clone()
                };
                for (id, leaf) in smaller.iter() {
                    if !visit() {
                        return None;
                    }
                    result.insert(*id, leaf.clone());
                }
            }
            cache.insert(term.id(), result);
        }
        Some(cache[&root.id()].clone())
    })
}

/// Read occurrences with the inherited native access width. One read can occur
/// under different casts; retain each width, without caching memory availability.
pub(crate) fn shared_machine_read_uses(
    root: &KernelTerm,
    width: Option<u32>,
    mut visit: impl FnMut() -> bool,
) -> Option<crate::persistent::PersistentMap<(u64, Option<u32>), KernelTerm>> {
    if !root.has_machine_reads() {
        return Some(Default::default());
    }
    SHARED_MACHINE_READ_USES.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut pending = vec![(root, width, false)];
        while let Some((term, width, finish)) = pending.pop() {
            if !visit() {
                return None;
            }
            let key = (term.id(), width);
            if cache.contains_key(&key) {
                continue;
            }
            let children: Vec<_> = match term.node() {
                KernelTermNode::If { arguments } => {
                    arguments[1..].iter().map(|child| (child, width)).collect()
                }
                KernelTermNode::MachineBinary {
                    format, arguments, ..
                } => {
                    // The native carrier groups non-word32 operators at eight bytes.
                    let width = if !matches!(
                        format,
                        MachineIntegerType::Int32 | MachineIntegerType::UInt32
                    ) {
                        Some(8)
                    } else {
                        width
                    };
                    arguments.iter().map(|child| (child, width)).collect()
                }
                KernelTermNode::MachineCast {
                    encoding: MachineCastSpelling::Generic,
                    source,
                    operand,
                    ..
                } => vec![(operand, Some(source.format().byte_width()))],
                KernelTermNode::MachineUnary { operand, .. }
                | KernelTermNode::MachineCast { operand, .. } => vec![(operand, width)],
                _ => Vec::new(),
            };
            if !finish && !children.is_empty() {
                pending.push((term, width, true));
                pending.extend(
                    children
                        .into_iter()
                        .map(|(child, width)| (child, width, false)),
                );
                continue;
            }
            let mut result = crate::persistent::PersistentMap::default();
            if matches!(
                term.node(),
                KernelTermNode::MemoryLoad { .. } | KernelTermNode::MachineWordCall { .. }
            ) {
                result.insert(key, term.clone());
            }
            for (child, width) in children {
                let entries = &cache[&(child.id(), width)];
                if result.is_empty() {
                    result = entries.clone();
                    continue;
                }
                if result.shares_root_with(entries) {
                    continue;
                }
                let smaller = if result.len() < entries.len() {
                    let smaller = result;
                    result = entries.clone();
                    smaller
                } else {
                    entries.clone()
                };
                for (key, leaf) in smaller.iter() {
                    if !visit() {
                        return None;
                    }
                    result.insert(*key, leaf.clone());
                }
            }
            cache.insert(key, result);
        }
        Some(cache[&(root.id(), width)].clone())
    })
}

// Value relations depend only on syntax. Cache each conversion edge once per
// verification, including refused readings; no fact-context identity is used.
thread_local! {
    static SHARED_VALUE_READINGS: std::cell::RefCell<HashMap<(MachineIntegerType, u64), Option<(MachineIntegerType, KernelTerm)>>> = Default::default();
}

pub(super) fn clear_shared_value_readings() {
    SHARED_VALUE_READINGS.with(|cache| cache.borrow_mut().clear());
}

pub(super) enum CastReading {
    Keep,
    Destination,
    Operand(MachineIntegerType),
}

/// Rule W decides whether an observation keeps this conversion, reads the
/// same conversion at its destination, or reads its operand. A 32-bit sign
/// conversion keeps the bits, so the operand retains the observation type.
pub(super) fn cast_reading(
    ty: MachineIntegerType,
    encoding: MachineCastSpelling,
    source: MachineIntegerType,
    destination: MachineIntegerType,
) -> Option<CastReading> {
    if encoding == MachineCastSpelling::Generic {
        if ty.format().bits() == 32 && crate::kernel::is_sign_cast32(source, destination) {
            return Some(CastReading::Operand(ty));
        }
        if destination != ty {
            return (ty.format().bits() <= 32 && ty.format().contains(destination.format()))
                .then_some(CastReading::Destination);
        }
        if ty.format().bits() > source.format().bits() && ty.format().contains(source.format()) {
            return Some(CastReading::Operand(source));
        }
    } else if destination == ty
        && crate::kernel::machine_integer::conversion::reads_as_operand(
            encoding,
            source,
            destination,
        )
    {
        return Some(CastReading::Operand(source));
    }
    Some(CastReading::Keep)
}

pub(super) fn shared_value_reading(
    mut ty: MachineIntegerType,
    root: &KernelTerm,
) -> Option<(MachineIntegerType, KernelTerm)> {
    SHARED_VALUE_READINGS.with(|cache| {
        let mut cache = cache.borrow_mut();
        let mut term = root.clone();
        let mut path = Vec::new();
        let result = loop {
            crate::instrumentation::record_deterministic_work(1);
            let key = (ty, term.id());
            if let Some(result) = cache.get(&key) {
                break result.clone();
            }
            path.push(key);
            if let KernelTermNode::MachineCast {
                encoding,
                source,
                destination,
                operand,
            } = term.node()
            {
                match cast_reading(ty, *encoding, *source, *destination) {
                    None => break None,
                    Some(CastReading::Keep) => break Some((ty, term)),
                    Some(CastReading::Destination) => ty = *destination,
                    Some(CastReading::Operand(format)) => {
                        ty = format;
                        term = operand.clone();
                    }
                }
                continue;
            }
            if let KernelTermNode::MachineLiteral(value) = term.node()
                && value.constant_at(ty).is_none()
            {
                break None;
            }
            break Some((ty, term));
        };
        for key in path {
            cache.insert(key, result.clone());
        }
        result
    })
}

/// A written scalar leaf. Its literal format belongs to the spelling, even
/// when a parent observes it at a different machine type.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash, Ord, PartialOrd)]
pub(crate) enum WrittenMachineLeaf {
    Literal(MachineIntegerType, u128),
    Variable(Variable),
    ThreadHandle(ThreadHandleId),
}

#[derive(Clone, Copy)]
pub(crate) enum MachineOperandView<'a> {
    Shared(&'a KernelTerm),
    Old(&'a OldMachineTerm),
}

// Keep the spelling of a literal or declared variable. Other children use
// the root's bounded debug representation, even for a shared arithmetic DAG.
impl std::fmt::Debug for MachineOperandView<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match *self {
            Self::Old(word) => word.fmt(f),
            Self::Shared(root) => match self.written_leaf() {
                Some(leaf) => leaf.fmt_word(f),
                // Signed and unsigned observations of one address can have
                // different root ids. Show the address and its selected class.
                None if let KernelTermNode::IntegerAddress {
                    address,
                    object_class,
                    ..
                } = root.node() =>
                {
                    f.debug_tuple("IntegerAddress")
                        .field(address)
                        .field(object_class)
                        .finish()
                }
                None => root.fmt(f),
            },
        }
    }
}

impl OldMachineTerm {
    /// The format a word's own head writes, when it writes one: a literal's,
    /// an operator's or a cast's, a read's kind, an element count's `usize`,
    /// or a choice's or fold's result. Any other bare variable or an opaque
    /// application writes none. Linear in the head chain, never in the whole
    /// term.
    pub(crate) fn written_format_hint(&self) -> Option<MachineIntegerType> {
        let mut term = self;
        loop {
            crate::instrumentation::record_deterministic_work(1);
            if let Some((format, _)) = term.written_literal_bits() {
                return Some(format);
            }
            if term
                .written_variable()
                .is_some_and(|variable| variable.counted_slice().is_some())
            {
                return Some(MachineIntegerType::UInt64);
            }
            return match term {
                Self::RetainedBinary { format, .. } => Some(*format),
                Self::Cast { to, .. } => Some(*to),
                Self::IntegerToMachine { destination, .. } => Some(*destination),
                Self::MemoryLoad(read) => read.kind().written_integer_format(),
                Self::IntegerAddress(..) => Some(MachineIntegerType::UInt64),
                Self::PureFunctionApplication { name, arguments }
                    if crate::kernel::layout_term_spelling(name, arguments.len()).is_some() =>
                {
                    Some(MachineIntegerType::UInt64)
                }
                Self::If { then_term, .. } => {
                    term = then_term;
                    continue;
                }
                Self::RangeFold { initial, .. } => {
                    term = initial;
                    continue;
                }
                _ => None,
            };
        }
    }

    /// The exact literal format and payload in a still-native word field.
    pub(crate) fn written_literal_bits(&self) -> Option<(MachineIntegerType, u128)> {
        MachineOperandView::from(self).written_literal_bits()
    }

    /// Borrow a binder or a registered read name from a written word slot.
    pub(crate) fn written_variable(&self) -> Option<&Variable> {
        MachineOperandView::from(self).variable()
    }
}

impl<'a> From<&'a OldMachineTerm> for MachineOperandView<'a> {
    fn from(value: &'a OldMachineTerm) -> Self {
        match value {
            OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf) => {
                Self::Shared(leaf.root())
            }
            _ => Self::Old(value),
        }
    }
}

impl<'a> From<&'a KernelTerm> for MachineOperandView<'a> {
    fn from(root: &'a KernelTerm) -> Self {
        Self::Shared(root)
    }
}

impl SharedMachineIntegerTerm {
    /// The existing machine-cast constructor used for a generated checking
    /// premise. Stored terms use the structural `cast_operand` constructor.
    pub(crate) fn checking_cast_operand(&self, destination: MachineIntegerType) -> Self {
        Self::from_shared(
            destination,
            self.producer()
                .checking_machine_cast_preserving_sign_pairs(self.ty(), destination),
        )
        .expect("checked cast over a machine producer")
    }

    /// Add the written cast root without invoking a folding constructor. A
    /// 32-to-64-bit extension is the typed extension node lowering builds,
    /// its one spelling; every other conversion is a generic cast root.
    pub(crate) fn cast_operand(&self, destination: MachineIntegerType) -> Self {
        let extension =
            crate::kernel::machine_integer::conversion::extension_encoding(self.ty(), destination);
        Self::from_shared(
            destination,
            KernelTerm::machine_cast_shared(
                extension.unwrap_or(MachineCastSpelling::Generic),
                self.ty(),
                destination,
                self.producer().clone(),
            ),
        )
        .expect("cast over a machine producer")
    }

    /// Arithmetic reads a selected value through its observation identity.
    /// A call with its own producer keeps the exact argument spellings.
    pub(in crate::kernel) fn arithmetic_root(&self) -> &KernelTerm {
        let mut observation = self;
        while let MachineIntegerOperand::Selected {
            identity: Some(identity),
            ..
        } = &observation.0.operand
        {
            observation = identity;
        }
        observation.producer()
    }

    pub(crate) fn operand_view(&self) -> MachineOperandView<'_> {
        MachineOperandView::Shared(self.arithmetic_root())
    }
}

pub(crate) enum MachineCallWords<'a> {
    Written(&'a [WrittenWordSlot]),
    Native(&'a [OldMachineTerm]),
    Shared(&'a [KernelTerm]),
}

impl<'a> MachineCallWords<'a> {
    pub(crate) fn len(&self) -> usize {
        match self {
            Self::Written(slots) => slots.len(),
            Self::Native(items) => items.len(),
            Self::Shared(items) => items.len(),
        }
    }

    /// Borrow an unsized written argument as selected by this call. Its
    /// constructor and optional carrier remain available in the slot even
    /// when making a machine operand view would require legacy output.
    pub(in crate::kernel) fn retained_word_slot(
        &self,
        index: usize,
    ) -> Option<&'a WrittenWordSlot> {
        let Self::Written(slots) = self else {
            return None;
        };
        slots.get(index)
    }

    /// Borrow one written argument without preparing any sibling.
    pub(crate) fn get(&self, index: usize) -> Option<MachineOperandView<'a>> {
        self.argument(index).map(|(_, operand)| operand)
    }

    /// Borrow an argument with the result format supplied by its own producer, if known.
    /// To descend into a call without requesting its whole word, use [`Self::nested_call`].
    pub(in crate::kernel) fn argument(
        &self,
        index: usize,
    ) -> Option<(Option<MachineIntegerType>, MachineOperandView<'a>)> {
        Some(match self {
            Self::Written(slots) => slots.get(index)?.argument(),
            Self::Native(words) => MachineOperandView::Old(words.get(index)?).word_argument(),
            Self::Shared(words) => {
                let root = words.get(index)?;
                (
                    MachineOperandView::declared_format(root),
                    MachineOperandView::Shared(root),
                )
            }
        })
    }

    #[cfg(test)]
    /// Borrow the selected call's own format, name and argument slots. A retained
    /// call with no result carrier can lend its children before it has any native output.
    pub(in crate::kernel) fn nested_call(
        &self,
        index: usize,
    ) -> Option<(Option<MachineIntegerType>, &'a str, MachineCallWords<'a>)> {
        if let Some((name, children)) = self.retained_untyped_call(index) {
            return Some((None, name, children));
        }
        let (format, operand) = self.argument(index)?;
        let (name, children) = operand.word_call()?;
        Some((format, name, children))
    }

    /// The selected retained call, with no attempt to read a native argument.
    pub(crate) fn retained_untyped_call(&self, index: usize) -> Option<(&'a str, Self)> {
        let WrittenWordSlot::Call(call) = self.retained_word_slot(index)? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        let (name, children) = call.parts();
        Some((name, Self::Written(children)))
    }

    pub(crate) fn retained_untyped_mixed_call(
        &self,
        index: usize,
    ) -> Option<&'a super::super::kernel_term::WrittenMixedCall> {
        let Self::Written(slots) = self else {
            return None;
        };
        let WrittenWordSlot::MixedCall(call) = slots.get(index)? else {
            return None;
        };
        crate::instrumentation::record_deterministic_work(1);
        Some(call)
    }

    pub(crate) fn iter(
        &self,
    ) -> impl ExactSizeIterator<Item = MachineOperandView<'a>> + DoubleEndedIterator + '_ {
        (0..self.len()).map(|i| self.get(i).expect("index within call arity"))
    }
}

pub(crate) struct MachineMatchView<'a> {
    pub(crate) scrutinee: &'a AlgebraicTerm,
    arms: MachineMatchArms<'a>,
}

#[derive(Clone, Copy)]
enum MachineMatchArms<'a> {
    Written(&'a [AlgebraicBitvectorMatchArm]),
    Shared(&'a KernelMatch),
}

enum MachineMatchBindings<'a> {
    Written(&'a [AlgebraicValue]),
    Shared(&'a KernelMatchArm),
}

pub(crate) struct MachineMatchArmView<'a> {
    pub(crate) variant: &'a str,
    pub(crate) binding_names: &'a crate::kernel::BindingNames,
    bindings: MachineMatchBindings<'a>,
    pub(crate) body: MachineOperandView<'a>,
}

impl<'a> MachineMatchArmView<'a> {
    pub(crate) fn written_bindings(&self) -> Option<std::borrow::Cow<'a, [AlgebraicValue]>> {
        use std::borrow::Cow;
        match self.bindings {
            MachineMatchBindings::Written(bindings) => Some(Cow::Borrowed(bindings)),
            MachineMatchBindings::Shared(arm) => Some(Cow::Owned(
                arm.export_bindings(&mut KernelTermExport::default()).ok()?,
            )),
        }
    }
}

impl<'a> MachineMatchView<'a> {
    pub(crate) fn arms(
        &self,
    ) -> impl ExactSizeIterator<Item = MachineMatchArmView<'a>> + DoubleEndedIterator + '_ {
        let count = match self.arms {
            MachineMatchArms::Written(arms) => arms.len(),
            MachineMatchArms::Shared(matched) => matched.arms.len(),
        };
        (0..count).map(|index| match self.arms {
            MachineMatchArms::Written(arms) => {
                let arm = &arms[index];
                MachineMatchArmView {
                    variant: &arm.variant,
                    binding_names: &arm.binding_names,
                    bindings: MachineMatchBindings::Written(&arm.bindings),
                    body: MachineOperandView::Old(&arm.body),
                }
            }
            MachineMatchArms::Shared(matched) => {
                let arm = &matched.arms[index];
                MachineMatchArmView {
                    variant: &arm.variant,
                    binding_names: &arm.binding_names,
                    bindings: MachineMatchBindings::Shared(arm),
                    body: MachineOperandView::Shared(&matched.arguments[index + 1]),
                }
            }
        })
    }
}

impl<'a> MachineOperandView<'a> {
    pub(crate) fn written_leaf(self) -> Option<WrittenMachineLeaf> {
        use WrittenMachineLeaf as Leaf;
        if let Self::Shared(root) = self
            && let Some(slot) = root.written_machine_slot()
        {
            return slot.written_machine_leaf();
        }
        let written = match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::ThreadHandle(id) => return Some(Leaf::ThreadHandle(*id)),
                KernelTermNode::FloatLiteral { carrier, bits } => {
                    return Some(Leaf::Literal(*carrier, *bits));
                }
                KernelTermNode::Variable(var) => return Some(Leaf::Variable(*var)),
                KernelTermNode::MachineLiteral(literal) => {
                    let (format, bits) = literal.written_bits();
                    return Some(Leaf::Literal(format, bits));
                }
                node if let Some(slot) = node.written_word_slot() => return slot.written_leaf(),
                _ => return None,
            },
            Self::Old(written) => written,
        };
        Some(match written {
            OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf) => {
                return Some(leaf.written());
            }
            OldMachineTerm::RetainedVariable(leaf) => Leaf::Variable(*leaf.variable()),
            _ => return None,
        })
    }

    pub(crate) fn thread_handle(self) -> Option<ThreadHandleId> {
        match self.written_leaf()? {
            WrittenMachineLeaf::ThreadHandle(id) => Some(id),
            _ => None,
        }
    }

    pub(crate) fn names_slice_load(self, load: &Load) -> bool {
        self.written_read_point()
            .is_some_and(|(point, address, kind)| {
                kind == LoadKind::SliceCount
                    && point.read_key() == load.point().read_key()
                    && point.written_read_key() == load.point().written_read_key()
                    && address.shared().same_written_producer(load.cell().shared())
            })
    }

    fn declared_format(root: &KernelTerm) -> Option<MachineIntegerType> {
        match root.ty() {
            KernelType::Program(ty) => MachineIntegerType::from_program_type(*ty),
            _ => None,
        }
    }

    /// Only inspect the selected producer. Untagged calls and conditionals expose
    /// their children through word_call and conditional_view without a guessed carrier.
    pub(in crate::kernel) fn word_argument(self) -> (Option<MachineIntegerType>, Self) {
        let format = match self {
            // A bare name in a written argument has no width of its own.
            // Its enclosing conditional may be opened at a temporary width.
            Self::Shared(root) if matches!(root.node(), KernelTermNode::Variable(_)) => None,
            Self::Shared(root) => Self::declared_format(root),
            Self::Old(OldMachineTerm::RetainedLiteral(leaf) | OldMachineTerm::SharedLeaf(leaf)) => {
                return leaf.word_argument();
            }
            Self::Old(OldMachineTerm::RetainedVariable(variable)) => {
                return (None, Self::Shared(variable.root()));
            }
            Self::Old(OldMachineTerm::RetainedUnary(unary)) => Some(unary.parts().0),
            Self::Old(OldMachineTerm::PureApplicationCount(_)) => Some(MachineIntegerType::UInt64),
            Self::Old(
                OldMachineTerm::RetainedBinary { format, .. }
                | OldMachineTerm::Cast { to: format, .. }
                | OldMachineTerm::BoolCast { to: format, .. }
                | OldMachineTerm::IntegerToMachine {
                    destination: format,
                    ..
                },
            ) => Some(*format),
            Self::Old(_) => None,
        };
        (format, self)
    }

    /// Whether this operand is a Click function call, decided from the
    /// root's own node kind and retained call provenance in one match; it
    /// never builds or tries another form of the operand.
    pub(in crate::kernel) fn is_click_function_call(self) -> bool {
        match self {
            Self::Old(word) => matches!(word, OldMachineTerm::ClickFunctionApplication { .. }),
            Self::Shared(root) => match root.node() {
                KernelTermNode::Call { .. } => matches!(
                    root.ty(),
                    KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some()
                ),
                // A retained mixed call or captured application exports as a
                // Click function call; a word-only written call exports as a
                // pure function application and is not one.
                KernelTermNode::MachineObservationInput { observation, .. }
                    if observation.captured_machine_application().is_some() =>
                {
                    true
                }
                node => matches!(
                    node.written_word_slot(),
                    Some(crate::kernel::WrittenWordSlot::MixedCall(_))
                ),
            },
        }
    }

    /// The selected call can contain both scalar producers and non-scalar
    /// descriptors. Preserve that choice for each argument as it is visited.
    pub(crate) fn mixed_call(
        self,
    ) -> Option<(
        &'a str,
        impl ExactSizeIterator<Item = ApplicationArgumentView<'a>>,
    )> {
        let (name, inputs) = match self {
            Self::Old(OldMachineTerm::ClickFunctionApplication {
                name, arguments, ..
            }) => (name.as_str(), ApplicationInputs::Descriptors(arguments)),
            Self::Shared(root) => {
                let call = match root.node() {
                    KernelTermNode::MachineObservationInput { observation, .. } => {
                        if let Some(application) = observation.captured_machine_application() {
                            return Some((application.name(), application.inputs().iter()));
                        }
                        observation.written_mixed_call()?
                    }
                    KernelTermNode::Call { .. } => {
                        let application = root.captured_machine_application()?;
                        return Some((application.name(), application.inputs().iter()));
                    }
                    node => node.written_word_mixed_call()?,
                };
                let (name, slots) = call.parts();
                (name, ApplicationInputs::Slots(slots))
            }
            _ => return None,
        };
        Some((name, inputs.iter()))
    }

    pub(crate) fn word_call(self) -> Option<(&'a str, MachineCallWords<'a>)> {
        match self {
            Self::Shared(root) if let Some((name, slots)) = root.node().written_word_slots() => {
                Some((name, MachineCallWords::Written(slots)))
            }
            Self::Shared(root)
                if let Some(call) = root
                    .written_machine_slot()
                    .and_then(|slot| slot.root())
                    .and_then(|producer| Self::Shared(producer).word_call()) =>
            {
                Some(call)
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::MachineWordCall { name, arguments } => {
                    Some((name, MachineCallWords::Shared(arguments)))
                }
                KernelTermNode::FloatConvert { .. }
                    if FloatOperandView::from_shared(root).is_some() =>
                {
                    let (name, operand) = root.numeric_conversion_call()?;
                    Some((
                        name,
                        MachineCallWords::Shared(std::slice::from_ref(operand)),
                    ))
                }
                KernelTermNode::MachineObservationInput { observation, .. }
                    if let Some((name, slots)) = observation.written_call_parts() =>
                {
                    Some((name, MachineCallWords::Written(slots)))
                }
                KernelTermNode::MachineObservationInput { .. }
                | KernelTermNode::WrittenMachine(_)
                | KernelTermNode::ImportedScalar(_) => {
                    if let KernelTermNode::ImportedScalar(input) = root.node() {
                        MachineIntegerType::from_program_type(input.carrier())?;
                    }
                    let producer = root.written_machine_producer();
                    if producer == root {
                        return None;
                    }
                    // A conversion is a call only in its written observation.
                    // Its typed form remains a distinct operator.
                    if let Some((name, operand)) = producer.numeric_conversion_call() {
                        return Some((
                            name,
                            MachineCallWords::Shared(std::slice::from_ref(operand)),
                        ));
                    }
                    Self::Shared(producer).word_call()
                }
                _ => None,
            },
            Self::Old(OldMachineTerm::PureFunctionApplication { name, arguments }) => {
                Some((name, MachineCallWords::Native(arguments)))
            }
            _ => None,
        }
    }

    /// The exact address supplied by a numeric pointer observation.
    pub(crate) fn integer_address(self) -> Option<&'a SharedAddress> {
        self.integer_address_parts().map(|(address, _)| address)
    }

    pub(crate) fn integer_address_parts(
        self,
    ) -> Option<(
        &'a SharedAddress,
        Option<&'a crate::kernel::effective_type::CAccessClass>,
    )> {
        match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerAddress {
                    address,
                    object_class,
                    ..
                } => Some((address, object_class.as_ref())),
                node => {
                    let WrittenWordSlot::Address(pointer, class, _) = node.written_word_slot()?
                    else {
                        return None;
                    };
                    Some((pointer.shared(), class.0.as_ref()))
                }
            },
            Self::Old(OldMachineTerm::IntegerAddress(pointer, class)) => {
                Some((pointer.shared(), class.0.as_ref()))
            }
            Self::Old(_) => None,
        }
    }

    /// Borrow the address of an explicit pointer-to-word operand.
    pub(in crate::kernel) fn written_integer_address(self) -> Option<&'a Address> {
        match self.written_producer() {
            Self::Shared(root) => match root.node().written_word_slot() {
                Some(slot) => slot.written_address(),
                None => root.written_integer_address(),
            },
            Self::Old(OldMachineTerm::IntegerAddress(address, _)) => Some(address),
            Self::Old(_) => None,
        }
    }

    pub(in crate::kernel) fn is_written_integer_address(self) -> bool {
        match self {
            Self::Shared(root) if matches!(root.node(), KernelTermNode::IntegerAddress { .. }) => {
                true
            }
            _ => self.written_integer_address().is_some(),
        }
    }

    /// Match the producer of a named read or address, including its written declaration.
    pub(crate) fn same_written_cell(self, other: Self) -> bool {
        if let Some((point, address, kind)) = self.written_read_parts() {
            return other.reads_written_cell(point, address.shared(), kind);
        }
        matches!((self.integer_address_parts(), other.integer_address_parts()),
            (Some((a, c)), Some((b, d))) if a.same_written_producer(b) && c == d)
    }

    pub(crate) fn reads_written_cell(
        self,
        point: &ProgramPoint,
        address: &SharedAddress,
        kind: LoadKind,
    ) -> bool {
        self.written_read_parts().is_some_and(|(at, cell, load)| {
            at.read_key() == point.read_key()
                && at.written_read_key() == point.written_read_key()
                && load == kind
                && cell.shared().same_written_producer(address)
        })
    }

    /// An unsigned address masked by one less than a power-of-two alignment.
    pub(crate) fn pointer_alignment<A>(
        self,
        address: impl Fn(Self) -> Option<A>,
    ) -> Option<(A, u64)> {
        let (MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let (pointer, mask) = if let Some(pointer) = address(left) {
            (pointer, right)
        } else {
            (address(right)?, left)
        };
        let alignment = mask.uint64_constant()?.checked_add(1)?;
        alignment.is_power_of_two().then_some((pointer, alignment))
    }

    pub(in crate::kernel) fn written_match(
        self,
    ) -> Option<(&'a AlgebraicTerm, &'a [AlgebraicBitvectorMatchArm])> {
        let Self::Old(OldMachineTerm::AlgebraicMatch { scrutinee, arms }) = self else {
            return None;
        };
        Some((scrutinee, arms))
    }

    pub(crate) fn is_match(self) -> bool {
        self.written_match().is_some()
            || matches!(self, Self::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
    }

    /// The selected scrutinee alone; equality-premise selection does not need arms.
    pub(crate) fn is_written_match(self) -> bool {
        self.is_match()
            || matches!(self, Self::Shared(root) if root.node().written_word_slot()
                .is_some_and(|slot| slot.match_scrutinee().is_some()))
    }

    pub(crate) fn match_scrutinee(self) -> Option<&'a AlgebraicTerm> {
        match self {
            Self::Old(_) => Some(self.written_match()?.0),
            Self::Shared(root) if let Some(slot) = root.node().written_word_slot() => {
                Some(slot.match_scrutinee()?.old_form())
            }
            Self::Shared(root)
                if let KernelTermNode::MachineObservationInput { observation, .. } =
                    root.node() =>
            {
                observation.match_scrutinee()
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::Match(matched) => matched.arguments[0].algebraic_native_term(),
                _ => Self::Shared(root.written_machine_slot()?.root()?).match_scrutinee(),
            },
        }
    }

    /// Borrow the written arms. A caller can read one body or explicitly
    /// request its declarations without preparing the other arms.
    pub(crate) fn matched(self) -> Option<MachineMatchView<'a>> {
        let (scrutinee, arms) = match self {
            Self::Old(_) => {
                let (scrutinee, arms) = self.written_match()?;
                (scrutinee, MachineMatchArms::Written(arms))
            }
            Self::Shared(root) if let KernelTermNode::Match(matched) = root.node() => {
                (self.match_scrutinee()?, MachineMatchArms::Shared(matched))
            }
            _ => return None,
        };
        Some(MachineMatchView { scrutinee, arms })
    }

    /// The exact written producer of a slice length.
    pub(crate) fn counted_application(self) -> Option<&'a SharedPureApplication> {
        match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::ApplicationCount(count) => Some(&count.application),
                _ => None,
            },
            Self::Old(OldMachineTerm::PureApplicationCount(application)) => Some(application),
            Self::Old(_) => None,
        }
    }

    /// A compound stores its operators in prefix order. Inspect its
    /// first part before opening the selected children at their own widths.
    fn compound_operand(self, select: fn(&WrittenCompoundPart) -> bool) -> Self {
        let producer = self.written_producer();
        if let Self::Shared(root) = producer
            && let Some(WrittenWordSlot::Compound(word)) = root.node().written_word_slot()
            && word.parts().first().is_some_and(select)
        {
            return Self::Shared(word.argument_root());
        }
        producer
    }

    pub(crate) fn fold(self) -> Option<(Variable, Variable, [Self; 4])> {
        match self.compound_operand(|head| matches!(head, WrittenCompoundPart::Fold(..))) {
            Self::Shared(root) => match root.node() {
                KernelTermNode::Fold(fold) => Some((
                    fold.accumulator,
                    fold.item,
                    fold.arguments.each_ref().map(Self::Shared),
                )),
                _ => None,
            },
            Self::Old(OldMachineTerm::RangeFold {
                start,
                end,
                initial,
                accumulator,
                item,
                body,
            }) => Some((
                *accumulator,
                *item,
                [
                    start.as_ref(),
                    end.as_ref(),
                    initial.as_ref(),
                    body.as_ref(),
                ]
                .map(Self::Old),
            )),
            _ => None,
        }
    }

    /// Borrow the guard and arms without exporting the guard's expression DAG.
    pub(crate) fn conditional_view(self) -> Option<(BooleanOperandView<'a>, [Self; 2])> {
        match self.compound_operand(|head| matches!(head, WrittenCompoundPart::Choice(_))) {
            Self::Shared(root) => match root.node() {
                KernelTermNode::If { arguments } => Some((
                    BooleanOperandView::Shared(&arguments[0]),
                    [Self::Shared(&arguments[1]), Self::Shared(&arguments[2])],
                )),
                _ => None,
            },
            Self::Old(OldMachineTerm::If {
                condition,
                then_term,
                else_term,
            }) => Some((
                condition.producer_view(),
                [Self::Old(then_term), Self::Old(else_term)],
            )),
            _ => None,
        }
    }

    /// Retain the guard as written, including the producer of a native input.
    pub(crate) fn boolean_conversion(self) -> Option<(MachineIntegerType, StoredConditionTerm)> {
        match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::BoolCast {
                    destination,
                    operand,
                } => Some((
                    *destination,
                    StoredConditionTerm::from_root(operand.clone())?,
                )),
                node => node
                    .written_word_boolean_cast()
                    .map(|(ty, guard)| (ty, guard.clone())),
            },
            Self::Old(OldMachineTerm::BoolCast { to, value }) => Some((*to, value.clone())),
            Self::Old(_) => None,
        }
    }

    /// Read the written Integer handle, including an explicitly retained argument.
    pub(crate) fn integer_conversion(self) -> Option<(MachineIntegerType, &'a KernelTerm)> {
        let (destination, operand) = match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::IntegerToMachine {
                    destination,
                    operand,
                } => (*destination, operand),
                node => {
                    let WrittenWordSlot::IntegerConversion(value, destination, _) =
                        node.written_word_slot()?
                    else {
                        return None;
                    };
                    (*destination, value.root())
                }
            },
            Self::Old(OldMachineTerm::IntegerToMachine { destination, value }) => {
                (*destination, value.root())
            }
            Self::Old(_) => return None,
        };
        Some((
            destination,
            crate::kernel::machine_integer::comparison::written_integer_operand_root(operand),
        ))
    }

    /// The written Integer handle for consumers that keep or traverse the operand.
    pub(crate) fn stored_integer_conversion(
        self,
    ) -> Option<(MachineIntegerType, SharedIntegerTerm)> {
        self.integer_conversion()
            .map(|(destination, root)| (destination, SharedIntegerTerm::from_root(root.clone())))
    }

    pub(crate) fn integer_conversion_destination(self) -> Option<MachineIntegerType> {
        self.integer_conversion()
            .map(|(destination, _)| destination)
    }

    /// Read an in-range literal conversion for checking, without exporting
    /// a shared operand or evaluating a compound Integer expression.
    pub(crate) fn checked_literal_integer_conversion(
        self,
    ) -> Option<(MachineIntegerType, MachineIntegerConstant)> {
        let (destination, operand) = self.integer_conversion()?;
        let KernelTermNode::IntegerLiteral(literal) = operand.node() else {
            return None;
        };
        Some((
            destination,
            MachineIntegerConstant::from_integer(destination.format(), literal)?,
        ))
    }

    /// The written identity of a read whose producer already owns its load.
    /// A cold address descriptor alone supplies no registered identity.
    pub(in crate::kernel) fn held_read_identity(self) -> Option<(Load, LoadKind)> {
        match self {
            Self::Old(OldMachineTerm::MemoryLoad(read)) => Some(read.identity()),
            Self::Shared(root) => {
                let read = root.owned_integer_read()?;
                let (load, kind) = read.borrowed_identity();
                Some((load.clone(), kind))
            }
            _ => None,
        }
    }

    /// Read kind alone does not require a native address compatibility view.
    pub(crate) fn read_kind(self) -> Option<LoadKind> {
        match self.written_producer() {
            Self::Shared(root) if matches!(root.node(), KernelTermNode::FloatRead(_)) => {
                Some(FloatOperandView::from_shared(root)?.format().load_kind())
            }
            Self::Shared(root) => match root.integer_read_form()? {
                IntegerReadForm::Descriptor { kind, .. } => Some(kind),
                IntegerReadForm::Slot(read, _) => Some(read.kind()),
            },
            Self::Old(OldMachineTerm::MemoryLoad(read)) => Some(read.kind()),
            Self::Old(_) => None,
        }
    }

    /// Adapt the address at the selected read without exporting surrounding arithmetic.
    pub(crate) fn read(self) -> Option<(SharedMemory, &'a Address, LoadKind)> {
        let (point, address, kind) = self.read_point()?;
        Some((point.seen_memory(), address, kind))
    }

    pub(crate) fn written_producer(self) -> Self {
        match self {
            Self::Shared(root) => Self::Shared(root.written_machine_producer()),
            Self::Old(_) => self,
        }
    }

    /// Inspect the original word inside a generic scalar or call argument.
    /// A produced word slot retains the whole written operand, even if the
    /// enclosing predicate observes it at a different width.
    /// Inspect one argument without projecting its containing call or sibling slots.
    pub(crate) fn written_argument_operand(self) -> Option<Self> {
        let Self::Shared(root) = self else {
            return None;
        };
        if let Some(slot) = root.written_machine_slot() {
            return slot.written_operand_root().map(Self::Shared);
        }
        Some(Self::Shared(
            root.captured_machine_argument()?.written_producer(),
        ))
    }

    pub(crate) fn written_input_view(self) -> Self {
        if let Self::Shared(root) = self
            && matches!(
                root.ty(),
                KernelType::Program(ProgramType::Int32 | ProgramType::UInt32)
            )
            && let Some(operand) = self.written_argument_operand()
        {
            return operand;
        }
        self
    }

    /// Inspect a written load, including a scalar supplied by a call argument.
    pub(crate) fn written_read_point(self) -> Option<(&'a ProgramPoint, Address, LoadKind)> {
        match self.written_producer() {
            Self::Shared(root) => {
                if let Some(slot) = root.written_machine_slot() {
                    let (point, address, kind) = slot.written_read_parts()?;
                    return Some((point, address.clone(), kind));
                }
                match root.node() {
                    KernelTermNode::FloatRead(_) => {
                        let (point, address, kind) = root.float_read_parts()?;
                        Some((point, address.clone(), kind))
                    }
                    node if let Some(slot) = node.written_word_slot() => slot.written_read_point(),
                    _ => root.written_read_descriptor(),
                }
            }
            Self::Old(OldMachineTerm::MemoryLoad(read)) => {
                Some((read.point(), read.address().clone(), read.kind()))
            }
            Self::Old(_) => None,
        }
    }

    pub(crate) fn written_cell(self) -> Option<(crate::kernel::KernelMemoryRead, LoadKind)> {
        let (point, address, kind) = self.written_read_parts()?;
        Some((
            crate::kernel::KernelMemoryRead::at(point.clone(), address),
            kind,
        ))
    }

    /// Inspect a written read already carrying its address's written block
    /// identity, without opening a compatibility word or interning a block.
    pub(in crate::kernel) fn borrowed_written_read_parts(
        self,
    ) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        if let Self::Shared(root) = self {
            let KernelTermNode::MemoryLoad { address, .. } = root.node() else {
                return None;
            };
            address.borrow_written_address()?;
        }
        self.written_read_parts()
    }

    pub(crate) fn written_read_parts(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        self.read_point()
    }

    pub(in crate::kernel) fn read_point(self) -> Option<(&'a ProgramPoint, &'a Address, LoadKind)> {
        match self.written_producer() {
            Self::Shared(root) => {
                if let Some(slot) = root.written_machine_slot() {
                    return slot.written_read_parts();
                }
                if matches!(root.node(), KernelTermNode::FloatRead(_)) {
                    return root.float_read_parts();
                }
                match root.integer_read_form()? {
                    IntegerReadForm::Slot(read, _) => Some(read.written_read_parts()),
                    IntegerReadForm::Descriptor { .. } => root.borrowed_read_descriptor(),
                }
            }
            Self::Old(OldMachineTerm::MemoryLoad(read)) => Some(read.written_read_parts()),
            Self::Old(_) => None,
        }
    }

    /// The exact generic 8/16-to-32-bit widening recognized by the native
    /// word reader. Inspect only this root; retain the operand's handle.
    pub(crate) fn narrow_widening32_operand(self) -> Option<(MachineIntegerType, Self)> {
        let (MachineCastSpelling::Generic, source, destination, operand) = self.cast()? else {
            return None;
        };
        crate::kernel::is_narrow_widening32(source, destination).then_some((source, operand))
    }

    /// Retain the written carrier at one fixed interpretation for indexed
    /// matching. This changes no node and reads no proof facts.
    pub(crate) fn retain(self, ty: MachineIntegerType) -> SharedMachineIntegerTerm {
        self.try_retain(ty).expect("shared operand fragment")
    }

    pub(crate) fn try_retain(self, ty: MachineIntegerType) -> Option<SharedMachineIntegerTerm> {
        match self {
            Self::Old(value) => Some(SharedMachineIntegerTerm::intern(ty, value.clone())),
            Self::Shared(term) => {
                let same_width = if term.has_machine_reads()
                    || (term.has_opaque_observation_boundary() && term.has_machine_control_terms())
                {
                    SharedMachineIntegerTerm::observe_shared_same_width(ty, term)
                } else {
                    SharedMachineIntegerTerm::from_shared_same_width(ty, term)
                };
                same_width.or_else(|| {
                    SharedMachineIntegerTerm::arithmetic_observation(
                        ty,
                        term.with_machine_observation_type(ty),
                    )
                })
            }
        }
    }

    pub(crate) fn accepts_cast_operand(mut self, mut ty: MachineIntegerType) -> bool {
        loop {
            if let Some((format, bits)) = self.written_literal_bits() {
                let literal = KernelMachineLiteral::from_term_bits(format, bits);
                // Execution preserves a direct unmasked input as an opaque
                // term. It has no numeric reading. A written operand still
                // has to fit its carrier before a cast can consume it.
                if matches!(literal, KernelMachineLiteral::Unmasked(..)) {
                    return ty.format().bits() != 128
                        && matches!(self, Self::Shared(root) if matches!(root.node(), KernelTermNode::MachineLiteral(_)));
                }
                return literal.constant_at(ty).is_some();
            }
            if self.variable().is_some() {
                return true;
            }
            if ty.format().bits() == 128
                && let Some(kind) = self.read_kind()
            {
                return LoadKind::of_type(ty.program_type()) == Some(kind);
            }
            if let Self::Old(_) = self {
                crate::instrumentation::record_deterministic_work(1);
            }
            if let Some(destination) = self.integer_conversion_destination() {
                if let Self::Shared(_) = self {
                    crate::instrumentation::record_deterministic_work(1);
                }
                return destination == ty;
            }
            if let Some((MachineCastSpelling::Generic, source, destination, operand)) = self.cast()
            {
                if destination != ty {
                    return false;
                }
                if ty.format().bits() > source.format().bits()
                    && ty.format().contains(source.format())
                {
                    ty = source;
                    self = operand;
                    continue;
                }
                return true;
            }
            return ty.format().bits() != 128;
        }
    }

    /// K6 makes `x == σ(x)` vacuous in either direction. Only compare the
    /// written child of a generic 32-bit sign cast with the opposite endpoint.
    pub(in crate::kernel) fn is_sign_cast32_pair(self, other: Self) -> bool {
        let casts = |cast: Self, operand: Self| {
            matches!(cast.cast(),
                Some((MachineCastSpelling::Generic, source, destination, child))
                    if crate::kernel::is_sign_cast32(source, destination)
                        && child.same_predicate_operand(operand))
        };
        casts(self, other) || casts(other, self)
    }

    pub(crate) fn cast(
        self,
    ) -> Option<(
        crate::kernel::MachineCastSpelling,
        MachineIntegerType,
        MachineIntegerType,
        Self,
    )> {
        match self.compound_operand(|head| matches!(head, WrittenCompoundPart::Cast(..))) {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineCast {
                    encoding,
                    source,
                    destination,
                    operand,
                } => Some((*encoding, *source, *destination, Self::Shared(operand))),
                _ => None,
            },
            Self::Old(OldMachineTerm::Cast {
                spelling,
                from,
                to,
                value,
            }) => Some((*spelling, *from, *to, Self::Old(value))),
            Self::Old(_) => None,
        }
    }

    pub(crate) fn variable(self) -> Option<&'a Variable> {
        match self.written_producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::Variable(variable) => Some(variable),
                node => match node.written_word_slot()? {
                    WrittenWordSlot::Leaf(
                        crate::kernel::execution_value::WrittenOperandLeaf::Variable(variable),
                        ..,
                    ) => Some(variable.variable()),
                    _ => None,
                },
            },
            Self::Old(OldMachineTerm::RetainedVariable(leaf)) => Some(leaf.variable()),
            Self::Old(_) => None,
        }
    }

    /// A shift count keeps its own width. Unsized arguments inherit the
    /// left operand's width, except for reads whose kind supplies one.
    pub(in crate::kernel) fn binary_right_format(
        self,
        operator: MachineBinaryOp,
        format: MachineIntegerType,
    ) -> MachineIntegerType {
        if !operator.is_shift() {
            return format;
        }
        let written = match self {
            Self::Shared(root) => Self::declared_format(root),
            Self::Old(OldMachineTerm::MemoryLoad(read)) => read.kind().written_integer_format(),
            Self::Old(OldMachineTerm::RetainedLiteral(_) | OldMachineTerm::SharedLeaf(_)) => {
                self.written_literal_bits().map(|(written, _)| written)
            }
            _ => self.word_argument().0,
        };
        written.unwrap_or(format)
    }

    pub(crate) fn binary(self) -> Option<(MachineIntegerType, MachineBinaryOp, [Self; 2])> {
        let (format, operator, children) = self.binary_roots()?;
        Some((format, operator, children.map(Self::Shared)))
    }

    pub(in crate::kernel) fn binary_roots(
        self,
    ) -> Option<(MachineIntegerType, MachineBinaryOp, [&'a KernelTerm; 2])> {
        match self.written_producer() {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineBinary {
                    format,
                    operator,
                    arguments,
                } => Some((*format, *operator, arguments.each_ref())),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedBinary {
                format,
                op,
                left,
                right,
            }) => Some((*format, *op, [left.root(), right.root()])),
            Self::Old(_) => None,
        }
    }

    pub(crate) fn unary(self) -> Option<(MachineIntegerType, MachineUnaryOp, Self)> {
        match self.written_producer() {
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineUnary {
                    format,
                    operator,
                    operand,
                } => Some((*format, *operator, Self::Shared(operand))),
                _ => None,
            },
            Self::Old(OldMachineTerm::RetainedUnary(unary)) => {
                let (format, op, operand) = unary.parts();
                Some((format, op, Self::Shared(operand)))
            }
            _ => None,
        }
    }

    /// The legacy signed-32 constant-offset shapes, inspected at the root.
    pub(crate) fn int32_add_const_base(self, value: u32) -> Option<Self> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Add, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let wanted = Some(WrittenMachineLeaf::Literal(
            MachineIntegerType::Int32,
            u128::from(value),
        ));
        if right.written_leaf() == wanted {
            Some(left)
        } else if left.written_leaf() == wanted {
            Some(right)
        } else {
            None
        }
    }

    pub(crate) fn int32_add_const_parts(self) -> Option<(Self, u32)> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Add, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            right.written_leaf()
        {
            Some((left, constant_u32(value)))
        } else if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            left.written_leaf()
        {
            Some((right, constant_u32(value)))
        } else {
            None
        }
    }

    pub(crate) fn int32_subtract_const_parts(self) -> Option<(Self, u32)> {
        let (MachineIntegerType::Int32, crate::kernel::MachineBinaryOp::Subtract, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int32, value)) =
            right.written_leaf()
        else {
            return None;
        };
        Some((left, constant_u32(value)))
    }

    /// Read the exact written bits, independently of the observation's type.
    pub(crate) fn written_literal_bits(self) -> Option<(MachineIntegerType, u128)> {
        match self.written_leaf()? {
            WrittenMachineLeaf::Literal(format, bits) => Some((format, bits)),
            _ => None,
        }
    }

    /// A literal at either 32- or 64-bit word width, with either signedness.
    pub(crate) fn is_written_word_literal(self) -> bool {
        self.written_literal_bits()
            .is_some_and(|(format, _)| matches!(format.format().bits(), 32 | 64))
    }

    /// The literal at this root, keeping its written width and signedness.
    pub(in crate::kernel) fn constant_at(
        self,
        format: MachineIntegerType,
    ) -> Option<MachineIntegerConstant> {
        let literal = match self {
            Self::Shared(root) => root.machine_literal()?,
            Self::Old(_) => self.written_literal()?,
        };
        literal.constant_at(format)
    }

    pub(crate) fn written_literal(self) -> Option<KernelMachineLiteral> {
        if let Self::Shared(root) = self
            && let KernelTermNode::MachineLiteral(literal) = root.node()
        {
            return (!matches!(literal, KernelMachineLiteral::Unmasked(..)))
                .then(|| literal.clone());
        }
        let (format, bits) = self.written_literal_bits()?;
        (bits <= format.format().mask()).then(|| KernelMachineLiteral::from_term_bits(format, bits))
    }

    /// A literal as written at this position, including an unmasked input.
    /// Do not evaluate a cast or project a literal from a call argument.
    pub(in crate::kernel) fn literal_root(self) -> Option<&'a KernelTerm> {
        let input = match self.written_producer() {
            Self::Shared(root) if matches!(root.node(), KernelTermNode::MachineLiteral(_)) => {
                crate::instrumentation::record_deterministic_work(1);
                return Some(root);
            }
            Self::Shared(root)
                if let Some(WrittenWordSlot::Leaf(
                    crate::kernel::execution_value::WrittenOperandLeaf::Literal(leaf),
                    ..,
                )) = root.node().written_word_slot() =>
            {
                crate::instrumentation::record_deterministic_work(1);
                return Some(leaf.root());
            }
            Self::Shared(_) => return None,
            Self::Old(word) => word,
        };
        let OldMachineTerm::RetainedLiteral(leaf) = input else {
            return None;
        };
        Some(leaf.root())
    }

    pub(crate) fn direct_literal(self) -> Option<&'a KernelMachineLiteral> {
        let KernelTermNode::MachineLiteral(literal) = self.literal_root()?.node() else {
            unreachable!("literal root")
        };
        Some(literal)
    }

    /// The low word of either direct 32-bit literal spelling, including a
    /// raw input with high bits. Numeric conversion separately checks range.
    pub(crate) fn direct_word32(self) -> Option<u32> {
        let (format, bits) = self.direct_literal()?.written_bits();
        matches!(
            format,
            MachineIntegerType::Int32 | MachineIntegerType::UInt32
        )
        .then_some(bits as u32)
    }

    /// Compare with the written endpoint constructed by the int32 segment
    /// lowering, including its ordinary add-one reductions.
    pub(crate) fn is_int32_successor_of(self, start: Self) -> bool {
        self.is_int32_sum_of(start, 1)
    }

    /// Whether this word is `start + length` as an int32 addition writes it.
    pub(crate) fn is_int32_sum_of(self, start: Self, length: u32) -> bool {
        let format = MachineIntegerType::Int32;
        let children = [
            KernelTerm::written_machine_operand_view(format, start),
            KernelTerm::int32_literal(length),
        ];
        let sum = KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, children.clone());
        let expected = crate::kernel::proof::equality_rewrite::rebuild_normalized_machine_node(
            &sum, &children,
        )
        .expect("int32 addition has a normalized result");
        crate::kernel::machine_operand_syntax_cmp(self, MachineOperandView::Shared(&expected))
            .is_eq()
    }

    pub(crate) fn written_word32_bits(self) -> Option<u128> {
        match self.written_literal_bits()? {
            (MachineIntegerType::Int32 | MachineIntegerType::UInt32, bits) => Some(bits),
            _ => None,
        }
    }

    pub(crate) fn written_word32(self) -> Option<u32> {
        self.written_word32_bits().map(|bits| bits as u32)
    }

    pub(crate) fn word32_constant(self) -> Option<u32> {
        match self {
            Self::Old(value) => value.as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.word32(),
        }
    }

    pub(crate) fn uint64_constant(self) -> Option<u64> {
        match self {
            Self::Old(value) => value.uint64_as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.unsigned64(),
        }
    }

    pub(crate) fn int64_constant(self) -> Option<i64> {
        match self {
            Self::Old(value) => value.int64_as_const(),
            Self::Shared(term) => term.machine_constant_reading()?.signed64(),
        }
    }

    /// The legacy int64 root-width range, without expanding a shared cast or
    /// arithmetic operand. Generic casts deliberately retain their old refusal.
    /// A root-local unsigned bound, shared by native comparison constructors
    /// and retained shift domains. It never consults facts or walks a prefix.
    pub(crate) fn unsigned32_upper_bound(self) -> u32 {
        if let Some(value) = self.written_word32() {
            return value;
        }
        if let Some((format, MachineBinaryOp::BitwiseAnd, [a, b])) = self.binary()
            && format.format().bits() == 32
        {
            return [a, b]
                .into_iter()
                .find_map(Self::written_word32)
                .unwrap_or(u32::MAX);
        }
        if let Some((MachineCastSpelling::UInt32From64, _, _, operand)) = self.cast()
            && let Some((MachineIntegerType::UInt64, MachineBinaryOp::ShiftRight, [_, count])) =
                operand.binary()
            && let Some(WrittenMachineLeaf::Literal(_, bits)) = count.written_leaf()
            && bits < 64
        {
            return (u64::MAX >> bits as u32).min(u32::MAX as u64) as u32;
        }
        u32::MAX
    }

    pub(crate) fn int64_width_interval(self) -> Option<(i64, i64)> {
        use crate::kernel::MachineCastSpelling as E;
        if let Some(WrittenMachineLeaf::Literal(MachineIntegerType::Int64, value)) =
            self.written_leaf()
        {
            return Some((constant_i64(value), constant_i64(value)));
        }
        match self.cast() {
            Some((E::Int64From32, _, _, _)) => {
                return Some((i64::from(i32::MIN), i64::from(i32::MAX)));
            }
            Some((E::Int64FromUInt32, _, _, _)) => return Some((0, i64::from(u32::MAX))),
            _ => {}
        }
        let (MachineIntegerType::Int64, MachineBinaryOp::BitwiseAnd, [left, right]) =
            self.binary()?
        else {
            return None;
        };
        let mask = left.int64_constant().or_else(|| right.int64_constant())?;
        (mask >= 0).then_some((0, mask))
    }

    pub(crate) fn root_width(self) -> Option<CarrierWidth> {
        match self {
            Self::Old(value) => crate::kernel::root_width(value),
            Self::Shared(term) => match term.node() {
                KernelTermNode::MachineBinary { format, .. }
                | KernelTermNode::MachineUnary { format, .. } => {
                    Some(CarrierWidth::of_machine_type(*format))
                }
                KernelTermNode::MachineCast { destination, .. }
                | KernelTermNode::IntegerToMachine { destination, .. }
                | KernelTermNode::BoolCast { destination, .. } => {
                    Some(CarrierWidth::of_machine_type(*destination))
                }
                KernelTermNode::ThreadHandle(_) | KernelTermNode::ApplicationCount(_) => {
                    Some(CarrierWidth::Bits64)
                }
                KernelTermNode::MachineLiteral(literal) => {
                    Some(CarrierWidth::of_machine_type(literal.written_bits().0))
                }
                KernelTermNode::MachineWordCall { .. }
                | KernelTermNode::Call { .. }
                | KernelTermNode::IntegerAddress { .. }
                | KernelTermNode::Variable(_)
                | KernelTermNode::FloatConvert { .. }
                | KernelTermNode::If { .. }
                | KernelTermNode::Fold(_)
                | KernelTermNode::Match(_) => None,
                KernelTermNode::MemoryLoad { kind, .. } => Some(CarrierWidth::of_load(*kind)),
                KernelTermNode::MachineObservationInput { observation, .. } => {
                    let producer = observation.written_producer();
                    Self::Shared(producer).root_width()
                }
                KernelTermNode::WrittenMachine(_) => term.node().written_word_slot()?.root_width(),
                _ => None,
            },
        }
    }

    #[track_caller]
    pub(crate) fn observe(self, ty: MachineIntegerType) -> Option<IntegerTerm> {
        if let Some(literal) = self.written_literal() {
            return Some(IntegerTerm::constant(literal.constant_at(ty)?.to_integer()));
        }
        if let Self::Shared(term) = self
            && matches!(
                term.node(),
                KernelTermNode::IntegerToMachine { .. } | KernelTermNode::BoolCast { .. }
            )
        {
            // Only an exact Integer-to-128 conversion is a wide observation.
            if ty.format().bits() == 128
                && !matches!(term.node(), KernelTermNode::IntegerToMachine { destination, .. } if *destination == ty)
            {
                return None;
            }
            let root = if let Some((destination, written)) = self.integer_conversion() {
                KernelTerm::integer_to_machine(destination, written.clone()).ok()?
            } else {
                term.clone()
            };
            return Some(IntegerTerm::Machine(
                SharedMachineIntegerTerm::observe_shared(
                    ty,
                    root.with_machine_observation_type(ty),
                )?,
            ));
        }
        if let Self::Shared(term) = self
            && matches!(term.node(), KernelTermNode::Call { .. })
        {
            // The bounded native 128-bit profile does not admit call roots.
            if ty.format().bits() == 128 {
                return None;
            }
            return Some(IntegerTerm::Machine(
                SharedMachineIntegerTerm::observe_call_root(
                    ty,
                    term.with_machine_observation_type(ty),
                )?,
            ));
        }
        if let Self::Shared(term) = self
            && term.node().written_word_slots().is_some()
            && let Some(call) = SharedMachineIntegerTerm::from_selected_word_call(ty, term)
        {
            return Some(IntegerTerm::Machine(call));
        }
        if let Self::Shared(term) = self {
            match term.node() {
                KernelTermNode::ApplicationCount(count) => {
                    if ty.format().bits() == 128 {
                        return None;
                    }
                    return Some(IntegerTerm::Machine(
                        SharedMachineIntegerTerm::count_observation(ty, &count.application),
                    ));
                }
                KernelTermNode::IntegerAddress {
                    address,
                    object_class,
                    ..
                } => {
                    if ty.format().bits() == 128 {
                        return None;
                    }
                    return Some(IntegerTerm::Machine(
                        SharedMachineIntegerTerm::address_observation(
                            ty,
                            address,
                            AddressObjectClass::new(object_class.clone()),
                        ),
                    ));
                }
                _ => {}
            }
            if matches!(
                term.node(),
                KernelTermNode::MachineObservationInput { .. } | KernelTermNode::WrittenMachine(_)
            ) {
                return self.observe_retained(ty);
            }
        }
        crate::kernel::machine_integer::format_audit::record_word_operator(ty, self);
        match self {
            Self::Shared(term)
                if ty.format().bits() == 128
                    && !matches!(term.node(), KernelTermNode::Variable(_))
                    && !matches!(self.read(), Some((_, _, kind))
                        if LoadKind::of_type(ty.program_type()) == Some(kind))
                    && !matches!(self.cast(), Some((MachineCastSpelling::Generic, source, destination, operand))
                        if destination == ty && operand.accepts_cast_operand(source)) =>
            {
                None
            }
            Self::Shared(term) => {
                let (read_ty, read) = if matches!(term.node(), KernelTermNode::MachineCast { .. }) {
                    shared_value_reading(ty, term)?
                } else {
                    (ty, term.clone())
                };
                if let KernelTermNode::MachineLiteral(value) = read.node() {
                    return Some(IntegerTerm::constant(
                        value.constant_at(read_ty)?.to_integer(),
                    ));
                }
                let observed_ty = match term.node() {
                    KernelTermNode::MachineCast {
                        encoding: MachineCastSpelling::Generic,
                        destination,
                        ..
                    } if *destination != ty
                        && ty.format().bits() <= 32
                        && ty.format().contains(destination.format()) =>
                    {
                        *destination
                    }
                    _ => ty,
                };
                Some(IntegerTerm::Machine(
                    SharedMachineIntegerTerm::observe_shared(
                        observed_ty,
                        term.with_machine_observation_type(observed_ty),
                    )?,
                ))
            }
            Self::Old(_) => self.observe_retained(ty),
        }
    }

    /// Read literal casts at their source width. Nonliteral inputs retain
    /// the outer spelling, even when the numeric reading skips a cast.
    fn observe_retained(self, ty: MachineIntegerType) -> Option<IntegerTerm> {
        if ty.format().bits() == 128 {
            crate::instrumentation::record_deterministic_work(1);
            if !ty.accepts_wide_operand(self) {
                return None;
            }
        }
        let mut input = self;
        let mut reading = ty;
        let mut observed = ty;
        let mut outer = true;
        while let Some((spelling, from, to, child)) = input.cast() {
            match cast_reading(reading, spelling, from, to)? {
                CastReading::Keep => break,
                CastReading::Destination => {
                    if outer {
                        observed = to;
                    }
                    reading = to;
                }
                CastReading::Operand(format) => {
                    reading = format;
                    input = child;
                }
            }
            outer = false;
        }
        if input.written_literal_bits().is_some() {
            let value = input.written_literal()?.constant_at(reading)?;
            return Some(IntegerTerm::constant(value.to_integer()));
        }
        Some(IntegerTerm::Machine(match self {
            Self::Shared(source) => {
                SharedMachineIntegerTerm::from_retained_input(observed, source)?
            }
            Self::Old(word) => SharedMachineIntegerTerm::intern(observed, word.clone()),
        }))
    }

    /// Whether a source can be selected as one atom. Keep literal roots
    /// separate: a written word is already a source, a typed literal is a
    /// value. Classifying a call or a conversion must not write its inputs.
    pub(in crate::kernel) fn has_read_source(self) -> bool {
        let Self::Shared(root) = self else {
            return true;
        };
        match root.node() {
            KernelTermNode::Variable(_)
            | KernelTermNode::ThreadHandle(_)
            | KernelTermNode::MemoryLoad { .. }
            | KernelTermNode::ApplicationCount(_)
            | KernelTermNode::IntegerAddress { .. }
            | KernelTermNode::MachineObservationInput { .. }
            | KernelTermNode::WrittenMachine(_)
            | KernelTermNode::BoolCast { .. }
            | KernelTermNode::IntegerToMachine { .. }
            | KernelTermNode::FloatRead(_) => true,
            KernelTermNode::ImportedScalar(_) => {
                self.variable().is_some() || self.read_kind().is_some()
            }
            KernelTermNode::Call { .. } => {
                matches!(root.ty(), KernelType::Program(ty) if MachineIntegerType::from_program_type(*ty).is_some())
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn int32_range_lengths_compare_the_normalized_written_sum() {
        use crate::kernel::test_terms as t;

        let _session = crate::kernel::VerificationSession::enter();
        let end = t::int32_var(Variable(990340));
        let start = t::int32_subtract(end.clone(), t::int32_literal(3));
        let exports = KernelTermExport::machine_export_count();
        let end = MachineOperandView::Shared(&end);
        let start = MachineOperandView::Shared(&start);
        assert!(end.is_int32_sum_of(start, 3));
        assert!(!end.is_int32_sum_of(start, 2));
        assert!(end.is_int32_sum_of(end, 0));
        assert!(
            MachineOperandView::Shared(&t::int32_literal(0))
                .is_int32_successor_of(MachineOperandView::Shared(&t::uint32_literal(u32::MAX)))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn observed_float_conversion_borrows_its_callee_and_original_argument() {
        use crate::kernel::{KernelFloatType, KernelTermExport};
        let _session = crate::kernel::VerificationSession::enter();
        for (format, name) in [
            (KernelFloatType::Float32, "c_float32_to_uint32"),
            (KernelFloatType::Float64, "c_float64_to_uint32"),
        ] {
            let input = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1_048_180),
            );
            let ty = MachineIntegerType::UInt32;
            let root = KernelTerm::numeric_float_convert(
                ty.program_type(),
                format.program_type(),
                input.clone(),
            )
            .unwrap();
            let value = SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap();
            let observed = KernelTerm::machine_observation_leaf(ty, value.clone());
            let before = KernelTermExport::machine_export_count();
            let floats = KernelTermExport::float_export_count();
            assert!(MachineOperandView::Shared(&root).word_call().is_none());
            let (actual, args) = MachineOperandView::Shared(&observed).word_call().unwrap();
            assert_eq!(actual, name);
            assert_eq!(args.len(), 1);
            assert!(matches!(args.get(0),Some(MachineOperandView::Shared(arg)) if arg == &input));
            assert!(!value.has_boxed_operand());
            assert!(!input.has_exported_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), before);
            assert_eq!(KernelTermExport::float_export_count(), floats);
        }
    }

    #[test]
    fn inspecting_conversions_and_unrelated_heads_leaves_the_argument_slots_unopened() {
        use crate::kernel::WrittenWordSlot as Slot;
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt32;
        let guard = StoredConditionTerm::variable(Variable(1_048_164));
        let value: SharedIntegerTerm = IntegerTerm::constant_i64(23).into();
        let boolean = KernelTerm::from_written_word_slot(
            ty,
            Slot::BoolCast(ty, guard.clone(), Default::default()),
        );
        let integer = KernelTerm::from_written_word_slot(
            ty,
            Slot::IntegerConversion(value.clone(), ty, Default::default()),
        );
        let exports = KernelTermExport::machine_export_count();
        for root in [&integer, &boolean] {
            let operand = MachineOperandView::Shared(root);
            assert!(operand.binary_roots().is_none());
            assert!(operand.unary().is_none());
            assert!(operand.literal_root().is_none());
            assert!(operand.variable().is_none());
            assert!(operand.counted_application().is_none());
            assert!(operand.match_scrutinee().is_none());
            assert!(operand.word_call().is_none());
            assert!(root.machine_literal().is_none());
            assert!(operand.fold().is_none());
            assert!(operand.conditional_view().is_none());
            assert!(operand.cast().is_none());
            assert!(operand.accepts_cast_operand(ty));
        }
        let boolean_input = MachineOperandView::Shared(&boolean);
        assert_eq!(boolean_input.boolean_conversion(), Some((ty, guard)));
        assert!(boolean_input.integer_conversion().is_none());
        let integer_input = MachineOperandView::Shared(&integer);
        assert_eq!(integer_input.integer_conversion(), Some((ty, value.root())));
        assert!(integer_input.boolean_conversion().is_none());
        assert!(!boolean.node().written_boolean_cast_has_native_output());
        assert!(
            matches!(integer.node().written_word_slot(), Some(Slot::IntegerConversion(_, _, output)) if output.get().is_none())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn importing_a_written_literal_preserves_bits_above_its_format() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 100) | 1;
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let exports = crate::kernel::KernelTermExport::machine_export_count();
            let input = KernelTerm::written_machine_literal(format, bits);
            let root = KernelTermImport::default()
                .machine_operator_input(&input, MachineIntegerType::UInt64)
                .unwrap();
            assert_eq!(
                root.ty(),
                &KernelType::Program(MachineIntegerType::UInt64.program_type())
            );
            let view = MachineOperandView::Shared(&root);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert_eq!(
                view.direct_literal().unwrap().written_bits(),
                (format, bits)
            );
            assert!(view.direct_literal().unwrap().constant_at(format).is_none());
            assert_eq!(
                view.direct_word32(),
                (format == MachineIntegerType::UInt32).then_some(1)
            );
            assert!(view.written_literal().is_none());
            let slot = KernelTerm::from_written_word_slot(
                format,
                WrittenWordSlot::rewritten_argument(input.clone()).unwrap(),
            );
            assert!(!MachineOperandView::Shared(&slot).accepts_cast_operand(format));
            assert!(MachineOperandView::Shared(&input).accepts_cast_operand(format));
            assert!(view.accepts_cast_operand(format));
            assert!(!view.accepts_cast_operand(MachineIntegerType::UInt128));
            assert!(root.machine_literal().is_none());
            assert!(root.machine_constant_reading().is_none());
            assert_eq!(root.with_machine_observation_type(format), input);
            assert!(!root.has_exported_machine_leaf());
            assert_eq!(
                crate::kernel::KernelTermExport::machine_export_count(),
                exports
            );
        }
    }

    #[test]
    fn written_literals_read_each_carrier_without_exporting_or_folding() {
        use MachineIntegerType::*;
        let formats = [
            Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128,
        ];
        let _session = crate::kernel::VerificationSession::enter();
        for source in formats {
            let bits = source.format().mask();
            let written = KernelTerm::written_machine_literal(source, bits);
            assert_eq!(
                MachineOperandView::Shared(&written).written_literal_bits(),
                Some((source, bits))
            );
            let typed = KernelTerm::machine_word(source, bits);
            let before = KernelTermExport::machine_export_count();
            for view in [
                MachineOperandView::Shared(&written),
                MachineOperandView::Shared(&typed),
            ] {
                let literal = view.direct_literal().unwrap();
                assert_eq!(literal.written_bits(), (source, bits));
                assert_eq!(view.written_literal().as_ref(), Some(literal));
                for destination in formats {
                    let expected = (destination == source
                        || destination.format().bits() == 32 && source.format().bits() == 32)
                        .then_some(bits);
                    assert_eq!(literal.constant_at(destination).map(|v| v.bits()), expected);
                    assert_eq!(view.accepts_cast_operand(destination), expected.is_some());
                    assert_eq!(
                        view.observe(destination),
                        expected.map(|bits| IntegerTerm::constant(
                            MachineIntegerConstant::from_term_bits(destination.format(), bits)
                                .to_integer(),
                        )),
                    );
                }
            }
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
        let one = KernelTerm::int32_literal(1);
        let sum =
            KernelTerm::machine_binary_shared(Int32, MachineBinaryOp::Add, [one.clone(), one]);
        assert_eq!(MachineOperandView::Shared(&sum).written_literal(), None);
        assert_eq!(MachineOperandView::Shared(&sum).direct_literal(), None);
    }

    #[test]
    fn unsized_literal_roots_keep_high_bits_across_native_word_slots() {
        let _session = crate::kernel::VerificationSession::enter();
        let bits = (1u128 << 100) | 1;
        for format in [
            MachineIntegerType::Int8,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
        ] {
            let root = KernelTerm::written_machine_literal(format, bits);
            let view = MachineOperandView::Shared(&root);
            assert_eq!(view.written_literal_bits(), Some((format, bits)));
            assert!(view.written_literal().is_none());
            assert_ne!(root, KernelTerm::machine_word(format, bits));
            let before = KernelTermExport::machine_export_count();
            let stored = crate::kernel::StoredMachineTerm::from_root(root.clone()).unwrap();
            assert_eq!(stored.operand_root(), &root);
            assert_eq!(
                stored.operand_view().written_literal_bits(),
                Some((format, bits))
            );
            assert!(
                stored
                    .operand_view()
                    .direct_literal()
                    .unwrap()
                    .constant_at(format)
                    .is_none()
            );
            let observed = stored.operand_view().retain(MachineIntegerType::UInt64);
            assert_eq!(observed.ty(), MachineIntegerType::UInt64);
            let producer = observed.written_producer();
            assert_eq!(
                MachineOperandView::Shared(producer).written_literal_bits(),
                Some((format, bits))
            );
            assert_eq!(producer.with_machine_observation_type(format), root);
            assert_eq!(KernelTermExport::machine_export_count(), before);
        }
    }

    #[test]
    fn conversion_observations_normalize_nested_calls_without_exporting_the_cast() {
        use crate::kernel::{
            CompareRelation, KernelTermExport, KernelType, ProgramType, StoredConditionTerm,
            VerificationSession,
        };
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "observed_value".into(),
            vec![KernelTerm::int32_literal(3)],
        );
        let measured: SharedIntegerTerm = MachineOperandView::Shared(&call)
            .observe(format)
            .unwrap()
            .into();
        let guard = StoredConditionTerm::word32_compare_views(
            format,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&call),
                MachineOperandView::Shared(&KernelTerm::int32_literal(1)),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        for root in [
            KernelTerm::integer_to_machine(format, measured.root().clone()).unwrap(),
            KernelTerm::bool_cast(format, guard.kernel_operand()).unwrap(),
        ] {
            assert!(root.has_opaque_observation_boundary());
            for ty in [
                format,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
            ] {
                let expected = SharedMachineIntegerTerm::observe_shared(
                    ty,
                    root.with_machine_observation_type(ty),
                )
                .unwrap();
                assert_eq!(
                    MachineOperandView::Shared(&root).observe(ty),
                    Some(IntegerTerm::Machine(expected))
                );
            }
            assert!(
                MachineOperandView::Shared(&root)
                    .observe(MachineIntegerType::UInt128)
                    .is_none()
            );
            assert!(!root.has_cached_machine_leaf());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn conversion_observations_preserve_numeric_identity_and_wide_refusals() {
        use crate::kernel::{KernelTermExport, StoredConditionTerm, VerificationSession};
        use MachineIntegerType as Ty;
        let _session = VerificationSession::enter();
        let integer: SharedIntegerTerm = IntegerTerm::Variable(Variable(990320)).into();
        let guard = StoredConditionTerm::variable(Variable(990321));
        let formats = [Ty::UInt8, Ty::Int32, Ty::UInt64, Ty::Int128, Ty::UInt128];
        let exports = KernelTermExport::integer_export_count();
        for destination in formats {
            let conversions = [
                KernelTerm::integer_to_machine(destination, integer.root().clone()).unwrap(),
                KernelTerm::bool_cast(destination, guard.kernel_operand()).unwrap(),
            ];
            for root in conversions {
                for observation in formats {
                    let observed = MachineOperandView::Shared(&root).observe(observation);
                    let integer_conversion =
                        matches!(root.node(), KernelTermNode::IntegerToMachine { .. });
                    if observation.format().bits() == 128
                        && !(integer_conversion && observation == destination)
                    {
                        assert!(observed.is_none());
                    } else {
                        let Some(IntegerTerm::Machine(machine)) = observed else {
                            panic!("expected a symbolic conversion at {observation:?}")
                        };
                        assert_eq!(machine.ty(), observation);
                        assert_eq!(
                            machine.producer(),
                            &root.with_machine_observation_type(observation)
                        );
                    }
                    assert_eq!(KernelTermExport::integer_export_count(), exports);
                    assert!(!root.has_cached_machine_leaf());
                }
            }
        }
    }

    #[test]
    fn checking_casts_preserve_sign_pairs_and_compose_narrowings_without_export() {
        use crate::kernel::{KernelTermExport, test_terms as t};
        use MachineIntegerType::{Int16, Int32, Int64, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let sum = t::int32_add(
            t::int32_var(Variable(990301)),
            t::int32_var(Variable(990302)),
        );
        let cast = |from, to, operand| {
            KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, from, to, operand)
        };
        enum Shape {
            Keep,
            Chain,
            Direct,
            Original,
        }
        use Shape::*;
        // Expected results for destinations UInt32, Int32 and Int16.
        for (original, source, shapes) in [
            (Int16, UInt32, [Keep, Direct, Original]),
            (Int16, Int32, [Direct, Keep, Original]),
            (UInt32, UInt32, [Keep, Direct, Direct]),
            (UInt32, Int32, [Chain, Keep, Direct]),
            (Int32, UInt32, [Keep, Chain, Direct]),
            (Int32, Int32, [Direct, Keep, Direct]),
            (Int64, UInt32, [Keep, Chain, Chain]),
            (Int64, Int32, [Chain, Keep, Chain]),
        ] {
            let child = if matches!(original, Int32 | UInt32) {
                sum.with_machine_observation_type(original)
            } else {
                t::machine_variable(original, Variable(990303))
            };
            let root = cast(original, source, child.clone());
            let shared = SharedMachineIntegerTerm::from_shared(source, root.clone()).unwrap();
            for (destination, shape) in [UInt32, Int32, Int16].into_iter().zip(shapes) {
                let expected = match shape {
                    Keep => root.clone(),
                    Chain => cast(source, destination, root.clone()),
                    Direct => cast(original, destination, child.clone()),
                    Original => child.clone(),
                };
                let exports = KernelTermExport::machine_export_count();
                let result = shared.checking_cast_operand(destination);
                assert_eq!(result.ty(), destination);
                assert_eq!(
                    result.producer(),
                    &expected,
                    "{original:?} -> {source:?} -> {destination:?}"
                );
                assert!(!result.has_boxed_operand());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }

    #[test]
    fn observing_retained_casts_uses_source_width_and_keeps_the_supplied_spelling() {
        use crate::kernel::test_terms::{int32_literal, int32_variable};
        use MachineIntegerType::{Int32, Int64, UInt32, UInt128};
        let _session = crate::kernel::VerificationSession::enter();
        let literal = KernelTerm::fixture_written_cast(Int32, Int64, int32_literal(u32::MAX));
        let variable = int32_variable(990_402);
        let named = KernelTerm::fixture_written_cast(Int32, Int64, variable.clone());
        let typed =
            KernelTerm::machine_cast_shared(MachineCastSpelling::Generic, Int32, Int64, variable);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            MachineOperandView::Shared(&literal).observe(Int64),
            Some(IntegerTerm::constant_i64(-1))
        );
        assert!(
            MachineOperandView::Shared(&literal)
                .observe(UInt32)
                .is_none()
        );
        assert!(
            MachineOperandView::Shared(&named)
                .observe(UInt128)
                .is_none()
        );
        let Some(IntegerTerm::Machine(observation)) =
            MachineOperandView::Shared(&named).observe(Int64)
        else {
            panic!("named widening");
        };
        assert_eq!(observation.ty(), Int64);
        assert_eq!(observation.shared_operand(), Some(&typed));
        assert_eq!(observation.written_producer(), &named);
        assert!(!named.written_compound_has_native_output());
        assert!(!literal.written_compound_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn checking_literal_casts_preserve_the_destination_carrier() {
        use crate::kernel::machine_integer::FORMATS;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for written in FORMATS {
            let literal = KernelTerm::machine_word(written, written.format().mask());
            for source in FORMATS {
                let root = literal.with_machine_observation_type(source);
                let KernelTermNode::MachineLiteral(value) = root.node() else {
                    panic!("expected literal")
                };
                // Only the two 32-bit types accept one another's literal spelling.
                let admitted = written == source
                    || (written.format().bits() == 32 && source.format().bits() == 32);
                let reading = value.constant_at(source);
                assert_eq!(reading.is_some(), admitted, "{written:?} at {source:?}");
                let Some(reading) = reading else { continue };
                assert_eq!(reading.bits(), source.format().mask());
                for destination in FORMATS {
                    let cast = root.checking_machine_cast(source, destination);
                    let expected_format = if source == destination {
                        written
                    } else {
                        destination
                    };
                    let expected_bits = if source.format().is_signed() {
                        destination.format().mask()
                    } else {
                        source.format().mask() & destination.format().mask()
                    };
                    assert_eq!(cast.ty(), &KernelType::Program(destination.program_type()));
                    assert_eq!(
                        MachineOperandView::Shared(&cast).written_literal_bits(),
                        Some((expected_format, expected_bits)),
                        "{written:?} read as {source:?} converted to {destination:?}"
                    );
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn cached_machine_constants_follow_operator_width_and_literal_shift_rules() {
        use crate::kernel::test_terms as t;
        use MachineBinaryOp::*;
        use MachineIntegerType as Ty;
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for ty in crate::kernel::machine_integer::FORMATS {
            let literal = |n: i64| KernelTerm::machine_word(ty, n as u128);
            // Exercise each public reading of the cache independently of
            // the operands' written syntax.
            let check = |term: &KernelTerm, bits: Option<u64>| {
                let view = MachineOperandView::Shared(term);
                let (word, signed, unsigned) = match ty {
                    Ty::Int32 | Ty::UInt32 => (bits.map(|n| n as u32), None, None),
                    Ty::Int64 => (None, bits.map(|n| n as i64), None),
                    Ty::UInt64 => (None, bits.map(|n| n as i64), bits),
                    _ => (None, None, None),
                };
                assert_eq!(view.word32_constant(), word, "{term:?}");
                assert_eq!(view.int64_constant(), signed, "{term:?}");
                assert_eq!(view.uint64_constant(), unsigned, "{term:?}");
                assert!(matches!(
                    term.node(),
                    KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                ));
            };
            let complement = |operand: KernelTerm| {
                KernelTerm::machine_unary_shared(
                    ty,
                    MachineUnaryOp::BitwiseNot,
                    operand.with_machine_observation_type(ty),
                )
            };
            for (operand, accepts) in [
                (
                    t::int32_literal(u32::MAX),
                    matches!(ty, Ty::Int32 | Ty::UInt32),
                ),
                (t::int64_literal(-1), ty == Ty::Int64),
                (
                    t::uint64_literal(u64::MAX),
                    matches!(ty, Ty::Int64 | Ty::UInt64),
                ),
            ] {
                check(&complement(operand), accepts.then_some(0));
            }
            let evaluate = |op: MachineBinaryOp, a: i64, b: i64| -> Option<u64> {
                match ty {
                    Ty::Int32 | Ty::UInt32 => {
                        op.evaluate_word32(ty, a as u32, b as u32).map(u64::from)
                    }
                    Ty::Int64 => op.evaluate_int64(a, b).map(|n| n as u64),
                    Ty::UInt64 => op.evaluate_uint64(a as u64, b as u64),
                    _ => None,
                }
            };
            for a in [
                0,
                1,
                -1,
                i32::MIN as i64,
                i32::MAX as i64,
                i64::MIN,
                i64::MAX,
            ] {
                check(&complement(literal(a)), Some(!a as u64));
                for b in [0, 1, -1, 31, 32, 63, 64] {
                    for op in [
                        Add, Subtract, Multiply, Divide, Remainder, ShiftLeft, ShiftRight,
                        BitwiseAnd, BitwiseOr, BitwiseXor,
                    ] {
                        let inner = t::binary(ty, op, literal(a), literal(b));
                        let bits = evaluate(op, a, b);
                        check(&inner, bits);
                        // At 64 bits a computed shift count is never a literal.
                        let shifted = match ty {
                            Ty::Int32 | Ty::UInt32 => {
                                bits.and_then(|n| evaluate(ShiftRight, a, n as i64))
                            }
                            _ => None,
                        };
                        check(
                            &t::binary(ty, ShiftRight, literal(a), inner.clone()),
                            shifted,
                        );
                        check(
                            &t::binary(ty, Add, inner, literal(1)),
                            bits.and_then(|n| evaluate(Add, n as i64, 1)),
                        );
                    }
                }
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn wide_shifts_require_a_literal_count_that_fits_the_width() {
        use crate::kernel::test_terms as t;
        use MachineIntegerType::{Int32, Int64, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        for format in [Int64, UInt64] {
            for (count, count_format, expected) in [
                (t::int32_literal(63), Int32, Some(1)),
                (t::uint64_literal(64), UInt64, None),
                (t::int64_literal(-1), Int64, None),
                (t::uint64_literal(1 << 32), UInt64, None),
                (
                    t::binary(
                        UInt64,
                        MachineBinaryOp::Add,
                        t::uint64_literal(1),
                        t::uint64_literal(0),
                    ),
                    UInt64,
                    None,
                ),
            ] {
                let root = t::binary(
                    format,
                    MachineBinaryOp::ShiftRight,
                    t::uint64_literal(u64::MAX),
                    count,
                );
                // TODO(M5-delete): retain the three import checks until written operators disappear.
                let exports = KernelTermExport::machine_export_count();
                let arithmetic =
                    SharedMachineIntegerTerm::arithmetic_observation(format, root.clone()).unwrap();
                let argument = crate::kernel::PureFunctionArgument::from(arithmetic.clone());
                let imported = KernelTermImport::default().argument(&argument);
                let observed =
                    KernelTerm::retained_machine_operand(format, MachineOperandView::Shared(&root));
                assert!(!arithmetic.has_boxed_operand());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                for path in [&root, &imported, arithmetic.producer(), &observed] {
                    let KernelTermNode::MachineBinary { arguments, .. } = path.node() else {
                        panic!("expected shift")
                    };
                    assert_eq!(
                        arguments[1].ty(),
                        &KernelType::Program(count_format.program_type())
                    );
                }
                let operand = MachineOperandView::Shared(&root);
                if format == Int64 {
                    assert_eq!(operand.int64_constant(), expected.map(|_| -1));
                } else {
                    assert_eq!(operand.uint64_constant(), expected);
                }
            }
        }
    }

    #[test]
    fn mixed_width_shift_keeps_the_count_read_at_its_own_type_and_point() {
        use MachineIntegerType::*;
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
        let address = Address::symbolic(Variable(10994032));
        for (format, kind, count_format) in [
            (Int64, LoadKind::Int32, Int32),
            (UInt64, LoadKind::UInt32, UInt32),
            (
                UInt32,
                LoadKind::of_type(ProgramType::Int64).unwrap(),
                Int64,
            ),
        ] {
            use crate::kernel::test_terms as t;
            let count = t::read_root(count_format, point.clone(), address.clone(), kind);
            let exports = KernelTermExport::machine_export_count();
            let root = t::binary(
                format,
                MachineBinaryOp::ShiftRight,
                t::machine_variable(format, Variable(10994033)),
                count.clone(),
            );
            let KernelTermNode::MachineBinary { arguments, .. } = root.node() else {
                panic!("retained shift");
            };
            assert_eq!(
                arguments[1].ty(),
                &KernelType::Program(count_format.program_type())
            );
            assert_eq!(arguments[1], count);
            let (source, cell, load) = MachineOperandView::Shared(&arguments[1])
                .written_read_point()
                .unwrap();
            assert!(source.written_read_key() == point.written_read_key());
            assert_eq!((cell, load), (address.clone(), kind));
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }

    #[test]
    fn operand_views_keep_declared_width_operand_order_and_exact_bounds() {
        use crate::kernel::machine_integer::{Operation, bounds, identity};
        use crate::kernel::test_terms::machine_variable;
        let _session = crate::kernel::VerificationSession::enter();
        for ty in [
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            MachineIntegerType::Int64,
            MachineIntegerType::UInt64,
        ] {
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
                MachineBinaryOp::ShiftRight,
            ] {
                let left = machine_variable(ty, Variable(956100));
                let right = KernelTerm::machine_word(ty, 2);
                let shared =
                    KernelTerm::machine_binary_shared(ty, op, [left.clone(), right.clone()]);
                let observation = SharedMachineIntegerTerm::from_shared(ty, shared).unwrap();
                let source = IntegerTerm::Machine(observation.clone());
                let l = MachineOperandView::Shared(&left).observe(ty).unwrap();
                let r = IntegerTerm::constant_i64(2);
                let operation = match op {
                    MachineBinaryOp::Add => Some(Operation::Add),
                    MachineBinaryOp::Subtract => Some(Operation::Subtract),
                    MachineBinaryOp::Multiply => Some(Operation::Multiply),
                    _ => None,
                };
                let expected =
                    operation.map(|operation| (ty, operation.exact(l.clone(), r.clone())));
                assert_eq!(identity::mathematical(&source), expected);
                let additive = matches!(op, MachineBinaryOp::Add | MachineBinaryOp::Subtract);
                assert_eq!(
                    identity::additive_mathematical(&source),
                    additive.then_some(expected).flatten()
                );
                let view = observation.operand_view();
                let (format, operator, [a, b]) = view.binary().unwrap();
                assert_eq!((format, operator), (ty, op));
                assert_eq!(a.observe(ty), Some(l));
                assert_eq!(b.observe(ty), Some(r));
                for upper in [false, true] {
                    let result = bounds::operation_bound(&observation, upper);
                    assert_eq!(
                        result.is_some(),
                        matches!(op, MachineBinaryOp::Divide | MachineBinaryOp::ShiftRight)
                            || op == MachineBinaryOp::Remainder
                                && (upper || ty.format().is_signed())
                    );
                }
                assert!(!observation.has_boxed_operand());
            }
        }
    }

    #[test]
    fn operand_view_observation_preserves_format_admission() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt32;
        use crate::kernel::test_terms as t;
        let shared = KernelTerm::machine_binary_shared(
            ty,
            MachineBinaryOp::Add,
            [
                t::machine_variable(ty, Variable(956101)),
                t::machine_literal(ty, 0),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        for observed_ty in [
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
        ] {
            let actual = MachineOperandView::Shared(&shared).observe(observed_ty);
            if observed_ty.format().bits() == 128 {
                assert!(actual.is_none());
                continue;
            }
            let Some(IntegerTerm::Machine(machine)) = actual else {
                panic!("expected observation at {observed_ty:?}");
            };
            assert_eq!(machine.ty(), observed_ty);
            assert_eq!(
                machine.shared_operand(),
                Some(&shared.with_machine_observation_type(observed_ty))
            );
            assert!(!machine.has_boxed_operand());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[cfg(test)]
mod cast_tests {
    use super::*;

    /// Both sign casts survive in the producer. Rule W reads through both
    /// when computing its Integer value or building a signed domain.
    #[test]
    fn a_sign_cast_of_a_sign_cast_is_observed_through_both() {
        use MachineIntegerType::{Int32, UInt32};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (outer, inner) in [(Int32, UInt32), (UInt32, Int32)] {
            let a = crate::kernel::test_terms::machine_variable(outer, Variable(985006));
            let root = KernelTerm::machine_cast_shared(
                MachineCastSpelling::Generic,
                inner,
                outer,
                KernelTerm::machine_cast_shared(
                    MachineCastSpelling::Generic,
                    outer,
                    inner,
                    a.clone(),
                ),
            );
            let observed = MachineOperandView::Shared(&root)
                .observe(outer)
                .expect("nested sign casts");
            let operand = MachineOperandView::Shared(&a).observe(outer).unwrap();
            let IntegerTerm::Machine(machine) = &observed else {
                panic!("symbolic observation")
            };
            assert_eq!(machine.shared_operand(), Some(&root));
            assert_ne!(observed, operand);
            assert_eq!(observed.value_read(), operand.value_read());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if outer == Int32 {
                // Builds its operands' observations; it panicked before.
                crate::kernel::Proposition::signed_arithmetic_domain_views(
                    Int32,
                    MachineBinaryOp::Add,
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Shared(&KernelTerm::int32_literal(0)),
                );
            }
        }
    }

    #[test]
    fn shared_widening_ranges_preserve_signedness_without_exporting() {
        use crate::kernel::{KernelType, MachineCastSpelling as E};
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(985004),
        );
        for _ in 0..96 {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        for (encoding, source, destination, expected) in [
            (
                E::Int64From32,
                MachineIntegerType::Int32,
                MachineIntegerType::Int64,
                Some((i64::from(i32::MIN), i64::from(i32::MAX))),
            ),
            (
                E::Int64FromUInt32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                Some((0, i64::from(u32::MAX))),
            ),
            (
                E::UInt64From32,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt64FromInt32,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt64FromInt64,
                MachineIntegerType::Int64,
                MachineIntegerType::UInt64,
                None,
            ),
            (
                E::UInt32From64,
                MachineIntegerType::UInt64,
                MachineIntegerType::UInt32,
                None,
            ),
            (
                E::Generic,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int64,
                None,
            ),
        ] {
            let cast = KernelTerm::machine_cast_shared(
                encoding,
                source,
                destination,
                root.with_machine_observation_type(source),
            );
            let machine = SharedMachineIntegerTerm::from_shared(destination, cast).unwrap();
            assert_eq!(machine.operand_view().int64_width_interval(), expected);
            assert!(!machine.has_boxed_operand());
            let explicit = encoding
                .unary(source, destination)
                .on_variable(Variable(985005));
            let explicit = MachineOperandView::Shared(&explicit);
            assert_eq!(explicit.int64_width_interval(), expected);
            let (operator, operand) = explicit.bitvector_unary().unwrap();
            assert_eq!(operator, encoding.unary(source, destination));
            assert_eq!(operand.variable(), Some(&Variable(985005)));
        }
    }

    #[test]
    fn checking_cast_cache_survives_restore_but_not_a_new_verification() {
        use crate::kernel::{KernelType, MachineCastSpelling as E};
        let mut term = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(985003),
        );
        {
            let _session = crate::kernel::VerificationSession::enter();
            let retained_state = crate::kernel::VerificationSession::capture_state();
            for _ in 0..96 {
                term = KernelTerm::machine_cast_shared(
                    E::Generic,
                    MachineIntegerType::Int32,
                    MachineIntegerType::Int32,
                    term,
                );
            }
            let expected =
                term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8);
            assert!(crate::kernel::VerificationSession::restore_state(
                &retained_state
            ));
            crate::kernel::eval::begin_load_origin_epoch();
            let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8)
            });
            assert_eq!(actual, expected);
            assert!(
                work <= 2,
                "restoring proof state rewalked the cast chain: {work}"
            );
        }
        let _session = crate::kernel::VerificationSession::enter();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            term.checking_machine_cast(MachineIntegerType::Int32, MachineIntegerType::Int8)
        });
        assert!(
            work >= 96,
            "another verification reused the previous cast cache: {work}"
        );
    }

    #[test]
    fn conversion_readings_require_containment_and_keep_the_written_source() {
        use crate::kernel::test_terms::machine_variable;
        use MachineCastSpelling::{Generic, Int64FromUInt32, UInt64FromInt32};
        use MachineIntegerType::{Int8, Int16, Int32, Int64, UInt8, UInt16, UInt32, UInt64};
        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        for (encoding, source, destination, observation, expected) in [
            (Generic, Int8, Int16, Int32, Some(Int8)),
            (Generic, UInt8, UInt16, Int32, Some(UInt8)),
            (Generic, Int32, Int16, Int32, Some(Int16)),
            (Generic, UInt32, Int16, UInt16, None),
            (Generic, Int8, Int32, Int64, None),
            (Generic, UInt8, UInt32, Int16, None),
            (Int64FromUInt32, UInt32, Int64, Int64, Some(UInt32)),
            (UInt64FromInt32, Int32, UInt64, UInt64, Some(UInt64)),
        ] {
            let operand = machine_variable(source, Variable(985001));
            let cast =
                KernelTerm::machine_cast_shared(encoding, source, destination, operand.clone());
            let reading = shared_value_reading(observation, &cast);
            let actual = MachineOperandView::Shared(&cast).observe(observation);
            let Some(format) = expected else {
                assert!(reading.is_none());
                assert!(actual.is_none());
                continue;
            };
            let expected_root = if format == source { &operand } else { &cast };
            assert_eq!(reading, Some((format, expected_root.clone())));
            let observed = actual.expect("admitted cast");
            let IntegerTerm::Machine(value) = observed.value_read() else {
                panic!("variable reading")
            };
            assert_eq!(value.ty(), format);
            assert_eq!(value.shared_operand(), Some(expected_root));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
