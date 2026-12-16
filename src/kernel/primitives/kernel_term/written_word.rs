//! Written machine inputs whose argument formats need not be known.
use super::*;
use crate::kernel::execution_value::WrittenOperandLeaf;
use std::sync::OnceLock;

pub(super) mod compound;
mod exact_call;
mod exact_key;
mod predicate;
use compound::WrittenCompound;
pub(crate) use compound::WrittenCompoundPart;
pub(in crate::kernel::primitives) use exact_key::ExactWrittenKey;
pub(super) use exact_key::owned_atom_from_root as exact_atom_from_root;
pub(in crate::kernel) use predicate::PredicateWord;

#[derive(Debug)]
pub(super) enum WrittenWordInput {
    Word(WrittenWordSlot),
    Call(WrittenWordCall),
}

/// A word-only call owns its name and ordered producers independently of its result format.
#[derive(Debug)]
pub(crate) struct WrittenWordCall {
    name: String,
    slots: Arc<[WrittenWordSlot]>,
    native: OnceLock<OldMachineTerm>,
    exact_key: OnceLock<Option<exact_call::ExactCallKey>>,
}

impl WrittenWordCall {
    fn new(name: String, slots: impl IntoIterator<Item = WrittenWordSlot>) -> Self {
        Self {
            name,
            slots: slots.into_iter().collect(),
            native: OnceLock::new(),
            exact_key: OnceLock::new(),
        }
    }

    // Reuse the ordered arguments at a new observation width. The call's
    // own output and key stay local to the new use.
    fn retained_input(&self) -> Self {
        Self {
            name: self.name.clone(),
            slots: self.slots.clone(),
            native: OnceLock::new(),
            exact_key: OnceLock::new(),
        }
    }

    pub(in crate::kernel) fn parts(&self) -> (&str, &[WrittenWordSlot]) {
        (&self.name, &self.slots)
    }

    fn exact_key(&self) -> Option<&exact_call::ExactCallKey> {
        self.exact_key
            .get_or_init(|| exact_call::ExactCallKey::from_call(self))
            .as_ref()
    }

    #[cfg(test)]
    pub(crate) fn has_native_output(&self) -> bool {
        self.native.get().is_some()
    }

    fn word(&self) -> &OldMachineTerm {
        self.native
            .get_or_init(|| OldMachineTerm::PureFunctionApplication {
                name: self.name.clone(),
                arguments: self.slots.iter().map(|slot| slot.word().clone()).collect(),
            })
    }
}

/// A mixed call in an unsized word slot owns its selected arguments.
#[derive(Debug)]
pub(crate) struct WrittenMixedCall {
    name: String,
    slots: Box<[ApplicationSlot]>,
    /// The callee's declared result type, kept from the written call.
    declared: crate::kernel::DeclaredResultType,
    native: OnceLock<OldMachineTerm>,
}

impl WrittenMixedCall {
    fn new(
        name: String,
        slots: Box<[ApplicationSlot]>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        // Build each algebraic argument's key now, so the leaf's key
        // compares keys and never builds one while hashed.
        for slot in &slots {
            if let ApplicationSlot::Input(PureFunctionArgument::Algebraic(argument)) = slot {
                argument.storage_key();
            }
        }
        Self {
            name,
            slots,
            declared,
            native: OnceLock::new(),
        }
    }

    pub(in crate::kernel) fn with_slots(&self, slots: Vec<ApplicationSlot>) -> Self {
        Self::new(self.name.clone(), slots.into(), self.declared.clone())
    }

    pub(in crate::kernel) fn parts(&self) -> (&str, &[ApplicationSlot]) {
        (&self.name, &self.slots)
    }

    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    pub(crate) fn arity(&self) -> usize {
        self.slots.len()
    }

    pub(crate) fn argument(&self, index: usize, import: &mut KernelTermImport) -> KernelTerm {
        crate::instrumentation::record_deterministic_work(1);
        let slot = &self.slots[index];
        slot.retained_compound_machine_argument()
            .cloned()
            .unwrap_or_else(|| import.argument(slot.written()))
    }

    /// The selected application whose call root this slot opens to. Its
    /// arguments are the slots' written arguments, as the native word holds them.
    pub(in crate::kernel::primitives) fn application(&self) -> SharedPureApplication {
        crate::instrumentation::record_deterministic_work(self.slots.len() + 1);
        SharedPureApplication::from_written_slots(
            self.name.clone(),
            &self.slots,
            self.declared.clone(),
        )
    }

    #[cfg(test)]
    pub(crate) fn has_native_output(&self) -> bool {
        self.native.get().is_some()
    }

    fn word(&self) -> &OldMachineTerm {
        self.native.get_or_init(|| {
            crate::instrumentation::record_deterministic_work(self.slots.len() + 1);
            OldMachineTerm::ClickFunctionApplication {
                name: self.name.clone(),
                arguments: self
                    .slots
                    .iter()
                    .map(|slot| slot.written().clone())
                    .collect(),
                declared: self.declared.clone(),
            }
        })
    }
}

impl WrittenWordInput {
    pub(super) fn new(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                Self::from_call(name, arguments.into_iter().map(WrittenWordSlot::from))
            }
            word => Self::Word(word.into()),
        }
    }

    pub(super) fn from_call(
        name: String,
        slots: impl IntoIterator<Item = WrittenWordSlot>,
    ) -> Self {
        Self::Call(WrittenWordCall::new(name, slots))
    }

    /// Only a caller that requests the whole legacy word needs this output.
    pub(super) fn value(&self) -> &OldMachineTerm {
        match self {
            Self::Word(slot) => slot.written(),
            Self::Call(call) => call.word(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum WrittenWordSlot {
    /// A call builder already owns this argument and knows its result carrier.
    Produced(StoredMachineTerm),
    Call(WrittenWordCall),
    MixedCall(WrittenMixedCall),
    Leaf(WrittenOperandLeaf, OnceLock<OldMachineTerm>),
    Read(WrittenMachineRead, OnceLock<OldMachineTerm>),
    Address(Box<Address>, AddressObjectClass, OnceLock<OldMachineTerm>),
    IntegerConversion(
        SharedIntegerTerm,
        MachineIntegerType,
        OnceLock<OldMachineTerm>,
    ),
    /// A floating argument keeps its own width, including when a rewrite
    /// selects an atom in place of an arithmetic operation.
    Float(KernelTerm),
    Compound(Arc<WrittenCompound>),
    BoolCast(
        MachineIntegerType,
        StoredConditionTerm,
        OnceLock<OldMachineTerm>,
    ),
}

impl From<StoredMachineTerm> for WrittenWordSlot {
    fn from(producer: StoredMachineTerm) -> Self {
        Self::Produced(producer)
    }
}

impl From<OldMachineTerm> for WrittenWordSlot {
    fn from(word: OldMachineTerm) -> Self {
        match word {
            OldMachineTerm::RetainedVariable(variable) => {
                Self::Leaf(WrittenOperandLeaf::Variable(variable), OnceLock::new())
            }
            OldMachineTerm::RetainedLiteral(leaf) => {
                Self::Leaf(WrittenOperandLeaf::Literal(leaf), OnceLock::new())
            }
            OldMachineTerm::SharedLeaf(leaf) => {
                Self::Leaf(WrittenOperandLeaf::Shared(leaf), OnceLock::new())
            }
            OldMachineTerm::PureApplicationCount(call) => Self::Produced(
                StoredMachineTerm::from_root(KernelTerm::application_count(&call)).expect("count"),
            ),
            OldMachineTerm::IntegerAddress(address, class) => {
                Self::Address(address, class, OnceLock::new())
            }
            OldMachineTerm::IntegerToMachine { value, destination } => {
                Self::IntegerConversion(value, destination, OnceLock::new())
            }
            OldMachineTerm::FloatArithmetic(operation) => Self::Float(operation.root()),
            OldMachineTerm::RetainedBinary {
                format,
                op,
                left,
                right,
            } => {
                let root = KernelTerm::machine_binary_shared(
                    format,
                    op,
                    [left.root().clone(), right.root().clone()],
                );
                Self::Produced(StoredMachineTerm::from_root(root).expect("binary word"))
            }
            OldMachineTerm::RetainedUnary(unary) => Self::Produced(
                StoredMachineTerm::from_root(unary.root()).expect("typed unary word"),
            ),
            word @ (OldMachineTerm::Cast { .. }
            | OldMachineTerm::If { .. }
            | OldMachineTerm::RangeFold { .. }
            | OldMachineTerm::AlgebraicMatch { .. }) => {
                Self::Compound(Arc::new(WrittenCompound::new(word)))
            }
            OldMachineTerm::BoolCast { to, value } => Self::BoolCast(to, value, OnceLock::new()),
            OldMachineTerm::PureFunctionApplication { name, arguments } => {
                Self::untyped_call(name, arguments.into_iter().map(Self::from))
            }
            OldMachineTerm::ClickFunctionApplication {
                name,
                arguments,
                declared,
            } => Self::mixed_call(name, arguments, declared),
            OldMachineTerm::MemoryLoad(read) => Self::Read(read, OnceLock::new()),
        }
    }
}

impl KernelTerm {
    /// Rebuild a changed word call at the consumer's observation width.
    /// Only a conversion to an integer supplies a typed float operand here.
    pub(in crate::kernel) fn rebuilt_machine_word_call(
        format: MachineIntegerType,
        name: String,
        arguments: Vec<WrittenWordSlot>,
    ) -> Self {
        if let Some(conversion) = Self::word_call_conversion(format, &name, &arguments) {
            return conversion;
        }
        Self::written_word_call(format, name, arguments)
    }

    pub(super) fn word_call_conversion(
        format: MachineIntegerType,
        name: &str,
        arguments: &[WrittenWordSlot],
    ) -> Option<Self> {
        use crate::kernel::primitives::float_conversion::numeric_float_conversion_types;
        let [argument] = arguments else {
            return None;
        };
        let (source, target) = numeric_float_conversion_types(name)?;
        MachineIntegerType::from_program_type(target)?;
        let input = argument.numeric_operand(source);
        Some(
            Self::numeric_float_convert(target, source, input)
                .expect("conversion signature")
                .with_machine_observation_type(format),
        )
    }
}

impl WrittenWordSlot {
    /// Borrow a conversion's retained operand. Nested signatures determine
    /// their own source types, independently of the outer observation.
    fn float_input(&self, format: KernelFloatType) -> KernelTerm {
        let ty = format.program_type();
        match self.written_leaf() {
            Some(WrittenMachineLeaf::Variable(name)) => {
                return KernelTerm::variable(KernelType::Program(ty), name);
            }
            Some(WrittenMachineLeaf::Literal(carrier, bits)) => {
                return format.written_literal(carrier, bits);
            }
            _ => {}
        }
        match self {
            Self::Read(read, _) if read.written_read_parts().2 == format.load_kind() => {
                let (point, address, _) = read.written_read_parts();
                KernelTerm::float_read(format, point.clone(), address.shared().clone())
            }
            Self::Float(root) if root.ty() == &KernelType::Program(ty) => root.clone(),
            Self::MixedCall(call) => {
                let mut import = KernelTermImport::for_exact_field_inputs();
                let arguments = call
                    .slots
                    .iter()
                    .enumerate()
                    .map(|(index, slot)| {
                        let carrier = match slot {
                            ApplicationSlot::Input(PureFunctionArgument::SharedMachine(value)) => {
                                Some(value.clone())
                            }
                            _ => None,
                        };
                        (call.argument(index, &mut import), carrier)
                    })
                    .collect();
                KernelTerm::float_call(format, call.name.clone(), arguments)
            }
            _ => KernelTerm::exact_scalar_input(ty, WrittenWordInput::Word(self.retained_input())),
        }
    }
}

impl WrittenWordSlot {
    pub(in crate::kernel) fn mixed_call(
        name: String,
        arguments: impl IntoIterator<Item = PureFunctionArgument>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        Self::MixedCall(WrittenMixedCall::new(
            name,
            arguments.into_iter().map(ApplicationSlot::new).collect(),
            declared,
        ))
    }

    /// The selected expression of an argument that has a root. Unsized
    /// calls, addresses and descriptors keep their own operand forms.
    pub(crate) fn syntax_root(&self) -> Option<&KernelTerm> {
        match self {
            Self::Produced(value) => Some(value.operand_root()),
            Self::Compound(value) => Some(value.argument_root()),
            Self::Float(root) => Some(root),
            Self::Leaf(leaf, _) => {
                let (_, MachineOperandView::Shared(root)) = leaf.argument() else {
                    unreachable!("retained leaf")
                };
                Some(root)
            }
            Self::Call(_)
            | Self::MixedCall(_)
            | Self::Read(..)
            | Self::Address(..)
            | Self::IntegerConversion(..)
            | Self::BoolCast(..) => None,
        }
    }

    /// The address this slot retains for a written `p as uint64`.
    pub(crate) fn written_address(&self) -> Option<&Address> {
        match self {
            Self::Address(address, ..) => Some(address),
            _ => None,
        }
    }

    pub(crate) fn match_scrutinee(&self) -> Option<&StoredAlgebraicTerm> {
        let Self::Compound(word) = self else {
            return None;
        };
        let Some(WrittenCompoundPart::Match(scrutinee, _)) = word.parts().first() else {
            return None;
        };
        Some(scrutinee)
    }

    /// Supply a retained call for an argument whose result has no known carrier.
    pub(in crate::kernel) fn untyped_call(
        name: String,
        slots: impl IntoIterator<Item = Self>,
    ) -> Self {
        Self::Call(WrittenWordCall::new(name, slots))
    }

    /// A substitution in a word-only call supplies a new producer. A
    /// variable still has no written width, even if it has a typed root.
    pub(in crate::kernel) fn rewritten_argument(root: KernelTerm) -> Option<Self> {
        if let Some(leaf) = root.written_operand_leaf() {
            return Some(Self::Leaf(leaf, OnceLock::new()));
        }
        match root.node() {
            KernelTermNode::BoolCast {
                destination,
                operand,
            } => {
                return Some(Self::BoolCast(
                    *destination,
                    StoredConditionTerm::from_root(operand.clone())?,
                    OnceLock::new(),
                ));
            }
            KernelTermNode::IntegerToMachine {
                destination,
                operand,
            } => {
                return Some(Self::IntegerConversion(
                    SharedIntegerTerm::from_root(operand.clone()),
                    *destination,
                    OnceLock::new(),
                ));
            }
            KernelTermNode::IntegerAddress {
                address,
                object_class,
                ..
            } => {
                return Some(Self::Address(
                    Box::new(address.written().ok()?.clone()),
                    AddressObjectClass::new(object_class.clone()),
                    OnceLock::new(),
                ));
            }
            _ => {}
        }
        if let Some(read) = root.integer_read_form() {
            let read = match read {
                IntegerReadForm::Slot(read, _) => read.clone(),
                IntegerReadForm::Descriptor { .. } => {
                    let (point, address, kind) = root.written_read_descriptor()?;
                    WrittenMachineRead::named(point.clone(), Box::new(address), kind)
                }
            };
            return Some(Self::Read(read, OnceLock::new()));
        }
        Some(Self::Produced(StoredMachineTerm::from_root(root)?))
    }

    pub(in crate::kernel) fn argument(
        &self,
    ) -> (Option<MachineIntegerType>, MachineOperandView<'_>) {
        crate::instrumentation::record_deterministic_work(1);
        match self {
            Self::Produced(producer) => (Some(producer.format()), producer.operand_view()),
            Self::Leaf(leaf, _) => leaf.argument(),
            _ => MachineOperandView::from(self.written()).word_argument(),
        }
    }

    pub(in crate::kernel) fn is_float_arithmetic(&self) -> bool {
        matches!(self, Self::Float(root)
            if matches!(root.node(), KernelTermNode::FloatBinary { .. } | KernelTermNode::FloatNegate { .. }))
    }

    pub(in crate::kernel) fn written_leaf(&self) -> Option<WrittenMachineLeaf> {
        match self {
            Self::Leaf(leaf, _) => Some(leaf.leaf()),
            Self::Produced(producer) => producer.operand_view().written_leaf(),
            Self::Float(root) => match root.node() {
                KernelTermNode::Variable(name) => Some(WrittenMachineLeaf::Variable(*name)),
                KernelTermNode::FloatLiteral { carrier, bits } => {
                    Some(WrittenMachineLeaf::Literal(*carrier, *bits))
                }
                _ => None,
            },
            _ => None,
        }
    }

    pub(in crate::kernel) fn has_written_source(&self) -> bool {
        match self {
            Self::Leaf(..) => false,
            Self::Compound(word) => word.has_written_source(),
            Self::Produced(producer)
                if let MachineOperandView::Shared(root) = producer.operand_view()
                    && matches!(
                        root.node(),
                        KernelTermNode::MachineBinary { .. } | KernelTermNode::MachineUnary { .. }
                    ) =>
            {
                root.retains_written_arithmetic_source()
            }
            _ => true,
        }
    }

    pub(in crate::kernel) fn written_read_point(
        &self,
    ) -> Option<(&ProgramPoint, Address, LoadKind)> {
        match self {
            Self::Read(read, _) => {
                let (point, address, kind) = read.written_read_parts();
                Some((point, address.clone(), kind))
            }
            Self::Produced(producer) => producer.operand_view().written_read_point(),
            _ => None,
        }
    }

    pub(crate) fn word(&self) -> &OldMachineTerm {
        crate::instrumentation::record_deterministic_work(1);
        self.written()
    }

    pub(in crate::kernel) fn written(&self) -> &OldMachineTerm {
        match self {
            Self::Produced(producer) => producer.old_form(),
            Self::Call(call) => call.word(),
            Self::MixedCall(call) => call.word(),
            Self::Leaf(leaf, word) => word.get_or_init(|| leaf.word()),
            Self::Read(read, word) => word.get_or_init(|| read.clone().into_word()),
            Self::Address(address, class, word) => {
                word.get_or_init(|| OldMachineTerm::IntegerAddress(address.clone(), class.clone()))
            }
            Self::IntegerConversion(value, destination, word) => {
                word.get_or_init(|| OldMachineTerm::IntegerToMachine {
                    value: value.clone(),
                    destination: *destination,
                })
            }
            Self::Float(root) => root.float_written_word().expect("floating argument"),
            Self::Compound(operation) => operation.word(),
            Self::BoolCast(to, value, word) => word.get_or_init(|| OldMachineTerm::BoolCast {
                to: *to,
                value: value.clone(),
            }),
        }
    }
}

impl KernelWrittenMachine {
    /// The address this written word retains for a written `p as uint64`.
    pub(crate) fn written_address(&self) -> Option<&Address> {
        match self.source.as_ref() {
            WrittenWordInput::Word(slot) => slot.written_address(),
            WrittenWordInput::Call(_) => None,
        }
    }
}

impl KernelTerm {
    /// Transform the selected numeric inputs of an opaque word.
    /// A pure application has no argument signature. Keep the declarations
    /// on its individual operands, including reads of a different width.
    pub(in crate::kernel) fn map_word_slot_roots(
        &self,
        mut map: impl FnMut(&KernelTerm) -> Option<KernelTerm>,
    ) -> Option<Self> {
        use WrittenWordSlot as Slot;
        let KernelType::Program(ty) = self.ty() else {
            return None;
        };
        enum Step<'a> {
            Slot(&'a WrittenWordSlot),
            Call(&'a WrittenWordCall),
            Finish(&'a WrittenWordCall),
        }

        let mut pending = vec![match self.node() {
            KernelTermNode::MachineObservationInput { observation, .. } => {
                Step::Slot(observation.written_call_slot()?)
            }
            node => match node.written_word_input()? {
                WrittenWordInput::Word(slot) => Step::Slot(slot),
                WrittenWordInput::Call(call) => Step::Call(call),
            },
        }];
        let mut changed = false;
        let mut values: Vec<WrittenWordSlot> = Vec::new();
        while let Some(step) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match step {
                Step::Slot(Slot::Call(call)) | Step::Call(call) => {
                    pending.push(Step::Finish(call));
                    pending.extend(call.slots.iter().rev().map(Step::Slot));
                }
                Step::Finish(call) => {
                    let args = values.split_off(values.len() - call.slots.len());
                    if let [arg] = args.as_slice()
                        && let Some(WrittenMachineLeaf::Literal(carrier, bits)) = arg.written_leaf()
                        && let Some((carrier, bits)) =
                            crate::kernel::primitives::float_conversion::folded_word_conversion(
                                &call.name, carrier, bits,
                            )
                    {
                        changed = true;
                        values.push(Slot::rewritten_argument(
                            KernelTerm::written_machine_literal(carrier, bits),
                        )?);
                    } else {
                        values.push(Slot::untyped_call(call.name.clone(), args));
                    }
                }
                Step::Slot(slot) => {
                    let root = match slot {
                        Slot::Produced(producer) => producer.operand_root().clone(),
                        Slot::Compound(compound) => compound.argument_root().clone(),
                        Slot::Address(..) => slot.opened(MachineIntegerType::UInt64),
                        Slot::Leaf(WrittenOperandLeaf::Variable(_), _) => {
                            slot.opened(MachineIntegerType::Int32)
                        }
                        Slot::Float(root) => root.clone(),
                        Slot::BoolCast(format, guard, _) => {
                            KernelTerm::bool_cast(*format, guard.kernel_operand()).ok()?
                        }
                        Slot::Read(read, _) => {
                            let (at, address, kind) = read.written_read_parts();
                            match kind {
                                LoadKind::Float32 | LoadKind::Float64 => {
                                    let width = if kind == LoadKind::Float32 {
                                        KernelFloatType::Float32
                                    } else {
                                        KernelFloatType::Float64
                                    };
                                    KernelTerm::float_read(
                                        width,
                                        at.clone(),
                                        address.shared().clone(),
                                    )
                                }
                                LoadKind::Algebraic(_) => {
                                    values.push(Slot::Read(read.clone(), OnceLock::new()));
                                    continue;
                                }
                                _ => read.producer(kind.written_integer_format()?),
                            }
                        }
                        Slot::Leaf(..) | Slot::IntegerConversion(..) | Slot::MixedCall(_) => {
                            values.push(slot.retained_input());
                            continue;
                        }
                        Slot::Call(_) => unreachable!("handled above"),
                    };
                    let next = map(&root)?;
                    if next == root {
                        values.push(slot.retained_input());
                        continue;
                    }
                    changed = true;
                    values.push(if let KernelTermNode::FloatRead(read) = next.node() {
                        let kind = FloatOperandView::from_shared(&next)?.format().load_kind();
                        Slot::Read(read.written_read(kind), OnceLock::new())
                    } else if FloatOperandView::from_shared(&next).is_some() {
                        Slot::Float(next)
                    } else {
                        Slot::rewritten_argument(next)?
                    });
                }
            }
        }
        Some(if changed {
            values.pop()?.numeric_operand(*ty)
        } else {
            self.clone()
        })
    }
}

impl WrittenWordSlot {
    // Keep the producer of an unchanged input when another argument changes.
    // Copying a sibling reuses its nested argument list without filling
    // any native output caches.
    pub(in crate::kernel) fn retained_input(&self) -> Self {
        match self {
            Self::Produced(producer) => Self::Produced(producer.clone()),
            Self::Call(call) => Self::Call(call.retained_input()),
            Self::MixedCall(call) => {
                crate::instrumentation::record_deterministic_work(call.slots.len());
                Self::MixedCall(
                    call.with_slots(
                        call.slots
                            .iter()
                            .map(ApplicationSlot::retained_input)
                            .collect(),
                    ),
                )
            }
            Self::Leaf(leaf, _) => Self::Leaf(leaf.clone(), OnceLock::new()),
            Self::Read(read, _) => Self::Read(read.clone(), OnceLock::new()),
            Self::Address(address, class, _) => {
                Self::Address(address.clone(), class.clone(), OnceLock::new())
            }
            Self::IntegerConversion(value, format, _) => {
                Self::IntegerConversion(value.clone(), *format, OnceLock::new())
            }
            Self::Float(root) => Self::Float(root.clone()),
            Self::Compound(compound) => Self::Compound(compound.clone()),
            Self::BoolCast(format, guard, _) => {
                Self::BoolCast(*format, guard.clone(), OnceLock::new())
            }
        }
    }
}

impl KernelTerm {
    /// The structured root a written machine word denotes, built from the
    /// slot it retains. It is exactly the root that importing the word's
    /// written form would build, so a normalizer that continues on it sees
    /// the same producers the written word names.
    pub(crate) fn opened_written_machine(&self) -> Option<KernelTerm> {
        let KernelTermNode::WrittenMachine(written) = self.node() else {
            return None;
        };
        Some(KernelTermImport::for_exact_field_inputs().open_machine_input(written.format, self))
    }
}

impl KernelTermImport {
    /// Read one scalar input at its use site. Exact fields keep their
    /// supplied slots. Ordinary observations select registered names and
    /// retain a mixed call's application for later argument queries.
    pub(in crate::kernel) fn open_machine_input(
        &mut self,
        result: MachineIntegerType,
        term: &KernelTerm,
    ) -> KernelTerm {
        match term.node().written_word_input().expect("machine input") {
            WrittenWordInput::Call(call) => call.opened(result),
            WrittenWordInput::Word(slot) => match slot {
                WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(name), _)
                    if let Some(read) = self.registered_variable_read(result, name.variable()) =>
                {
                    read
                }
                WrittenWordSlot::MixedCall(call) if !self.exact_field_inputs => {
                    Self::click_call_root(result, &call.application())
                }
                _ => slot.opened(result),
            },
        }
    }
}

impl WrittenWordCall {
    pub(super) fn typed(
        &self,
        result: MachineIntegerType,
        import: &mut KernelTermImport,
    ) -> Option<KernelTerm> {
        KernelTerm::word_call_conversion(result, &self.name, &self.slots).or_else(|| {
            import.machine_word_call(result, &self.name, MachineCallWords::Written(&self.slots))
        })
    }

    // A call with a bare argument has no complete argument signature.
    // Keep its selected slots, including the spelling of nested calls.
    pub(super) fn retained(&self, result: MachineIntegerType) -> KernelTerm {
        KernelTerm::from_written_word_input(result, WrittenWordInput::Call(self.retained_input()))
    }

    fn opened(&self, result: MachineIntegerType) -> KernelTerm {
        self.typed(result, &mut KernelTermImport::for_exact_field_inputs())
            .unwrap_or_else(|| self.retained(result))
    }
}

impl KernelTerm {
    /// Use the width carried by the spelling of this argument. A bare
    /// variable has no written width, even in a typed application.
    pub(super) fn arithmetic_call_argument(&self) -> Option<Self> {
        let width = match self.node() {
            KernelTermNode::ApplicationCount(_) | KernelTermNode::ThreadHandle(_) => {
                return Some(self.with_machine_observation_type(MachineIntegerType::UInt64));
            }
            KernelTermNode::MachineLiteral(literal) => literal.written_bits().0,
            KernelTermNode::MachineUnary { format, .. }
            | KernelTermNode::MachineBinary { format, .. } => *format,
            KernelTermNode::MachineCast { destination, .. } => *destination,
            _ => return None,
        };
        (!self.has_machine_conversions()).then(|| self.with_machine_observation_type(width))
    }
}

impl WrittenWordSlot {
    /// Only arguments with a known format enter an arithmetic call. The
    /// result's observation width says nothing about an unsized operand.
    pub(super) fn arithmetic_call_argument(&self) -> Option<KernelTerm> {
        crate::instrumentation::record_deterministic_work(1);
        let root = match self {
            Self::Leaf(leaf, _) => {
                let (format, MachineOperandView::Shared(root)) = leaf.argument() else {
                    unreachable!("retained leaf")
                };
                return Some(root.with_machine_observation_type(format?));
            }
            Self::Produced(producer) => return producer.operand_root().arithmetic_call_argument(),
            Self::Compound(compound) => {
                let WrittenCompoundPart::Cast(_, _, destination) = compound.parts().first()? else {
                    return None;
                };
                compound.opened(*destination)
            }
            Self::Call(_)
            | Self::MixedCall(_)
            | Self::Read(..)
            | Self::Address(..)
            | Self::IntegerConversion(..)
            | Self::BoolCast(..)
            | Self::Float(_) => return None,
        };
        (!root.has_machine_conversions()).then_some(root)
    }

    pub(in crate::kernel) fn opened(&self, result: MachineIntegerType) -> KernelTerm {
        let carrier = KernelType::Program(result.program_type());
        match self {
            Self::Produced(producer) => producer
                .operand_root()
                .with_machine_observation_type(result),
            Self::Leaf(WrittenOperandLeaf::Literal(leaf) | WrittenOperandLeaf::Shared(leaf), _) => {
                leaf.root().with_machine_observation_type(result)
            }
            Self::Leaf(WrittenOperandLeaf::Variable(variable), _) => {
                KernelTerm::intern(carrier, KernelTermNode::Variable(*variable.variable()))
            }
            Self::BoolCast(destination, guard, _) => KernelTerm::intern(
                carrier,
                KernelTermNode::BoolCast {
                    destination: *destination,
                    operand: guard.kernel_operand(),
                },
            ),
            // A selected wide read keeps its owned slot; any other exact read
            // is the producer's descriptor.
            Self::Read(read, _) => {
                let (_, _, kind) = read.written_read_parts();
                if result.format().bits() == 128
                    && LoadKind::of_type(result.program_type()) == Some(kind)
                {
                    KernelTerm::from_owned_machine_read(result, read.clone())
                } else {
                    read.producer(result)
                }
            }
            Self::Address(address, class, _)
                if matches!(
                    result,
                    MachineIntegerType::Int64 | MachineIntegerType::UInt64
                ) =>
            {
                KernelTerm::numeric_address_term(result, address, class.clone())
            }
            Self::IntegerConversion(value, destination, _) => KernelTerm::intern(
                carrier,
                KernelTermNode::IntegerToMachine {
                    destination: *destination,
                    operand: value.root().clone(),
                },
            ),
            // The call root shares `KernelTermImport::machine_call` with the
            // native call's import.
            Self::MixedCall(call) => {
                KernelTermImport::for_exact_field_inputs().machine_call(result, &call.application())
            }
            // C evaluation refuses a pointer-to-integer cast narrower than 64
            // bits as `RuntimeError::PointerConversion`.
            Self::Address(..) => {
                unreachable!("integer address observed at machine format {result:?}")
            }
            Self::Compound(compound) => compound.opened(result),
            Self::Float(root) => KernelTerm::from_written_word_input(
                result,
                WrittenWordInput::Word(Self::Float(root.clone())),
            ),
            // TODO(M5-delete): a borrowed call still needs its argument slots
            // when opened at the observation width.
            Self::Call(call) => call.opened(result),
        }
    }
}

impl KernelTermNode {
    fn written_word_input(&self) -> Option<&WrittenWordInput> {
        Some(match self {
            KernelTermNode::WrittenMachine(KernelWrittenMachine { source: value, .. }) => value,
            KernelTermNode::ImportedScalar(KernelImportedScalar {
                source: ImportedScalarSource::Exact(value) | ImportedScalarSource::Observed(value),
                ..
            }) => value,
            _ => return None,
        })
    }

    pub(crate) fn written_word_slot(&self) -> Option<&WrittenWordSlot> {
        match self.written_word_input()? {
            WrittenWordInput::Word(slot) => Some(slot),
            WrittenWordInput::Call(_) => None,
        }
    }

    /// The retained library call a written word slot holds, when its
    /// arguments mix retained forms.
    pub(crate) fn written_word_mixed_call(&self) -> Option<&WrittenMixedCall> {
        match self.written_word_slot()? {
            WrittenWordSlot::MixedCall(call) => Some(call),
            _ => None,
        }
    }

    /// Surface raises casts and choices over leaves through their typed
    /// roots. Folds and matches still use their binder-aware raising path.
    pub(crate) fn written_word_compound_term(
        &self,
        format: MachineIntegerType,
    ) -> Option<KernelTerm> {
        let WrittenWordSlot::Compound(word) = self.written_word_slot()? else {
            return None;
        };
        word.parts()
            .iter()
            .all(|part| {
                !matches!(
                    part,
                    WrittenCompoundPart::Fold(..) | WrittenCompoundPart::Match(..)
                )
            })
            .then(|| word.opened(format))
    }

    /// Inspect the guard and destination of a written Boolean cast.
    pub(crate) fn written_word_boolean_cast(
        &self,
    ) -> Option<(MachineIntegerType, &StoredConditionTerm)> {
        let WrittenWordSlot::BoolCast(destination, guard, _) = self.written_word_slot()? else {
            return None;
        };
        Some((*destination, guard))
    }

    #[cfg(test)]
    pub(crate) fn written_boolean_cast_has_native_output(&self) -> bool {
        matches!(self.written_word_slot(), Some(WrittenWordSlot::BoolCast(_, _, native)) if native.get().is_some())
    }

    #[cfg(test)]
    pub(crate) fn written_call_has_native_output(&self) -> bool {
        if let Self::MachineObservationInput { observation, .. } = self {
            return matches!(observation.written_call_slot(), Some(WrittenWordSlot::Call(call)) if call.native.get().is_some());
        }
        self.written_word_call_input()
            .is_some_and(WrittenWordCall::has_native_output)
    }

    /// An observation may retain a call as a single argument slot. In either
    /// position its name and operands are available without opening output.
    pub(crate) fn written_word_slots(&self) -> Option<(&str, &[WrittenWordSlot])> {
        Some(self.written_word_call_input()?.parts())
    }

    pub(in crate::kernel::primitives) fn nested_int32_word_call_key(
        &self,
    ) -> Option<ExactWrittenKey<'_>> {
        let (name, slots) = self.written_word_slots()?;
        // A call with an unsized child is opaque to the native arithmetic
        // importer. Reserved floating-point conversions use a separate route.
        if !slots
            .iter()
            .any(|slot| matches!(slot, WrittenWordSlot::Call(_)))
            || crate::kernel::primitives::float_conversion::numeric_float_conversion_types(name)
                .is_some()
        {
            return None;
        }
        self.exact_written_call_key()
    }

    pub(in crate::kernel::primitives) fn exact_written_call_key(
        &self,
    ) -> Option<ExactWrittenKey<'_>> {
        // The checked carrier expects a machine producer, not an imported
        // observation whose surrounding type boundary may differ.
        let Self::WrittenMachine(_) = self else {
            return None;
        };
        let call = self.written_word_call_input()?;
        call.exact_key()
            .map(|key| ExactWrittenKey::Call(std::borrow::Cow::Borrowed(key)))
    }

    pub(in crate::kernel::primitives) fn selected_call_input(&self) -> Option<WrittenWordSlot> {
        Some(WrittenWordSlot::Call(
            self.written_word_call_input()?.retained_input(),
        ))
    }

    pub(super) fn written_word_call_input(&self) -> Option<&WrittenWordCall> {
        match self.written_word_input()? {
            WrittenWordInput::Call(call) => Some(call),
            WrittenWordInput::Word(WrittenWordSlot::Call(call)) => Some(call),
            WrittenWordInput::Word(_) => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

    /// Each slot opens to exactly the root its written word imports to.
    #[test]
    fn opening_word_calls_preserves_widths_and_unsized_arguments_without_native_output() {
        use crate::kernel::test_terms::{int32_variable, uint64_literal};
        use MachineIntegerType as T;
        let _session = crate::kernel::VerificationSession::enter();
        let slot = |root| WrittenWordSlot::rewritten_argument(root).expect("word input");
        let bare = int32_variable(997_609);
        let literal = uint64_literal(11);
        let x = KernelTerm::written_machine_literal(T::UInt8, 19);
        let field =
            StoredMachineTerm::from_root(x.with_machine_observation_type(T::Int64)).unwrap();
        let typed = KernelTerm::written_word_call(
            T::Int32,
            "sized".into(),
            [field.into(), slot(literal.clone())],
        );
        let opaque = KernelTerm::written_word_call(
            T::Int32,
            "outer".into(),
            [
                WrittenWordSlot::untyped_call("inner".into(), [slot(bare.clone())]),
                slot(literal.clone()),
            ],
        );
        let conversion = KernelTerm::written_word_call(
            T::Int64,
            "c_float32_to_uint32".into(),
            [WrittenWordSlot::untyped_call(
                "c_int32_to_float32".into(),
                [slot(bare.clone())],
            )],
        );

        let exports = KernelTermExport::machine_export_count();
        let float_exports = KernelTermExport::float_export_count();
        let opened = typed.opened_written_machine().unwrap();
        assert_eq!(
            opened,
            KernelTerm::machine_word_call(T::Int32, "sized".into(), vec![x, literal])
        );
        let unchanged = opaque.opened_written_machine().unwrap();
        assert_eq!(unchanged, opaque);
        let (_, [WrittenWordSlot::Call(inner), _]) = unchanged.node().written_word_slots().unwrap()
        else {
            panic!("nested call");
        };
        assert_eq!(inner.parts().0, "inner");
        let (format, argument) = inner.parts().1[0].argument();
        assert_eq!(format, None);
        assert_eq!(argument.variable(), Some(&Variable(997_609)));
        assert!(!inner.has_native_output());

        let float =
            KernelTerm::numeric_float_convert(ProgramType::Float32, ProgramType::Int32, bare)
                .unwrap();
        let converted =
            KernelTerm::numeric_float_convert(ProgramType::UInt32, ProgramType::Float32, float)
                .unwrap();
        assert_eq!(
            conversion.opened_written_machine().unwrap(),
            converted.with_machine_observation_type(T::Int64)
        );
        for root in [&typed, &opaque, &conversion] {
            assert!(!root.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), float_exports);
    }

    #[test]
    fn written_machine_slots_open_to_the_root_their_written_word_imports() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        use crate::kernel::test_terms as t;
        use MachineIntegerType as Ty;

        let _session = crate::kernel::VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(997_601));
        let count = SharedPureApplication::intern(
            "slice".into(),
            vec![PureFunctionArgument::Value(crate::kernel::int32(
                crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    Variable(997_602),
                ),
            ))],
        );
        let words = [
            ("literal", OldMachineTerm::uint64_constant(17)),
            ("variable", OldMachineTerm::var(Variable(997_603))),
            ("count", OldMachineTerm::PureApplicationCount(count)),
            (
                "exact read",
                OldMachineTerm::read_named(
                    point.clone().for_exact_read(),
                    address.clone(),
                    LoadKind::Int32,
                ),
            ),
            (
                "indexed read",
                OldMachineTerm::read_named(
                    point.clone().for_indexed_cell_read(),
                    address.clone(),
                    LoadKind::Bits64,
                ),
            ),
            (
                "wide read",
                OldMachineTerm::read_named(
                    point.clone().for_exact_read(),
                    address.clone(),
                    LoadKind::Int128,
                ),
            ),
            (
                "address",
                OldMachineTerm::IntegerAddress(
                    Box::new(address.clone()),
                    AddressObjectClass::new(Some(CAccessClass::Scalar(CScalarClass::Int))),
                ),
            ),
            (
                "integer conversion",
                OldMachineTerm::IntegerToMachine {
                    value: SharedIntegerTerm::from_root(KernelTerm::variable(
                        KernelType::Integer,
                        Variable(997_604),
                    )),
                    destination: Ty::Int64,
                },
            ),
            (
                "boolean cast",
                OldMachineTerm::BoolCast {
                    to: Ty::UInt8,
                    value: StoredConditionTerm::variable(Variable(997_605)),
                },
            ),
            (
                "binary",
                t::int32_add(t::int32_variable(997_606), t::int32_literal(1))
                    .written_operator()
                    .unwrap(),
            ),
            (
                "compound",
                OldMachineTerm::legacy_cast(
                    crate::kernel::MachineCastSpelling::UInt64From32,
                    Box::new(OldMachineTerm::var(Variable(997_607))),
                ),
            ),
            (
                "mixed call",
                OldMachineTerm::ClickFunctionApplication {
                    name: "pick".into(),
                    arguments: vec![
                        PureFunctionArgument::Value(crate::kernel::int32(
                            crate::kernel::StoredMachineTerm::variable(
                                crate::kernel::MachineIntegerType::Int32,
                                Variable(997_608),
                            ),
                        )),
                        PureFunctionArgument::SharedMachine(
                            SharedMachineIntegerTerm::observe_shared(
                                Ty::UInt32,
                                t::int32_add(t::int32_variable(997_609), t::int32_literal(2))
                                    .with_machine_observation_type(Ty::UInt32),
                            )
                            .unwrap(),
                        ),
                    ],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            ),
            (
                "nullary mixed call",
                OldMachineTerm::ClickFunctionApplication {
                    name: "flag".into(),
                    arguments: vec![],
                    declared: crate::kernel::DeclaredResultType::int32(),
                },
            ),
        ];
        for (name, word) in words {
            for format in [Ty::Int32, Ty::UInt8, Ty::Int64, Ty::UInt64, Ty::Int128] {
                let root = KernelTerm::from_written_word_input(
                    format,
                    WrittenWordInput::Word(WrittenWordSlot::from(word.clone())),
                );
                // A whole 64-bit address word is its address observation. C
                // evaluation builds no narrower address word.
                if name == "address" {
                    if matches!(format, Ty::Int64 | Ty::UInt64) {
                        assert_eq!(
                            root,
                            KernelTermImport::for_exact_field_inputs().machine(format, &word),
                            "{name} as {format:?}"
                        );
                    }
                    continue;
                }
                let KernelTermNode::WrittenMachine(written) = root.node() else {
                    panic!("{name}: written machine word");
                };
                let expected =
                    KernelTermImport::for_exact_field_inputs().machine(format, written.value());
                let opened = root.opened_written_machine().expect("written machine word");
                // An imported scalar is a fresh payload on every import; the
                // transitional arms build it by the same call.
                if matches!(expected.node(), KernelTermNode::ImportedScalar(_)) {
                    assert!(
                        matches!(opened.node(), KernelTermNode::ImportedScalar(_)),
                        "{name} as {format:?}"
                    );
                } else if let (
                    KernelTermNode::Call {
                        name: opened_name,
                        arguments: opened_arguments,
                    },
                    KernelTermNode::Call {
                        name: expected_name,
                        arguments: expected_arguments,
                    },
                ) = (opened.node(), expected.node())
                {
                    // A typed call argument is a fresh payload on every import,
                    // over the same application slot.
                    assert_eq!(opened_name, expected_name, "{name} as {format:?}");
                    assert_eq!(opened_arguments.len(), expected_arguments.len());
                    for (opened, expected) in opened_arguments.iter().zip(expected_arguments) {
                        match (opened.node(), expected.node()) {
                            (
                                KernelTermNode::CallArgument(opened),
                                KernelTermNode::CallArgument(expected),
                            ) => assert_eq!(
                                format!("{opened:?}"),
                                format!("{expected:?}"),
                                "{name} as {format:?}"
                            ),
                            _ => assert_eq!(opened, expected, "{name} as {format:?}"),
                        }
                    }
                } else {
                    assert_eq!(opened, expected, "{name} as {format:?}");
                }
            }
        }
        let leaf = KernelTerm::machine_word(Ty::UInt32, 5);
        assert_eq!(leaf.opened_written_machine(), None);
    }

    #[test]
    fn exact_word_slot_leaves_preserve_the_written_constructor_in_all_traits() {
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

        let _session = crate::kernel::VerificationSession::enter();
        use crate::kernel::test_terms::{int32_variable, uint64_literal};
        let literal = uint64_literal(17).written_operand_leaf().unwrap();
        let WrittenOperandLeaf::Literal(leaf) = &literal else {
            panic!("literal")
        };
        let leaves = [
            literal.clone(),
            WrittenOperandLeaf::Shared(leaf.clone()),
            int32_variable(997_581).written_operand_leaf().unwrap(),
            uint64_literal(18).written_operand_leaf().unwrap(),
            KernelTerm::thread_handle(ThreadHandleId(23))
                .written_operand_leaf()
                .unwrap(),
            literal,
        ];
        let words = leaves.each_ref().map(WrittenOperandLeaf::word);
        let slots = leaves.map(|leaf| WrittenWordSlot::Leaf(leaf, OnceLock::new()));
        let keys = slots.each_ref().map(|slot| {
            let WrittenWordSlot::Leaf(leaf, _) = slot else {
                panic!("written leaf");
            };
            leaf
        });
        let exports = KernelTermExport::machine_export_count();
        assert_ne!(keys[0], keys[1]);
        assert_eq!(
            ScalarStorageKey::for_written_slot(&slots[0]),
            ScalarStorageKey::for_written_slot(&slots[1])
        );
        for (left, left_key) in words.iter().zip(keys) {
            assert_eq!(hash_writes(left), hash_writes(left_key));
            for (right, right_key) in words.iter().zip(keys) {
                assert_eq!(left == right, left_key == right_key);
                assert_eq!(left.cmp(right), left_key.cmp(right_key));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(slots.iter().all(|slot| {
            matches!(slot, WrittenWordSlot::Leaf(_, output) if output.get().is_none())
        }));
        for (word, slot) in words.iter().zip(&slots) {
            assert_eq!(slot.written(), word);
        }
    }

    #[test]
    fn nested_written_slots_preserve_leaf_constructors_in_call_and_cast_children() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType::{Int64, UInt64};
        use WrittenCompoundPart as Part;
        let literal = crate::kernel::test_terms::uint64_literal(17)
            .written_operand_leaf()
            .unwrap();
        let WrittenOperandLeaf::Literal(leaf) = &literal else {
            panic!("literal")
        };
        let inputs = [literal.clone(), WrittenOperandLeaf::Shared(leaf.clone())];
        let [left, right] = inputs
            .each_ref()
            .map(|leaf| OldMachineTerm::PureFunctionApplication {
                name: "outer".into(),
                arguments: vec![OldMachineTerm::PureFunctionApplication {
                    name: "inner".into(),
                    arguments: vec![
                        leaf.word(),
                        OldMachineTerm::Cast {
                            spelling: MachineCastSpelling::Generic,
                            value: Box::new(leaf.word()),
                            from: UInt64,
                            to: Int64,
                        },
                    ],
                }],
            });
        let [left_slot, right_slot] = inputs.map(|leaf| {
            let cast = WrittenCompound::from_parts(vec![
                Part::Cast(MachineCastSpelling::Generic, UInt64, Int64),
                Part::Atom(leaf.clone()),
            ]);
            let inner = WrittenWordSlot::untyped_call(
                "inner".into(),
                [
                    WrittenWordSlot::Leaf(leaf, OnceLock::new()),
                    WrittenWordSlot::Compound(Arc::new(cast)),
                ],
            );
            WrittenWordSlot::untyped_call("outer".into(), [inner])
        });
        assert_eq!(
            ScalarStorageKey::for_written_slot(&left_slot),
            ScalarStorageKey::for_written_slot(&right_slot)
        );
        assert_eq!(left_slot.written(), &left);
        assert_eq!(right_slot.written(), &right);
        assert_ne!(left_slot.written(), right_slot.written());
    }

    #[test]
    fn unsized_mixed_calls_keep_their_selected_argument_reads() {
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let pointer = ProgramValue::Pointer(Pointer::new(
                Address::symbolic(Variable(997553)),
                ProgramType::Int32Pointer,
            ));
            let roots = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let word = OldMachineTerm::PureFunctionApplication {
                    name: "outer".into(),
                    arguments: vec![OldMachineTerm::ClickFunctionApplication {
                        name: "inner".into(),
                        arguments: vec![
                            PureFunctionArgument::Value(ProgramValue::UInt32(
                                crate::kernel::RetainedUInt32::literal(7),
                            )),
                            PureFunctionArgument::ArrayRef {
                                point: Some(point),
                                pointer: pointer.clone(),
                                element_type: ProgramType::Int32,
                            },
                        ],
                        declared: crate::kernel::DeclaredResultType::int32(),
                    }],
                };
                let expected = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
                assert_eq!(root.scalar_storage_key(), expected);
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, slots) = root.node().written_word_slots().unwrap();
                let [WrittenWordSlot::MixedCall(call)] = slots else {
                    panic!("retained mixed call");
                };
                assert!(call.native.get().is_none());
                let selected = call.argument(1, &mut KernelTermImport::default());
                let KernelTermNode::ArrayReference {
                    point: Some(selected_point),
                    pointer: selected_pointer,
                    element_type,
                } = selected.node()
                else {
                    panic!("selected array reference slot");
                };
                assert_eq!(*element_type, ProgramType::Int32);
                assert_eq!(selected_point.is_exact_read(), exact);
                assert_eq!(selected_pointer.old_pointer_value(), Some(&pointer));
                assert!(!call.has_native_output());
                let OldMachineTerm::ClickFunctionApplication { arguments, .. } = slots[0].word()
                else {
                    panic!("written mixed call");
                };
                let PureFunctionArgument::ArrayRef {
                    point: Some(point), ..
                } = &arguments[1]
                else {
                    panic!("written array read");
                };
                assert_eq!(point.is_exact_read(), exact);
                assert!(!root.node().written_call_has_native_output());
            }
        }
    }

    #[test]
    fn observed_imported_addresses_share_the_numeric_key_without_opening_their_written_slot() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Char, CScalarClass::Int],
            [CScalarClass::Int, CScalarClass::Char],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let addr = Address::symbolic(Variable(998943));
            let roots = classes.map(|class| {
                KernelTerm::imported_scalar(
                    ProgramType::UInt64,
                    &OldMachineTerm::IntegerAddress(
                        Box::new(addr.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    ),
                )
            });
            let numeric = roots.each_ref().map(|root| {
                let KernelTermNode::ImportedScalar(input) = root.node() else {
                    panic!("scalar input");
                };
                root.observe_imported_scalar(input)
            });
            assert_eq!(numeric[0], numeric[1]);
            for (index, class) in classes.into_iter().enumerate().rev() {
                let Some(WrittenWordSlot::Address(_, selected, output)) =
                    roots[index].node().written_word_slot()
                else {
                    panic!("written address");
                };
                assert!(output.get().is_none());
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
            }
        }
    }

    #[test]
    fn unsized_match_slots_keep_selected_binders_fold_bounds_and_choice_arms() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};

        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997555));
            let binder = Variable(997556);
            let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
            let selection = |exact| {
                if exact {
                    (point.clone().for_exact_read(), "index", CScalarClass::Int)
                } else {
                    (
                        point.clone().for_indexed_cell_read(),
                        "position",
                        CScalarClass::Char,
                    )
                }
            };
            let roots = [exact_first, !exact_first].map(|exact| {
                let (point, name, class) = selection(exact);
                let word = OldMachineTerm::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee.clone()),
                    arms: vec![AlgebraicBitvectorMatchArm {
                        variant: "Arm".into(),
                        bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(binder))],
                        binding_names: BindingNames::written(&[name.into()]),
                        body: OldMachineTerm::RangeFold {
                            start: Box::new(OldMachineTerm::read_named(
                                point,
                                address.clone(),
                                LoadKind::Int32,
                            )),
                            end: Box::new(OldMachineTerm::constant(1)),
                            initial: Box::new(OldMachineTerm::constant(0)),
                            accumulator: Variable(997557),
                            item: Variable(997558),
                            body: Box::new(OldMachineTerm::If {
                                condition: StoredConditionTerm::variable(Variable(997559)),
                                then_term: Box::new(OldMachineTerm::IntegerAddress(
                                    Box::new(address.clone()),
                                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                                )),
                                else_term: Box::new(OldMachineTerm::var(binder)),
                            }),
                        },
                    }],
                };
                let expected = ScalarStorageKey::native(&word);
                let root =
                    KernelTerm::owned_written_machine_operand(MachineIntegerType::UInt64, word);
                assert_eq!(root.scalar_storage_key(), expected);
                let Some(WrittenWordSlot::Compound(compound)) = root.node().written_word_slot()
                else {
                    panic!("stored match");
                };
                assert!(!compound.has_native_output());
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, name, class) = selection(exact);
                let Some(OldMachineTerm::AlgebraicMatch {
                    scrutinee: selected,
                    arms,
                }) = root.retained_machine_input()
                else {
                    panic!("written match");
                };
                assert_eq!(selected.as_ref(), &scrutinee);
                assert_eq!(arms[0].binding_names.get(0), Some(name));
                let OldMachineTerm::RangeFold {
                    start, item, body, ..
                } = &arms[0].body
                else {
                    panic!("written fold");
                };
                assert_eq!(*item, Variable(997558));
                let OldMachineTerm::MemoryLoad(read) = start.as_ref() else {
                    panic!("written bound read");
                };
                assert_eq!(read.point().is_exact_read(), exact);
                let OldMachineTerm::If { then_term, .. } = body.as_ref() else {
                    panic!("written choice");
                };
                let OldMachineTerm::IntegerAddress(_, declaration) = then_term.as_ref() else {
                    panic!("written address");
                };
                assert_eq!(declaration.class(), Some(CAccessClass::Scalar(class)));
            }
        }
    }

    #[test]
    fn unsized_arithmetic_slots_keep_written_reads_inside_casts_and_unary_nodes() {
        for exact_first in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let address = Address::symbolic(Variable(997554));
            let roots = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                use WrittenCompoundPart as Part;
                let read = crate::kernel::test_terms::read_root(
                    MachineIntegerType::Int32,
                    point,
                    address.clone(),
                    LoadKind::Int32,
                );
                let unary = KernelTerm::machine_unary_shared(
                    MachineIntegerType::Int32,
                    MachineUnaryOp::BitwiseNot,
                    read,
                );
                let key = ScalarStorageKey::native(&OldMachineTerm::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: MachineIntegerType::Int32,
                    to: MachineIntegerType::UInt64,
                    value: Box::new(unary.written_operator().unwrap()),
                });
                let parts = vec![
                    Part::Cast(
                        MachineCastSpelling::Generic,
                        MachineIntegerType::Int32,
                        MachineIntegerType::UInt64,
                    ),
                    Part::Leaf(WrittenWordSlot::rewritten_argument(unary).unwrap()),
                ];
                let root = KernelTerm::from_written_word_input(
                    MachineIntegerType::Int128,
                    WrittenWordInput::Word(WrittenWordSlot::Compound(Arc::new(
                        WrittenCompound::from_parts(parts),
                    ))),
                );
                let Some(WrittenWordSlot::Compound(operation)) = root.node().written_word_slot()
                else {
                    panic!("written compound operand");
                };
                assert_eq!(root.scalar_storage_key(), key);
                assert!(!operation.has_native_output());
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let opened = root.opened_written_machine().unwrap();
                let KernelTermNode::MachineCast {
                    source: MachineIntegerType::Int32,
                    destination: MachineIntegerType::UInt64,
                    operand,
                    ..
                } = opened.node()
                else {
                    panic!("selected cast");
                };
                let KernelTermNode::MachineUnary {
                    operator: MachineUnaryOp::BitwiseNot,
                    operand: read,
                    ..
                } = operand.node()
                else {
                    panic!("selected complement");
                };
                let (point, cell, kind) = MachineOperandView::Shared(read)
                    .written_read_point()
                    .unwrap();
                assert_eq!(cell, address);
                assert_eq!(kind, LoadKind::Int32);
                assert!(!root.written_compound_has_native_output());
                assert_eq!(point.is_exact_read(), exact);
            }
        }
    }

    #[test]
    fn unsized_binary_slots_build_keys_without_reconstructing_other_words() {
        use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

        for first in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            let _session = crate::kernel::VerificationSession::enter();
            let second = if first == MachineIntegerType::Int32 {
                MachineIntegerType::UInt32
            } else {
                MachineIntegerType::Int32
            };
            let arguments = [first, second].map(|format| {
                crate::kernel::test_terms::binary(
                    format,
                    MachineBinaryOp::Subtract,
                    crate::kernel::test_terms::machine_variable(format, Variable(997552)),
                    KernelTerm::written_machine_literal(MachineIntegerType::UInt8, 0x101),
                )
            });
            let producer = KernelTerm::written_word_call(
                MachineIntegerType::UInt64,
                "subtract_slots".into(),
                arguments
                    .clone()
                    .map(|root| WrittenWordSlot::from(StoredMachineTerm::from_root(root).unwrap())),
            );
            let before = producer.scalar_storage_key();
            let word = OldMachineTerm::PureFunctionApplication {
                name: "subtract_slots".into(),
                arguments: arguments
                    .each_ref()
                    .map(|root| root.written_operator().unwrap())
                    .to_vec(),
            };
            assert_eq!(before, ScalarStorageKey::native(&word));
            let (_, slots) = producer.node().written_word_slots().unwrap();
            let [WrittenWordSlot::Produced(a), WrittenWordSlot::Produced(b)] = slots else {
                panic!("binary producers");
            };
            assert_ne!(a.storage_key(), b.storage_key());
            for (producer, format) in [(a, first), (b, second)] {
                assert!(!producer.has_written_output());
                let KernelTermNode::MachineBinary {
                    format: stored,
                    arguments,
                    ..
                } = producer.operand_root().node()
                else {
                    panic!("binary root");
                };
                assert_eq!(*stored, format);
                assert_eq!(
                    MachineOperandView::Shared(&arguments[1]).written_literal_bits(),
                    Some((MachineIntegerType::UInt8, 0x101))
                );
            }
            assert_eq!(slots[1].word(), &arguments[1].written_operator().unwrap());
            assert!(!a.has_written_output());
        }
    }

    #[test]
    fn unsized_word_keys_keep_the_chosen_address_declaration_and_conversion() {
        use crate::kernel::effective_type::{CAccessClass, CScalarClass};
        for classes in [
            [CScalarClass::Char, CScalarClass::Int],
            [CScalarClass::Int, CScalarClass::Char],
        ] {
            let _session = crate::kernel::VerificationSession::enter();
            let make = |class, destination, bits| {
                let address = WrittenWordSlot::Address(
                    Box::new(Address::symbolic(Variable(997534))),
                    AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    OnceLock::new(),
                );
                let conversion = WrittenWordSlot::IntegerConversion(
                    IntegerTerm::constant_i64(-1).into(),
                    destination,
                    OnceLock::new(),
                );
                let float = KernelTerm::float_negate(
                    KernelFloatType::Float32,
                    KernelFloatType::Float32.literal_from_bits(bits),
                )
                .unwrap();
                KernelTerm::written_word_call(
                    MachineIntegerType::UInt64,
                    "selected_slots".into(),
                    [address, conversion, WrittenWordSlot::Float(float)],
                )
            };
            let ty = MachineIntegerType::Int32;
            let [first, second] = classes.map(|class| make(class, ty, 0x7fc00001));
            assert_eq!(first.scalar_storage_key(), second.scalar_storage_key());
            assert_ne!(
                first.scalar_storage_key(),
                make(classes[0], MachineIntegerType::UInt32, 0x7fc00001).scalar_storage_key()
            );
            assert_ne!(
                first.scalar_storage_key(),
                make(classes[0], ty, 0x7fc00002).scalar_storage_key()
            );
            for (root, class) in [(&second, classes[1]), (&first, classes[0])] {
                let (_, slots) = root.node().written_word_slots().unwrap();
                let [
                    WrittenWordSlot::Address(_, _, address),
                    WrittenWordSlot::IntegerConversion(_, _, conversion),
                    WrittenWordSlot::Float(float),
                ] = slots
                else {
                    panic!("selected word slots")
                };
                assert!(
                    address.get().is_none()
                        && conversion.get().is_none()
                        && !float.has_cached_machine_leaf()
                );
                let OldMachineTerm::IntegerAddress(_, selected) = slots[0].word() else {
                    panic!("selected address")
                };
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                let standalone = slots[0].word();
                let standalone_root =
                    KernelTerm::owned_written_machine_operand(ty, standalone.clone());
                assert_eq!(
                    standalone_root.scalar_storage_key(),
                    ScalarStorageKey::native(standalone)
                );
                let Some(WrittenWordSlot::Address(_, selected, output)) =
                    standalone_root.node().written_word_slot()
                else {
                    panic!("standalone address slot");
                };
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                assert!(output.get().is_none());
                assert!(conversion.get().is_none() && !float.has_cached_machine_leaf());
            }
            // Both calls select the same float root. Check both cold slots
            // before asking either call for the compatibility output.
            for root in [first, second] {
                assert_eq!(
                    root.scalar_storage_key(),
                    ScalarStorageKey::native(root.retained_machine_input().unwrap())
                );
            }
        }
    }

    #[test]
    fn nested_word_arguments_keep_supplied_producers_carriers_and_written_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = Variable(997540);
        let y = Variable(997541);
        let guard = Variable(997542);
        let call = |name: &str, arguments| OldMachineTerm::PureFunctionApplication {
            name: name.into(),
            arguments,
        };
        let g = call("g", vec![OldMachineTerm::var(x)]);
        let choice = OldMachineTerm::If {
            condition: StoredConditionTerm::variable(guard),
            then_term: Box::new(OldMachineTerm::var(x)),
            else_term: Box::new(OldMachineTerm::var(y)),
        };
        let outer = MachineIntegerType::UInt8;
        let raw = call("f", vec![g.clone(), choice.clone()]);
        for stored in [
            StoredMachineTerm::from_written_word(outer, raw.clone()),
            StoredMachineTerm::from_root(KernelTermImport::default().machine(outer, &raw)).unwrap(),
        ] {
            let exports = KernelTermExport::machine_export_count();
            let (name, slots) = stored.operand_view().word_call().unwrap();
            assert_eq!(name, "f");
            let (None, name, children) = slots.nested_call(0).unwrap() else {
                panic!("untyped g(x)")
            };
            assert_eq!(name, "g");
            let (None, arg) = children.argument(0).unwrap() else {
                panic!("bare x")
            };
            assert_eq!(arg.variable(), Some(&x));
            let (None, nested) = slots.argument(1).unwrap() else {
                panic!("untyped conditional")
            };
            let (condition, arms) = nested.conditional_view().unwrap();
            assert_eq!(condition.variable(), Some(&guard));
            for (arm, expected) in arms.into_iter().zip([x, y]) {
                assert_eq!(arm.word_argument().0, None);
                assert_eq!(arm.variable(), Some(&expected));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(stored.old_form(), &raw);
        }

        let signed = MachineIntegerType::Int16;
        let g_root = KernelTerm::machine_word_call(
            signed,
            "g".into(),
            vec![KernelTerm::variable(
                KernelType::Program(signed.program_type()),
                x,
            )],
        );
        let supplied = StoredMachineTerm::from_root(g_root.clone()).unwrap();
        let wide = MachineIntegerType::UInt64;
        let formatted = StoredMachineTerm::from_written_word(wide, choice.clone());
        let root = KernelTerm::written_word_call(
            outer,
            "f".into(),
            [
                supplied.into(),
                formatted.into(),
                WrittenWordSlot::rewritten_argument(crate::kernel::test_terms::int32_var(y))
                    .unwrap(),
            ],
        );
        let stored = StoredMachineTerm::from_root(root).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (_, slots) = stored.operand_view().word_call().unwrap();
        let (format, MachineOperandView::Shared(selected)) = slots.argument(0).unwrap() else {
            panic!("retained g(x)")
        };
        assert_eq!(format, Some(signed));
        assert_eq!(selected.id(), g_root.id());
        assert_eq!(
            slots.nested_call(0).map(|(ty, name, _)| (ty, name)),
            Some((Some(signed), "g"))
        );
        let (_, children) = MachineOperandView::Shared(selected).word_call().unwrap();
        let (format, child) = children.argument(0).unwrap();
        assert_eq!(format, Some(signed));
        assert_eq!(child.variable(), Some(&x));
        let (format, selected) = slots.argument(1).unwrap();
        assert_eq!(format, Some(wide));
        let (condition, [yes, no]) = selected.conditional_view().unwrap();
        assert_eq!(condition.variable(), Some(&guard));
        assert_eq!((yes.variable(), no.variable()), (Some(&x), Some(&y)));
        assert_eq!(slots.argument(2).unwrap().0, None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let written = call("f", vec![g, choice, OldMachineTerm::var(y)]);
        assert_eq!(stored.storage_key(), &ScalarStorageKey::native(&written));
        assert_eq!(stored.old_form(), &written);
    }

    #[test]
    fn unsized_and_produced_literal_arguments_keep_their_own_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let written = MachineIntegerType::UInt8;
        let carrier = MachineIntegerType::Int64;
        let root = KernelTerm::written_machine_literal(written, 0x101)
            .with_machine_observation_type(carrier);
        let native = root.retained_machine_leaf().unwrap();
        let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
        let raw_slot = WrittenWordSlot::from(native.clone());
        let produced_slot = WrittenWordSlot::from(stored);
        for ((format, child), expected) in [
            (MachineOperandView::Old(&native).word_argument(), written),
            (raw_slot.argument(), written),
            (produced_slot.argument(), carrier),
        ] {
            assert_eq!(format, Some(expected));
            let MachineOperandView::Shared(child) = child else {
                panic!("literal producer")
            };
            assert_eq!(child, &root);
            assert_eq!(
                MachineOperandView::Shared(child).written_literal_bits(),
                Some((written, 0x101))
            );
        }
    }

    #[test]
    fn count_slots_keep_the_selected_slice_when_call_storage_keys_agree() {
        for first_exact in [false, true] {
            let _session = crate::kernel::VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let pointer = ProgramValue::typed_pointer(
                Address::symbolic(Variable(997_529)),
                ProgramType::Int32Pointer,
            );
            let make_call = |exact: bool| {
                let at = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                let count = SharedPureApplication::intern(
                    "counted_slice".into(),
                    vec![PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: pointer.clone(),
                        element_type: ProgramType::Int32,
                    }],
                );
                let slot =
                    StoredMachineTerm::from_root(KernelTerm::application_count(&count)).unwrap();
                let root = KernelTerm::written_word_call(
                    MachineIntegerType::Int32,
                    "use_count".into(),
                    [slot.into()],
                );
                (root, count)
            };
            let first = make_call(first_exact);
            let second = make_call(!first_exact);
            assert_eq!(first.0.scalar_storage_key(), second.0.scalar_storage_key());
            assert_ne!(first.1.payload_id(), second.1.payload_id());
            for (root, count) in [second, first] {
                let (_, [WrittenWordSlot::Produced(producer)]) =
                    root.node().written_word_slots().unwrap()
                else {
                    panic!("expected one retained count");
                };
                assert_eq!(
                    producer.operand_root(),
                    &KernelTerm::application_count(&count)
                );
                assert!(!producer.has_written_output());
            }
        }
    }

    #[test]
    fn unsized_slot_keys_preserve_written_atoms_without_materializing_the_call() {
        let _session = crate::kernel::VerificationSession::enter();
        let make_call = |format, bits, id| OldMachineTerm::PureFunctionApplication {
            name: "unsized_atoms".into(),
            arguments: vec![
                OldMachineTerm::var(Variable(997531)),
                OldMachineTerm::literal_word(format, bits),
                KernelTerm::thread_handle(ThreadHandleId(id))
                    .retained_machine_leaf()
                    .unwrap(),
                OldMachineTerm::PureApplicationCount(SharedPureApplication::intern(
                    "n".into(),
                    vec![],
                )),
            ],
        };
        let format = MachineIntegerType::UInt8;
        let original = make_call(format, 0x101, 23);
        let root = KernelTerm::owned_written_machine_operand(format, original.clone());
        let key = root.scalar_storage_key();
        assert_eq!(key, ScalarStorageKey::native(&original));
        for other in [
            make_call(MachineIntegerType::Int8, 0x101, 23),
            make_call(format, 1, 23),
            make_call(format, 0x101, 24),
        ] {
            assert_ne!(key, ScalarStorageKey::native(&other));
        }
        let (_, slots) = root.node().written_word_slots().unwrap();
        let [
            _,
            WrittenWordSlot::Leaf(WrittenOperandLeaf::Literal(source), literal),
            WrittenWordSlot::Leaf(WrittenOperandLeaf::Shared(leaf), handle),
            WrittenWordSlot::Produced(count),
        ] = slots
        else {
            panic!("expected distinct unsized word slots");
        };
        assert!(literal.get().is_none() && handle.get().is_none() && !count.has_written_output());
        let OldMachineTerm::SharedLeaf(selected) = slots[2].word() else {
            panic!("thread handle");
        };
        assert_eq!(selected.root().id(), leaf.root().id());
        assert!(literal.get().is_none() && !count.has_written_output());
        let (Some(selected_format), MachineOperandView::Shared(selected)) = slots[1].argument()
        else {
            panic!("typed literal producer");
        };
        assert_eq!(selected_format, format);
        assert_eq!(selected.id(), source.root().id());
        assert!(literal.get().is_none());
        let view = MachineOperandView::Shared(source.root());
        assert_eq!(view.written_literal_bits(), Some((format, 0x101)));
        assert!(view.written_literal().is_none());
        assert_eq!(
            slots[1].word().written_literal_bits(),
            Some((format, 0x101))
        );
        assert_ne!(*selected, KernelTerm::machine_word(format, 1));
        assert!(slots[1].word().as_machine_constant().is_none());
        assert!(!count.has_written_output());
        assert_eq!(root.retained_machine_input(), Some(&original));
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/written_word.rs");
}
