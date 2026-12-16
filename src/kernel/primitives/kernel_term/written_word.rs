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
    argument: OnceLock<KernelTerm>,
    #[cfg(test)]
    exported: OnceLock<()>,
    exact_key: OnceLock<Option<exact_call::ExactCallKey>>,
}

impl WrittenWordCall {
    fn new(name: String, slots: impl IntoIterator<Item = WrittenWordSlot>) -> Self {
        Self {
            name,
            slots: slots.into_iter().collect(),
            argument: OnceLock::new(),
            #[cfg(test)]
            exported: OnceLock::new(),
            exact_key: OnceLock::new(),
        }
    }

    // Reuse the ordered arguments at a new observation width. The call's
    // own output and key stay local to the new use.
    fn retained_input(&self) -> Self {
        Self {
            name: self.name.clone(),
            slots: self.slots.clone(),
            argument: OnceLock::new(),
            #[cfg(test)]
            exported: OnceLock::new(),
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
        self.exported.get().is_some()
            || self
                .argument
                .get()
                .is_some_and(KernelTerm::has_boxed_machine_output)
    }

    fn argument_root(&self) -> &KernelTerm {
        self.argument.get_or_init(|| {
            // Use the same local carrier as an unsized compound. The
            // enclosing call still sees no declared argument width.
            let carrier =
                if crate::kernel::layout_term_spelling(&self.name, self.slots.len()).is_some() {
                    ProgramType::UInt64
                } else {
                    ProgramType::Int32
                };
            KernelTerm::exact_scalar_input(carrier, WrittenWordInput::Call(self.retained_input()))
        })
    }

    #[cfg(test)]
    fn export(&self) -> OldMachineTerm {
        let _ = self.exported.set(());
        OldMachineTerm::PureFunctionApplication {
            name: self.name.clone(),
            arguments: self.slots.iter().map(WrittenWordSlot::word).collect(),
        }
    }
}

/// A mixed call in an unsized word slot owns its selected arguments.
#[derive(Debug)]
pub(crate) struct WrittenMixedCall {
    name: String,
    slots: Arc<[ApplicationSlot]>,
    /// The callee's declared result type, kept from the written call.
    declared: crate::kernel::DeclaredResultType,
    argument: OnceLock<KernelTerm>,
    #[cfg(test)]
    exported: OnceLock<()>,
}

impl WrittenMixedCall {
    fn new(
        name: String,
        slots: Arc<[ApplicationSlot]>,
        declared: crate::kernel::DeclaredResultType,
    ) -> Self {
        // Build each algebraic argument's key now, so the leaf's key
        // compares keys and never builds one while hashed.
        for slot in slots.iter() {
            if let ApplicationSlot::Input(PureFunctionArgument::Algebraic(argument)) = slot {
                argument.storage_key();
            }
        }
        Self {
            name,
            slots,
            declared,
            argument: OnceLock::new(),
            #[cfg(test)]
            exported: OnceLock::new(),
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
        self.exported.get().is_some()
            || self
                .argument
                .get()
                .is_some_and(KernelTerm::has_boxed_machine_output)
    }

    fn argument_root(&self) -> &KernelTerm {
        self.argument.get_or_init(|| {
            let carrier = match self.declared.get() {
                Some(KernelType::Program(ty))
                    if MachineIntegerType::from_program_type(*ty).is_some() =>
                {
                    *ty
                }
                _ => ProgramType::Int32,
            };
            // Share the original slots. Recovering the call from its
            // arithmetic identity can select a different declaration.
            let retained = Self {
                name: self.name.clone(),
                slots: self.slots.clone(),
                declared: self.declared.clone(),
                argument: OnceLock::new(),
                #[cfg(test)]
                exported: OnceLock::new(),
            };
            KernelTerm::exact_scalar_input(
                carrier,
                WrittenWordInput::Word(WrittenWordSlot::MixedCall(retained)),
            )
        })
    }

    #[cfg(test)]
    fn export(&self) -> OldMachineTerm {
        let _ = self.exported.set(());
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
    #[cfg(test)]
    pub(super) fn export(&self) -> OldMachineTerm {
        match self {
            Self::Word(slot) => slot.export(),
            Self::Call(call) => call.export(),
        }
    }
}

#[derive(Debug)]
pub(crate) enum WrittenWordSlot {
    /// A call builder already owns this argument and knows its result carrier.
    Produced(StoredMachineTerm),
    Call(WrittenWordCall),
    MixedCall(WrittenMixedCall),
    // Keep the projection check in tests without storing an exported word.
    Leaf(WrittenOperandLeaf, #[cfg(test)] OnceLock<()>),
    Read(WrittenMachineRead, OnceLock<KernelTerm>),
    Address(Box<Address>, AddressObjectClass, OnceLock<KernelTerm>),
    IntegerConversion(SharedIntegerTerm, MachineIntegerType, OnceLock<KernelTerm>),
    /// A floating argument keeps its own width, including when a rewrite
    /// selects an atom in place of an arithmetic operation.
    Float(KernelTerm),
    Compound(Arc<WrittenCompound>),
    BoolCast(
        MachineIntegerType,
        StoredConditionTerm,
        OnceLock<KernelTerm>,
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
                Self::leaf_slot(WrittenOperandLeaf::Variable(variable))
            }
            OldMachineTerm::RetainedLiteral(leaf) => {
                Self::leaf_slot(WrittenOperandLeaf::Literal(leaf))
            }
            OldMachineTerm::SharedLeaf(leaf) => Self::leaf_slot(WrittenOperandLeaf::Shared(leaf)),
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
    pub(super) fn leaf_slot(leaf: WrittenOperandLeaf) -> Self {
        Self::Leaf(
            leaf,
            #[cfg(test)]
            OnceLock::new(),
        )
    }

    #[cfg(test)]
    pub(in crate::kernel) fn mixed_slot_fixture(
        name: String,
        slots: impl IntoIterator<Item = ApplicationSlot>,
        declared: DeclaredResultType,
    ) -> Self {
        Self::MixedCall(WrittenMixedCall::new(
            name,
            slots.into_iter().collect(),
            declared,
        ))
    }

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
            Self::Leaf(leaf, ..) => {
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
            return Some(Self::leaf_slot(leaf));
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
            Self::Leaf(leaf, ..) => leaf.argument(),
            Self::IntegerConversion(_, format, root) | Self::BoolCast(format, _, root) => (
                Some(*format),
                MachineOperandView::Shared(root.get_or_init(|| self.opened(*format))),
            ),
            Self::Compound(operation) => {
                // A cast declares its result. A fold, match or choice can still
                // use a typed root for inspection without declaring a slot width.
                let width = match operation.parts().first() {
                    Some(WrittenCompoundPart::Cast(_, _, destination)) => Some(*destination),
                    _ => None,
                };
                (width, MachineOperandView::Shared(operation.argument_root()))
            }
            Self::Float(root) => {
                let FloatOperandView::Shared(producer) = FloatOperandView::Shared(root).producer()
                else {
                    unreachable!("retained floating argument")
                };
                if let Some(slot) = producer.node().written_word_slot() {
                    return slot.argument();
                }
                let width = match producer.node() {
                    KernelTermNode::FloatLiteral { carrier, .. } => Some(*carrier),
                    _ => None,
                };
                (width, MachineOperandView::Shared(producer))
            }
            // Neither a read nor an address declares a slot width. For a
            // read, keep the selected site even if it predates versioning.
            Self::Read(read, held) => {
                let root = held.get_or_init(|| {
                    let carrier = match read.kind() {
                        LoadKind::Float32 => ProgramType::Float32,
                        LoadKind::Float64 => ProgramType::Float64,
                        LoadKind::Algebraic(_) => ProgramType::Int32,
                        kind => kind
                            .written_integer_format()
                            .expect("integer load")
                            .program_type(),
                    };
                    KernelTerm::exact_scalar_input(
                        carrier,
                        WrittenWordInput::Word(self.retained_input()),
                    )
                });
                (None, MachineOperandView::Shared(root))
            }
            Self::Address(address, class, held) => {
                let root = held.get_or_init(|| {
                    KernelTerm::numeric_address_term(
                        MachineIntegerType::UInt64,
                        address,
                        class.clone(),
                    )
                });
                (None, MachineOperandView::Shared(root))
            }
            Self::Call(call) => (None, MachineOperandView::Shared(call.argument_root())),
            Self::MixedCall(call) => (None, MachineOperandView::Shared(call.argument_root())),
        }
    }

    /// At a bit observation the entire floating expression is an atom.
    /// Its branches and arguments still belong to their floating carriers.
    pub(in crate::kernel) fn is_float_expression(&self) -> bool {
        matches!(self, Self::Float(root) if matches!(
            root.node(),
            KernelTermNode::FloatBinary { .. }
            | KernelTermNode::FloatNegate { .. }
            | KernelTermNode::FloatConvert { .. }
            | KernelTermNode::FloatCall(_)
            | KernelTermNode::If { .. }
            | KernelTermNode::Match(_)
        ))
    }

    pub(in crate::kernel) fn written_leaf(&self) -> Option<WrittenMachineLeaf> {
        match self {
            Self::Leaf(leaf, ..) => Some(leaf.leaf()),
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

    #[cfg(test)]
    fn word(&self) -> OldMachineTerm {
        crate::instrumentation::record_deterministic_work(1);
        self.export()
    }

    #[cfg(test)]
    fn export(&self) -> OldMachineTerm {
        match self {
            Self::Produced(producer) => producer.export_word(),
            Self::Call(call) => call.export(),
            Self::MixedCall(call) => call.export(),
            Self::Leaf(leaf, requested) => {
                let _ = requested.set(());
                leaf.word()
            }
            Self::Read(read, _) => read.clone().into_word(),
            Self::Address(address, class, _) => {
                OldMachineTerm::IntegerAddress(address.clone(), class.clone())
            }
            Self::IntegerConversion(value, destination, _) => OldMachineTerm::IntegerToMachine {
                value: value.clone(),
                destination: *destination,
            },
            Self::Float(root) => KernelTermExport::float_machine(root).expect("floating argument"),
            Self::Compound(operation) => operation.export(),
            Self::BoolCast(to, value, _) => OldMachineTerm::BoolCast {
                to: *to,
                value: value.clone(),
            },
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
                        Slot::Leaf(WrittenOperandLeaf::Variable(_), ..) => {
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
            Self::Leaf(leaf, ..) => Self::leaf_slot(leaf.clone()),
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
                WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(name), ..)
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
            Self::Leaf(leaf, ..) => {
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
            Self::Leaf(
                WrittenOperandLeaf::Literal(leaf) | WrittenOperandLeaf::Shared(leaf),
                ..,
            ) => leaf.root().with_machine_observation_type(result),
            Self::Leaf(WrittenOperandLeaf::Variable(variable), ..) => {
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
            KernelTermNode::ImportedScalar(input) => &input.source,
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
        matches!(self.written_word_slot(), Some(WrittenWordSlot::BoolCast(_, _, held)) if held.get().is_some_and(KernelTerm::has_exported_machine_leaf))
    }

    #[cfg(test)]
    pub(crate) fn written_call_has_native_output(&self) -> bool {
        if let Self::MachineObservationInput { observation, .. } = self {
            return matches!(observation.written_call_slot(), Some(WrittenWordSlot::Call(call)) if call.has_native_output());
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

    #[test]
    fn floating_word_arguments_borrow_arithmetic_before_export() {
        use crate::kernel::FloatBinaryOperator;
        let _session = crate::kernel::VerificationSession::enter();
        for (format, carrier) in [
            (KernelFloatType::Float32, MachineIntegerType::UInt32),
            (KernelFloatType::Float64, MachineIntegerType::UInt64),
        ] {
            let value = format.written_literal(carrier, 37);
            let negative = KernelTerm::float_negate(format, value.clone()).unwrap();
            let sum = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [value.clone(), negative.clone()],
            )
            .unwrap();
            let call = KernelTerm::written_word_call(
                MachineIntegerType::UInt8,
                "float_arguments".into(),
                [negative.clone(), sum.clone()].map(WrittenWordSlot::Float),
            );
            let before = (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count(),
            );
            let (_, words) = MachineOperandView::Shared(&call).word_call().unwrap();
            for (index, expected) in [&negative, &sum].into_iter().enumerate() {
                let (None, view) = words.argument(index).unwrap() else {
                    panic!("arithmetic argument has no integer declaration")
                };
                assert!(
                    matches!(view.float_operation(), Some(FloatOperandView::Shared(root)) if root == expected)
                );
                assert!(!expected.has_cached_machine_leaf());
            }
            assert!(!value.has_cached_machine_leaf());
            assert!(!call.node().written_call_has_native_output());
            assert_eq!(
                (
                    KernelTermExport::machine_export_count(),
                    KernelTermExport::float_export_count()
                ),
                before
            );
        }
    }

    /// Each slot opens to exactly the root its written word imports to.
    #[test]
    fn rewritten_float_slots_keep_literal_carriers_and_selected_call_inputs() {
        use crate::kernel::test_terms as roots;
        let _session = crate::kernel::VerificationSession::enter();
        let integer = roots::int32_variable(998317);
        let guard = KernelTerm::variable(KernelType::Bool, Variable(998318));
        let exports = KernelTermExport::machine_export_count();
        let floats = KernelTermExport::float_export_count();
        for (format, carrier, name) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::UInt32,
                "c_int32_to_float32",
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                "c_int32_to_float64",
            ),
        ] {
            let literal = format.written_literal(carrier, 0x8000_0001);
            let conversion =
                KernelTerm::float_convert(format, ProgramType::Int32, integer.clone()).unwrap();
            let choice = KernelTerm::conditional_raw(
                literal.ty().clone(),
                [guard.clone(), literal.clone(), conversion.clone()],
            );
            let called =
                KernelTerm::float_call(format, "float_input".into(), vec![(choice.clone(), None)]);
            let inputs = [&literal, &conversion, &choice, &called];
            let root = KernelTerm::written_word_call(
                MachineIntegerType::Int16,
                "float_slots".into(),
                inputs.map(|input| WrittenWordSlot::Float(input.clone())),
            );
            let (_, words) = MachineOperandView::Shared(&root).word_call().unwrap();
            for (i, expected) in inputs.into_iter().enumerate() {
                let (declared, argument) = words.argument(i).unwrap();
                assert_eq!(declared, (i == 0).then_some(carrier));
                assert!(
                    matches!(argument, MachineOperandView::Shared(selected) if selected == expected)
                );
                assert!(!expected.has_cached_machine_leaf());
            }
            assert_eq!(
                words.get(0).unwrap().written_literal_bits(),
                Some((carrier, 0x8000_0001))
            );
            let (callee, arguments) = words.get(1).unwrap().word_call().unwrap();
            assert_eq!(callee, name);
            assert!(
                matches!(arguments.get(0),Some(MachineOperandView::Shared(child)) if child == &integer)
            );
            assert!(words.get(2).unwrap().conditional_view().is_some());
            assert!(!root.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelTermExport::float_export_count(), floats);
    }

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
    fn written_machine_slots_open_to_their_typed_producers() {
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
        use WrittenCompoundPart as Part;
        use WrittenWordSlot as Slot;
        let integer = KernelTerm::variable(KernelType::Integer, Variable(997_604));
        let guard = StoredConditionTerm::variable(Variable(997_605));
        let value = t::int32_variable(997_607).with_machine_observation_type(Ty::UInt32);
        let cast = MachineCastSpelling::UInt64From32;
        let atom = |root: &KernelTerm| Slot::leaf_slot(root.written_operand_leaf().unwrap());
        let literal = t::uint64_literal(17);
        let variable = t::int32_variable(997_603);
        let count = KernelTerm::application_count(&count);
        let sum = t::int32_add(t::int32_variable(997_606), t::int32_literal(1));
        let inputs = [
            ("literal", atom(&literal), literal),
            ("variable", atom(&variable), variable),
            (
                "count",
                Slot::rewritten_argument(count.clone()).unwrap(),
                count,
            ),
            (
                "integer conversion",
                Slot::IntegerConversion(
                    SharedIntegerTerm::from_root(integer.clone()),
                    Ty::Int64,
                    OnceLock::new(),
                ),
                KernelTerm::integer_to_machine(Ty::Int64, integer).unwrap(),
            ),
            (
                "boolean cast",
                Slot::BoolCast(Ty::UInt8, guard.clone(), OnceLock::new()),
                KernelTerm::boolean_cast(Ty::UInt8, guard.kernel_operand()),
            ),
            (
                "binary",
                Slot::rewritten_argument(sum.clone()).unwrap(),
                sum,
            ),
            (
                "compound",
                Slot::Compound(Arc::new(WrittenCompound::from_parts(vec![
                    Part::Cast(cast, Ty::UInt32, Ty::UInt64),
                    Part::Atom(value.written_operand_leaf().unwrap()),
                ]))),
                KernelTerm::machine_cast_shared(cast, Ty::UInt32, Ty::UInt64, value),
            ),
        ];
        let arguments = vec![
            PureFunctionArgument::Value(t::int32_value(t::int32_variable(997_608))),
            PureFunctionArgument::from(
                SharedMachineIntegerTerm::observe_shared(
                    Ty::UInt32,
                    t::int32_add(t::int32_variable(997_609), t::int32_literal(2))
                        .with_machine_observation_type(Ty::UInt32),
                )
                .unwrap(),
            ),
        ];
        let exports = KernelTermExport::machine_export_count();
        for format in [Ty::Int32, Ty::UInt8, Ty::Int64, Ty::UInt64, Ty::Int128] {
            let input = |slot| KernelTerm::from_written_word_slot(format, slot);
            for (name, slot, producer) in &inputs {
                if let Slot::IntegerConversion(_, destination, held)
                | Slot::BoolCast(destination, _, held) = slot
                {
                    let (Some(width), MachineOperandView::Shared(operand)) = slot.argument() else {
                        panic!("typed conversion argument")
                    };
                    assert_eq!(width, *destination);
                    assert_eq!(operand, producer);
                    assert!(std::ptr::eq(held.get().unwrap(), operand));
                    assert!(!operand.has_cached_machine_leaf());
                }
                let root = input(slot.retained_input());
                let opened = root.opened_written_machine().expect("written machine word");
                assert_eq!(
                    opened,
                    producer.with_machine_observation_type(format),
                    "{name} as {format:?}"
                );
                if let Some(Slot::Compound(compound)) = root.node().written_word_slot() {
                    assert!(!compound.has_native_output());
                }
            }
            for (site, kind) in [
                (point.clone().for_exact_read(), LoadKind::Int32),
                (point.clone().for_indexed_cell_read(), LoadKind::Bits64),
                (point.clone().for_exact_read(), LoadKind::Int128),
            ] {
                let cell = KernelMemoryRead::at(site, &address);
                let read = cell.written_read(kind);
                let slot = Slot::Read(read.clone(), OnceLock::new());
                let (None, MachineOperandView::Shared(argument)) = slot.argument() else {
                    panic!("unsized read argument")
                };
                assert_eq!(
                    MachineOperandView::Shared(argument).written_read_parts(),
                    Some(read.written_read_parts())
                );
                assert!(!argument.has_exported_machine_leaf());
                let root = input(slot.retained_input());
                let opened = root.opened_written_machine().unwrap();
                if format == Ty::Int128 && kind == LoadKind::Int128 {
                    let Some(Slot::Read(selected, output)) = opened.node().written_word_slot()
                    else {
                        panic!("owned wide read");
                    };
                    assert_eq!(selected.written_read_parts(), read.written_read_parts());
                    assert_eq!(selected.borrowed_identity(), read.borrowed_identity());
                    assert!(output.get().is_none());
                } else {
                    assert_eq!(
                        opened,
                        cell.scalar_operand(format, kind),
                        "{kind:?} as {format:?}"
                    );
                }
                assert!(
                    matches!(root.node().written_word_slot(),Some(Slot::Read(_, output)) if output.get().is_none())
                );
            }
            if matches!(format, Ty::Int64 | Ty::UInt64) {
                let class = Some(CAccessClass::Scalar(CScalarClass::Int));
                let slot = Slot::Address(
                    Box::new(address.clone()),
                    AddressObjectClass::new(class.clone()),
                    OnceLock::new(),
                );
                let (None, MachineOperandView::Shared(argument)) = slot.argument() else {
                    panic!("unsized address argument")
                };
                assert_eq!(
                    *argument,
                    KernelTerm::rewritten_integer_address(Ty::UInt64, &address, class.clone())
                );
                assert!(!argument.has_exported_machine_leaf());
                assert_eq!(
                    input(slot),
                    KernelTerm::rewritten_integer_address(format, &address, class),
                );
            }
            for (name, args) in [("pick", arguments.as_slice()), ("flag", &[][..])] {
                let root = input(Slot::mixed_call(
                    name.into(),
                    args.iter().cloned(),
                    crate::kernel::DeclaredResultType::int32(),
                ));
                let opened = root.opened_written_machine().unwrap();
                let application = SharedPureApplication::intern_fixture(name.into(), args.to_vec());
                let expected =
                    KernelTermImport::for_exact_field_inputs().machine_call(format, &application);
                let (
                    KernelTermNode::Call {
                        name: actual,
                        arguments: opened_arguments,
                    },
                    KernelTermNode::Call {
                        name: target,
                        arguments: expected_arguments,
                    },
                ) = (opened.node(), expected.node())
                else {
                    panic!("{name} as {format:?}");
                };
                assert_eq!(actual, target);
                assert_eq!(opened_arguments.len(), expected_arguments.len());
                for (child, expected) in opened_arguments.iter().zip(expected_arguments) {
                    match (child.node(), expected.node()) {
                        (
                            KernelTermNode::CallArgument(left),
                            KernelTermNode::CallArgument(right),
                        ) => {
                            assert_eq!(left.index, right.index);
                            assert_eq!(left.value(), right.value());
                            assert_eq!(child.ty(), expected.ty());
                        }
                        _ => assert_eq!(child, expected, "{name} as {format:?}"),
                    }
                }
                assert!(
                    matches!(root.node().written_word_slot(),Some(Slot::MixedCall(call)) if !call.has_native_output())
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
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
        // The exact field encodes the constructor before the payload.
        // A literal carried by Shared has the same numeric storage key,
        // but its discriminant is different from a written literal.
        let ranks = [0isize, 18, 1, 0, 18, 0];
        let slots = leaves.map(|leaf| WrittenWordSlot::leaf_slot(leaf));
        let keys = slots.each_ref().map(|slot| {
            let WrittenWordSlot::Leaf(leaf, ..) = slot else {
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
        for (left, key) in ranks.into_iter().zip(keys) {
            let expected = match key.leaf() {
                WrittenMachineLeaf::Literal(format, bits) => hash_writes(&(left, format, bits)),
                WrittenMachineLeaf::Variable(variable) => hash_writes(&(left, variable)),
                WrittenMachineLeaf::ThreadHandle(handle) => hash_writes(&(left, handle)),
            };
            assert_eq!(hash_writes(key), expected);
            let exact = ExactWrittenKey::Word(key.clone());
            assert_eq!(exact.rank(), left);
            assert_eq!(hash_writes(&exact), expected);
            for (right, other) in ranks.into_iter().zip(keys) {
                let order = (left, key.leaf()).cmp(&(right, other.leaf()));
                assert_eq!(key == other, order.is_eq());
                assert_eq!(key.cmp(other), order);
                assert_eq!(exact.cmp(&ExactWrittenKey::Word(other.clone())), order);
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(slots.iter().all(|slot| {
            matches!(slot, WrittenWordSlot::Leaf(_, output) if output.get().is_none())
        }));
        for (expected, slot) in keys.into_iter().zip(&slots) {
            let WrittenWordSlot::Leaf(selected, output) = slot.retained_input() else {
                panic!("retained leaf")
            };
            assert_eq!(&selected, expected);
            assert!(output.get().is_none());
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
        let [left_slot, right_slot] = inputs.clone().map(|leaf| {
            let cast = WrittenCompound::from_parts(vec![
                Part::Cast(MachineCastSpelling::Generic, UInt64, Int64),
                Part::Atom(leaf.clone()),
            ]);
            let inner = WrittenWordSlot::untyped_call(
                "inner".into(),
                [
                    WrittenWordSlot::leaf_slot(leaf),
                    WrittenWordSlot::Compound(Arc::new(cast)),
                ],
            );
            WrittenWordSlot::untyped_call("outer".into(), [inner])
        });
        assert_eq!(
            ScalarStorageKey::for_written_slot(&left_slot),
            ScalarStorageKey::for_written_slot(&right_slot)
        );
        let [left, right] = [&left_slot, &right_slot].map(|slot| {
            let WrittenWordSlot::Call(call) = slot else {
                panic!("outer")
            };
            call.exact_key().expect("exact call")
        });
        assert!(left.compare(right).is_lt());
        for (slot, expected) in [left_slot, right_slot].into_iter().zip(inputs) {
            let WrittenWordSlot::Call(outer) = slot.retained_input() else {
                panic!("outer")
            };
            let ("outer", [WrittenWordSlot::Call(inner)]) = outer.parts() else {
                panic!("inner")
            };
            let (None, operand) = outer.parts().1[0].argument() else {
                panic!("unsized call")
            };
            let ("inner", children) = operand.word_call().unwrap() else {
                panic!("inner arguments")
            };
            assert_eq!(children.len(), inner.parts().1.len());
            assert!(std::ptr::eq(
                children.retained_word_slot(0).unwrap(),
                &inner.parts().1[0]
            ));
            assert!(
                matches!(operand, MachineOperandView::Shared(root) if !root.has_cached_machine_leaf())
            );
            let (
                "inner",
                [
                    WrittenWordSlot::Leaf(first, output),
                    WrittenWordSlot::Compound(cast),
                ],
            ) = inner.parts()
            else {
                panic!("call inputs")
            };
            let [
                Part::Cast(MachineCastSpelling::Generic, UInt64, Int64),
                Part::Atom(second),
            ] = cast.parts()
            else {
                panic!("cast child")
            };
            assert_eq!(first, &expected);
            assert_eq!(second, &expected);
            assert!(output.get().is_none() && !cast.has_native_output());
            assert!(!inner.has_native_output() && !outer.has_native_output());
        }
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
                let args = vec![
                    PureFunctionArgument::Value(ProgramValue::UInt32(
                        crate::kernel::RetainedUInt32::literal(7),
                    )),
                    PureFunctionArgument::ArrayRef {
                        point: Some(point),
                        pointer: pointer.clone(),
                        element_type: ProgramType::Int32,
                    },
                ];
                let application =
                    SharedPureApplication::intern_fixture("inner".into(), args.clone());
                let expected = ScalarStorageKey::captured_call(&application);
                let inner = WrittenWordSlot::mixed_call(
                    "inner".into(),
                    args,
                    crate::kernel::DeclaredResultType::int32(),
                );
                let root = KernelTerm::written_word_call(
                    MachineIntegerType::UInt64,
                    "outer".into(),
                    [inner],
                );
                assert_eq!(root.scalar_storage_key().word_call_arguments(), &[expected]);
                root
            });
            assert_eq!(roots[0].scalar_storage_key(), roots[1].scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, slots) = root.node().written_word_slots().unwrap();
                let [WrittenWordSlot::MixedCall(call)] = slots else {
                    panic!("retained mixed call");
                };
                assert!(!call.has_native_output());
                let (None, MachineOperandView::Shared(argument)) = slots[0].argument() else {
                    panic!("unsized mixed input")
                };
                let inner = argument
                    .node()
                    .written_word_mixed_call()
                    .expect("selected call");
                assert!(std::ptr::eq(call.parts().1, inner.parts().1));
                assert_eq!(inner.declared.get(), call.declared.get());
                let (name, args) = MachineOperandView::Shared(argument).mixed_call().unwrap();
                assert_eq!(name, "inner");
                assert_eq!(args.len(), call.arity());
                assert!(!call.has_native_output() && !inner.has_native_output());
                let selected = inner.argument(1, &mut KernelTermImport::default());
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
                let application = call.application();
                let PureFunctionArgument::ArrayRef {
                    point: Some(point), ..
                } = application.argument(1)
                else {
                    panic!("written array read");
                };
                assert_eq!(point.is_exact_read(), exact);
                assert!(!call.has_native_output());
                assert!(!root.node().written_call_has_native_output());
            }
        }
    }

    #[test]
    fn imported_scalar_observations_key_the_supplied_bits_without_opening_word_outputs() {
        let _session = crate::kernel::VerificationSession::enter();
        let observe = |root: &KernelTerm| {
            let KernelTermNode::ImportedScalar(input) = root.node() else {
                panic!("scalar input")
            };
            root.observe_imported_scalar(input)
        };
        use MachineIntegerType as Ty;
        let before = KernelTermExport::machine_export_count();
        let ty = KernelMatch::test_scrutinee(vec![]).algebraic_type;
        let wrap = |input: &KernelTerm| {
            KernelTerm::algebraic_call(ty.clone(), "capture".into(), vec![(input.clone(), None)])
        };
        for ty in [
            ProgramType::Bool,
            ProgramType::Float32,
            ProgramType::Float64,
        ] {
            let literal = |format, bits| {
                WrittenWordSlot::rewritten_argument(KernelTerm::written_machine_literal(
                    format, bits,
                ))
                .unwrap()
            };
            let make = |format, bits| KernelTerm::owned_imported_scalar(ty, literal(format, bits));
            let a = make(Ty::UInt32, 17);
            let b = make(Ty::UInt32, 17);
            let c = make(Ty::Int32, 17);
            let d = make(Ty::UInt32, (1u128 << 80) | 17);
            assert_ne!(a, b);
            let observed = observe(&a);
            assert_ne!(observed, a);
            assert!(wrap(&a).algebraic_syntax_equal(&wrap(&b)));
            assert!(wrap(&a).algebraic_syntax_equal(&wrap(&observed)));
            assert!(!wrap(&a).algebraic_syntax_equal(&wrap(&c)));
            assert!(!wrap(&a).algebraic_syntax_equal(&wrap(&d)));
            assert_eq!(observe(&b), observed);
            assert_eq!(observe(&observed), observed);
            assert_ne!(observe(&c), observed);
            assert_ne!(observe(&d), observed);
            for term in [&a, &b, &c, &d, &observed] {
                let Some(WrittenWordSlot::Leaf(_, output)) = term.node().written_word_slot() else {
                    panic!("literal")
                };
                assert!(output.get().is_none());
            }
        }
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let call = |name: &str, bits| {
                KernelTerm::opaque_float_call(
                    format,
                    name.into(),
                    vec![
                        WrittenWordSlot::rewritten_argument(
                            crate::kernel::test_terms::int32_literal(bits),
                        )
                        .unwrap(),
                    ],
                )
            };
            let a = call("load_bits", 7);
            let b = call("load_bits", 7);
            assert_ne!(a, b);
            assert_eq!(observe(&a), observe(&b));
            assert_ne!(observe(&a), observe(&call("load_bits", 8)));
            assert_ne!(observe(&a), observe(&call("other", 7)));
            assert!(wrap(&a).algebraic_syntax_equal(&wrap(&b)));
            assert!(!wrap(&a).algebraic_syntax_equal(&wrap(&call("load_bits", 8))));
            assert!(!a.node().written_call_has_native_output());
            assert!(!b.node().written_call_has_native_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), before);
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
                KernelTerm::owned_imported_scalar(
                    ProgramType::UInt64,
                    WrittenWordSlot::Address(
                        Box::new(addr.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                        OnceLock::new(),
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
            use crate::kernel::test_terms::{int32_literal, int32_variable};
            use WrittenCompoundPart as Part;
            use WrittenWordSlot as Slot;
            let accumulator = Variable(997557);
            let item = Variable(997558);
            let guard = StoredConditionTerm::variable(Variable(997559));
            let atom = |root: KernelTerm| Part::Atom(root.written_operand_leaf().unwrap());
            let make = |exact, item, end| {
                let (site, name, class) = selection(exact);
                let read = KernelMemoryRead::at(site, &address).written_read(LoadKind::Int32);
                // The address under this unsized choice is a written field.
                // Opening the entire fold would assign an Int32 carrier to it.
                let parts = vec![
                    Part::fixture_match(
                        scrutinee.clone(),
                        "Arm",
                        vec![AlgebraicValue::Integer(IntegerTerm::Variable(binder))],
                        BindingNames::written(&[name.into()]),
                    ),
                    Part::Fold(accumulator, item),
                    Part::Leaf(Slot::Read(read, OnceLock::new())),
                    atom(int32_literal(end)),
                    atom(int32_literal(0)),
                    Part::Choice(guard.clone()),
                    Part::Leaf(Slot::Address(
                        Box::new(address.clone()),
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                        OnceLock::new(),
                    )),
                    atom(int32_variable(binder.0)),
                ];
                let slot = Slot::Compound(Arc::new(WrittenCompound::from_parts(parts)));
                let expected = ScalarStorageKey::for_written_slot(&slot);
                let root = KernelTerm::from_written_word_slot(MachineIntegerType::UInt64, slot);
                assert_eq!(root.scalar_storage_key(), expected);
                assert!(!root.written_compound_has_native_output());
                root
            };
            let roots = [exact_first, !exact_first].map(|exact| make(exact, item, 1));
            let key = roots[0].scalar_storage_key();
            assert_eq!(key, roots[1].scalar_storage_key());
            assert!(
                roots
                    .iter()
                    .all(|root| MachineOperandView::Shared(root).is_written_match())
            );
            assert_ne!(
                key,
                make(exact_first, Variable(997560), 1).scalar_storage_key()
            );
            assert_ne!(key, make(exact_first, item, 2).scalar_storage_key());
            for (root, exact) in [(&roots[1], !exact_first), (&roots[0], exact_first)] {
                let (_, name, class) = selection(exact);
                let Some(Slot::Compound(compound)) = root.node().written_word_slot() else {
                    panic!("stored match")
                };
                let [
                    Part::Match(selected, arms),
                    Part::Fold(acc, index),
                    Part::Leaf(Slot::Read(read, read_output)),
                    Part::Atom(end),
                    Part::Atom(initial),
                    Part::Choice(condition),
                    Part::Leaf(Slot::Address(pointer, declaration, address_output)),
                    Part::Atom(otherwise),
                ] = compound.parts()
                else {
                    panic!("match with a conditional fold body")
                };
                assert_eq!(selected.old_form(), &scrutinee);
                let [arm] = arms.as_ref() else {
                    panic!("one declaration")
                };
                assert_eq!(arm.variant, "Arm");
                assert_eq!(arm.binding_name(0), Some(name));
                assert_eq!((*acc, *index), (accumulator, item));
                assert_eq!(read.point().is_exact_read(), exact);
                assert_eq!(read.written_read_parts().1, &address);
                assert_eq!(read.written_read_parts().2, LoadKind::Int32);
                assert_eq!(
                    end.leaf(),
                    WrittenMachineLeaf::Literal(MachineIntegerType::Int32, 1)
                );
                assert_eq!(
                    initial.leaf(),
                    WrittenMachineLeaf::Literal(MachineIntegerType::Int32, 0)
                );
                assert_eq!(condition.kernel_operand(), guard.kernel_operand());
                assert_eq!(pointer.as_ref(), &address);
                assert_eq!(declaration.class(), Some(CAccessClass::Scalar(class)));
                assert_eq!(otherwise.leaf(), WrittenMachineLeaf::Variable(binder));
                assert!(read_output.get().is_none() && address_output.get().is_none());
                assert!(!compound.has_native_output());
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
                let key = KernelTerm::machine_cast_shared(
                    MachineCastSpelling::Generic,
                    MachineIntegerType::Int32,
                    MachineIntegerType::UInt64,
                    unary.clone(),
                )
                .scalar_storage_key();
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
            let expected = KernelTerm::machine_word_call(
                MachineIntegerType::UInt64,
                "subtract_slots".into(),
                arguments.to_vec(),
            );
            assert_eq!(before, expected.scalar_storage_key());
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
            let (format, MachineOperandView::Shared(selected)) = slots[1].argument() else {
                panic!("selected binary argument")
            };
            assert_eq!(format, Some(second));
            assert_eq!(selected.id(), arguments[1].id());
            assert!(!a.has_written_output() && !b.has_written_output());
            assert!(!producer.node().written_call_has_native_output());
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
                let (name, slots) = root.node().written_word_slots().unwrap();
                let [
                    WrittenWordSlot::Address(pointer, selected, address),
                    WrittenWordSlot::IntegerConversion(value, destination, conversion),
                    WrittenWordSlot::Float(float),
                ] = slots
                else {
                    panic!("selected word slots")
                };
                assert_eq!(name, "selected_slots");
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                assert_eq!(*destination, ty);
                let key = root.scalar_storage_key();
                let address_key = ScalarStorageKey::integer_address(pointer);
                assert_eq!(
                    key.word_call_arguments(),
                    &[
                        address_key.clone(),
                        ScalarStorageKey::integer_conversion(value, ty),
                        float.scalar_storage_key()
                    ],
                );
                assert_eq!(key.matches_written_call(name, slots), Some(true));
                let standalone_root =
                    KernelTerm::from_written_word_slot(ty, slots[0].retained_input());
                assert_eq!(standalone_root.scalar_storage_key(), address_key);
                let Some(WrittenWordSlot::Address(_, selected, output)) =
                    standalone_root.node().written_word_slot()
                else {
                    panic!("standalone address slot");
                };
                assert_eq!(selected.class(), Some(CAccessClass::Scalar(class)));
                assert!(output.get().is_none());
                assert!(address.get().is_none() && conversion.get().is_none());
                assert!(!float.has_cached_machine_leaf());
                assert!(!root.node().written_call_has_native_output());
            }
        }
    }

    #[test]
    fn nested_word_arguments_keep_supplied_producers_carriers_and_written_children() {
        let _session = crate::kernel::VerificationSession::enter();
        let x = Variable(997540);
        let y = Variable(997541);
        let guard = Variable(997542);
        use crate::kernel::test_terms::int32_var;
        use WrittenCompoundPart as Part;
        use WrittenWordSlot as Slot;
        let variable = |name| Slot::rewritten_argument(int32_var(name)).unwrap();
        let g = Slot::untyped_call("g".into(), [variable(x)]);
        let choice = Slot::Compound(Arc::new(WrittenCompound::from_parts(vec![
            Part::Choice(StoredConditionTerm::variable(guard)),
            Part::Atom(int32_var(x).written_operand_leaf().unwrap()),
            Part::Atom(int32_var(y).written_operand_leaf().unwrap()),
        ])));
        let outer = MachineIntegerType::UInt8;
        let raw = KernelTerm::written_word_call(
            outer,
            "f".into(),
            [g.retained_input(), choice.retained_input()],
        );
        let expected = raw.scalar_storage_key();
        for root in [raw.clone(), raw.opened_written_machine().unwrap()] {
            let stored = StoredMachineTerm::from_root(root).unwrap();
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
            assert_eq!(stored.storage_key(), &expected);
            assert!(!stored.has_written_output());
            assert!(
                !stored
                    .operand_root()
                    .node()
                    .written_call_has_native_output()
            );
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
        let formatted = StoredMachineTerm::from_root(KernelTerm::from_written_word_slot(
            wide,
            choice.retained_input(),
        ))
        .unwrap();
        let root = KernelTerm::written_word_call(
            outer,
            "f".into(),
            [supplied.into(), formatted.into(), variable(y)],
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
        let expected = ScalarStorageKey::for_written_call("f", &[g, choice, variable(y)]);
        assert_eq!(stored.storage_key(), &expected);
        assert!(!stored.has_written_output());
        assert!(
            !stored
                .operand_root()
                .node()
                .written_call_has_native_output()
        );
    }

    #[test]
    fn unsized_and_produced_literal_arguments_keep_their_own_carriers() {
        let _session = crate::kernel::VerificationSession::enter();
        let written = MachineIntegerType::UInt8;
        let carrier = MachineIntegerType::Int64;
        let root = KernelTerm::written_machine_literal(written, 0x101)
            .with_machine_observation_type(carrier);
        let leaf = root.written_operand_leaf().unwrap();
        let stored = StoredMachineTerm::from_root(root.clone()).unwrap();
        let raw_slot = WrittenWordSlot::leaf_slot(leaf.clone());
        let produced_slot = WrittenWordSlot::from(stored);
        for ((format, child), expected) in [
            (leaf.argument(), written),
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
        let format = MachineIntegerType::UInt8;
        let application = SharedPureApplication::intern("n".into(), vec![]);
        let make_call = |written, bits, id| {
            let arguments = [
                crate::kernel::test_terms::int32_variable(997531),
                KernelTerm::written_machine_literal(written, bits),
                KernelTerm::thread_handle(ThreadHandleId(id)),
                KernelTerm::application_count(&application),
            ];
            let expected =
                KernelTerm::machine_word_call(format, "unsized_atoms".into(), arguments.to_vec());
            let root = KernelTerm::written_word_call(
                format,
                "unsized_atoms".into(),
                arguments.map(|root| WrittenWordSlot::rewritten_argument(root).unwrap()),
            );
            assert_eq!(root.scalar_storage_key(), expected.scalar_storage_key());
            root
        };
        let root = make_call(format, 0x101, 23);
        let key = root.scalar_storage_key();
        for other in [
            make_call(MachineIntegerType::Int8, 0x101, 23),
            make_call(format, 1, 23),
            make_call(format, 0x101, 24),
        ] {
            assert_ne!(key, other.scalar_storage_key());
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
        let (_, MachineOperandView::Shared(selected)) = slots[2].argument() else {
            panic!("thread handle");
        };
        assert_eq!(selected.id(), leaf.root().id());
        assert!(literal.get().is_none() && handle.get().is_none() && !count.has_written_output());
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
            slots[1].written_leaf(),
            Some(WrittenMachineLeaf::Literal(format, 0x101))
        );
        assert_ne!(*selected, KernelTerm::machine_word(format, 1));
        assert!(view.constant_at(format).is_none());
        assert_eq!(key.matches_written_call("unsized_atoms", slots), Some(true));
        assert!(!root.node().written_call_has_native_output());
        assert!(literal.get().is_none() && handle.get().is_none() && !count.has_written_output());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/written_word.rs");
}
