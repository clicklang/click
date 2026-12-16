use super::exact_key::ExactCastKey;
use super::*;
use crate::kernel::execution_value::WrittenOperandLeaf;
use crate::kernel::execution_value::storage_keys::AlgebraicStorageKey;
use crate::kernel::{ResourceFieldRoot, ResourceFieldValue, RetainedProgramValue};

/// An exact prefix spelling that a slot owns before its parent supplies a type.
#[derive(Debug)]
pub(crate) struct WrittenCompound {
    parts: Box<[WrittenCompoundPart]>,
    /// One key per match part, in order, built when the compound is built.
    match_keys: Box<[MatchKey]>,
    has_written_source: bool,
    /// Borrowed by views of the unsized argument. A typed parent can
    /// still request a different reading with `opened`.
    argument: OnceLock<KernelTerm>,
    #[cfg(test)]
    exported: OnceLock<()>,
    exact_cast_key: OnceLock<Option<ExactCastKey>>,
}

#[derive(Debug)]
pub(crate) enum WrittenCompoundPart {
    Cast(MachineCastSpelling, MachineIntegerType, MachineIntegerType),
    Choice(StoredConditionTerm),
    Fold(Variable, Variable),
    Match(StoredAlgebraicTerm, Box<[WrittenMatchDeclaration]>),
    Atom(WrittenOperandLeaf),
    Leaf(WrittenWordSlot),
}

/// A match's identity apart from its declarations' spelling: its
/// scrutinee's root and each binding's field key. A scrutinee or binding that
/// arrived as a native input is imported once, here, so later comparisons
/// compare roots and interned keys and never walk the input.
#[derive(Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) struct MatchKey {
    scrutinee: KernelTerm,
    bindings: Box<[AlgebraicStorageKey]>,
}

impl MatchKey {
    fn new(scrutinee: &StoredAlgebraicTerm, declarations: &[WrittenMatchDeclaration]) -> Self {
        Self {
            scrutinee: scrutinee.kernel_operand(),
            bindings: declarations
                .iter()
                .flat_map(|declaration| &declaration.bindings)
                .map(WrittenMatchBinding::key)
                .collect(),
        }
    }
}

#[derive(Clone, Debug)]
pub(crate) struct WrittenMatchDeclaration {
    pub(in crate::kernel) variant: String,
    pub(in crate::kernel) bindings: Vec<WrittenMatchBinding>,
    binding_names: BindingNames,
}

#[derive(Clone, Debug)]
pub(crate) enum WrittenMatchBinding {
    Program(RetainedProgramValue),
    Integer(StoredIntegerTerm),
    Algebraic(StoredAlgebraicTerm),
}

impl From<AlgebraicValue> for WrittenMatchBinding {
    fn from(value: AlgebraicValue) -> Self {
        match value {
            AlgebraicValue::Program(value) => Self::Program(value.into()),
            AlgebraicValue::Integer(value) => Self::Integer(value.into()),
            AlgebraicValue::Algebraic(value) => Self::Algebraic(value.into()),
        }
    }
}

impl WrittenMatchDeclaration {
    /// The written name of the binding at `index`, when it has one. Binding
    /// names compare equal by design, so a key compares these instead.
    pub(in crate::kernel) fn binding_name(&self, index: usize) -> Option<&str> {
        self.binding_names.get(index)
    }
}

impl WrittenMatchBinding {
    pub(in crate::kernel) fn machine_variable(&self) -> Option<Variable> {
        let Self::Program(value) = self else {
            return None;
        };
        MachineIntegerType::from_program_type(value.program_type())?;
        match value.written_machine_leaf()? {
            WrittenMachineLeaf::Variable(variable) => Some(variable),
            _ => None,
        }
    }

    pub(in crate::kernel) fn field(&self) -> ResourceFieldRoot<'_> {
        match self {
            Self::Program(value) => ResourceFieldRoot::Program(value),
            Self::Integer(value) => match value.root() {
                Some(root) => ResourceFieldRoot::Integer(root),
                None => ResourceFieldRoot::Input(ResourceFieldValue::Integer(value.old_form())),
            },
            Self::Algebraic(value) => match value.root() {
                Some(root) => ResourceFieldRoot::Algebraic(root),
                None => ResourceFieldRoot::Input(ResourceFieldValue::Algebraic(value.old_form())),
            },
        }
    }

    fn operand(&self, import: &mut KernelTermImport) -> KernelTerm {
        match self {
            Self::Program(value) => match value.value() {
                crate::kernel::ExecutionValue::Shared(root) => root.clone(),
                crate::kernel::ExecutionValue::Native(value) => import.program_value(value),
            },
            Self::Integer(value) => value.clone().into_shared().root().clone(),
            Self::Algebraic(value) => value.kernel_operand(),
        }
    }

    #[cfg(test)]
    fn written(&self) -> AlgebraicValue {
        match self {
            Self::Program(value) => AlgebraicValue::Program(value.old_form().clone()),
            Self::Integer(value) => AlgebraicValue::Integer(value.old_form().clone()),
            Self::Algebraic(value) => AlgebraicValue::Algebraic(value.old_form().clone()),
        }
    }

    pub(in crate::kernel) fn key(&self) -> AlgebraicStorageKey {
        match self {
            Self::Program(value) => AlgebraicStorageKey::stored_program_field(value.storage_key()),
            Self::Integer(value) => value.root().map_or_else(
                || {
                    AlgebraicStorageKey::native_field(&AlgebraicValue::Integer(
                        value.old_form().clone(),
                    ))
                },
                AlgebraicStorageKey::field,
            ),
            Self::Algebraic(value) => AlgebraicStorageKey::field(&value.kernel_operand()),
        }
    }
}

impl WrittenWordSlot {
    // The caller supplies the input type. Written conversions, choices and
    // matches may alternate arbitrarily, so all three use the same work list.
    pub(in crate::kernel) fn numeric_operand(&self, ty: ProgramType) -> KernelTerm {
        use crate::kernel::primitives::float_conversion::numeric_float_conversion_types;
        use WrittenCompoundPart as Part;
        enum Task<'a> {
            Input(ProgramType, &'a WrittenWordSlot),
            Convert(ProgramType, ProgramType),
            Choice(ProgramType, &'a StoredConditionTerm),
            Match(
                ProgramType,
                &'a StoredAlgebraicTerm,
                &'a [WrittenMatchDeclaration],
            ),
            Ready(KernelTerm),
        }
        let mut pending = vec![Task::Input(ty, self)];
        let mut values: Vec<KernelTerm> = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            let mut child = || values.pop().expect("numeric operand");
            let root = match task {
                Task::Ready(root) => root,
                Task::Convert(source, target) => {
                    KernelTerm::numeric_float_convert(target, source, child())
                        .expect("conversion signature")
                }
                Task::Choice(ty, guard) => KernelTerm::conditional_raw(
                    KernelType::Program(ty),
                    [guard.kernel_operand(), child(), child()],
                ),
                Task::Match(ty, scrutinee, arms) => {
                    WrittenCompound::numeric_match(ty, scrutinee, arms, child)
                }
                Task::Input(ty, Self::Call(call)) => {
                    if let [argument] = call.slots.as_ref()
                        && let Some((source, target)) = numeric_float_conversion_types(&call.name)
                        && target == ty
                    {
                        pending.push(Task::Convert(source, target));
                        pending.push(Task::Input(source, argument));
                        continue;
                    }
                    let input = WrittenWordInput::Call(call.retained_input());
                    if let Some(machine) = MachineIntegerType::from_program_type(ty) {
                        KernelTerm::from_written_word_input(machine, input)
                    } else {
                        KernelTerm::exact_scalar_input(ty, input)
                    }
                }
                Task::Input(ty, slot) => {
                    if let Some(machine) = MachineIntegerType::from_program_type(ty) {
                        slot.opened(machine)
                    } else {
                        let format =
                            KernelFloatType::from_program_type(ty).expect("numeric source");
                        if let Self::Compound(word) = slot
                            && matches!(word.parts.first(), Some(Part::Choice(_) | Part::Match(..)))
                        {
                            // Prefix order makes the leftmost result the next one popped.
                            let mut parts = word.parts.iter();
                            while let Some(part) = parts.next() {
                                crate::instrumentation::record_deterministic_work(1);
                                pending.push(match part {
                                    Part::Choice(guard) => Task::Choice(ty, guard),
                                    Part::Match(scrutinee, arms) => {
                                        Task::Match(ty, scrutinee, arms)
                                    }
                                    Part::Atom(atom) => Task::Ready(
                                        Self::leaf_slot(atom.clone()).float_input(format),
                                    ),
                                    Part::Leaf(slot) => Task::Input(ty, slot),
                                    Part::Cast(..) | Part::Fold(..) => Task::Ready(
                                        WrittenCompound::opaque_float_branch(ty, part, &mut parts),
                                    ),
                                });
                            }
                            continue;
                        }
                        slot.float_input(format)
                    }
                }
            };
            values.push(root);
        }
        debug_assert_eq!(values.len(), 1);
        values.pop().expect("numeric root")
    }
}

impl WrittenCompoundPart {
    pub(in crate::kernel::primitives) fn arity(&self) -> usize {
        match self {
            Self::Cast(..) => 1,
            Self::Choice(_) => 2,
            Self::Match(_, arms) => arms.len(),
            Self::Fold(..) => 4,
            Self::Atom(_) | Self::Leaf(_) => 0,
        }
    }

    fn literal(&self) -> Option<(MachineIntegerType, u128)> {
        let leaf = match self {
            Self::Atom(atom) => atom.leaf(),
            Self::Leaf(slot) => slot.written_leaf()?,
            _ => return None,
        };
        match leaf {
            WrittenMachineLeaf::Literal(ty, bits) => Some((ty, bits)),
            _ => None,
        }
    }
}

impl WrittenWordSlot {
    pub(in crate::kernel::primitives::kernel_term) fn constant_reading(
        &self,
    ) -> Option<KernelMachineLiteral> {
        use KernelMachineLiteral as Literal;
        match self {
            Self::Produced(producer) => producer.operand_root().observed_machine_constant(),
            Self::Address(address, ..) if address.shared().is_null() => Some(Literal::UInt64(0)),
            Self::Compound(compound) => compound.constant_reading(),
            Self::Leaf(atom, ..) => written_constant(atom),
            Self::Float(root) => {
                let mut input = root;
                loop {
                    crate::instrumentation::record_deterministic_work(1);
                    match input.node() {
                        KernelTermNode::If { arguments } => {
                            let KernelTermNode::BoolLiteral(condition) = arguments[0].node() else {
                                return None;
                            };
                            input = &arguments[if *condition { 1 } else { 2 }];
                        }
                        KernelTermNode::ImportedScalar(_) => {
                            return input.node().written_word_slot()?.constant_reading();
                        }
                        KernelTermNode::CallArgument(_) | KernelTermNode::ObservedArgument(_) => {
                            input = FloatOperandView::argument_root(input)?
                        }
                        KernelTermNode::FloatLiteral { carrier, bits } => {
                            return written_literal_constant(*carrier, *bits);
                        }
                        _ => return None,
                    }
                }
            }
            Self::Address(..)
            | Self::Read(..)
            | Self::Call(_)
            | Self::MixedCall(_)
            | Self::BoolCast(..)
            | Self::IntegerConversion(..) => None,
        }
    }
}

fn written_literal_constant(
    format: MachineIntegerType,
    bits: u128,
) -> Option<KernelMachineLiteral> {
    use MachineIntegerType as T;
    Some(match format {
        T::Int32 | T::UInt32 => KernelMachineLiteral::Word32(bits as u32),
        T::Int64 => KernelMachineLiteral::Int64(bits as i64),
        T::UInt64 => KernelMachineLiteral::UInt64(bits as u64),
        _ => return None,
    })
}

fn written_constant(atom: &WrittenOperandLeaf) -> Option<KernelMachineLiteral> {
    let WrittenMachineLeaf::Literal(ty, bits) = atom.leaf() else {
        return None;
    };
    if matches!(atom, WrittenOperandLeaf::Shared(_)) && ty.format().bits() == 32 {
        return None;
    }
    written_literal_constant(ty, bits)
}

impl WrittenCompound {
    // A widening can extend an immediate literal, or reuse an existing
    // 64-bit reading. A computed 32-bit value is never an immediate literal.
    fn constant_reading(&self) -> Option<KernelMachineLiteral> {
        use KernelMachineLiteral as Literal;
        use MachineCastSpelling as Cast;
        use MachineIntegerType as T;
        use WrittenCompoundPart as Part;
        let mut parts = self.parts.iter().peekable();
        let mut casts = Vec::new();
        let mut value = loop {
            crate::instrumentation::record_deterministic_work(1);
            match parts.next()? {
                Part::Cast(encoding, ..) => match (encoding, parts.peek()?.literal()) {
                    (Cast::Int64From32, Some((T::Int32 | T::UInt32, bits))) => {
                        break Literal::Int64(i64::from(bits as i32));
                    }
                    (Cast::Int64FromUInt32, Some((T::Int32 | T::UInt32, bits))) => {
                        break Literal::Int64(i64::from(bits as u32));
                    }
                    (Cast::UInt64FromInt32, Some((T::Int32 | T::UInt32, bits))) => {
                        break Literal::UInt64(i64::from(bits as i32) as u64);
                    }
                    (Cast::UInt64From32, Some((T::Int32 | T::UInt32, bits))) => {
                        break Literal::UInt64(u64::from(bits as u32));
                    }
                    (Cast::UInt64FromInt64, Some((T::Int64, bits))) => {
                        break Literal::UInt64(bits as u64);
                    }
                    (Cast::Generic | Cast::UInt32From64, _) => return None,
                    _ => casts.push(*encoding),
                },
                Part::Choice(guard) => {
                    if !guard.producer_view().constant()? {
                        let mut remaining = 1;
                        while remaining != 0 {
                            crate::instrumentation::record_deterministic_work(1);
                            remaining = remaining - 1 + parts.next()?.arity();
                        }
                    }
                }
                Part::Match(..) | Part::Fold(..) => return None,
                Part::Atom(atom) => break written_constant(atom)?,
                Part::Leaf(slot) => break slot.constant_reading()?,
            }
        };
        for encoding in casts.into_iter().rev() {
            value = match encoding {
                Cast::Int64From32 | Cast::Int64FromUInt32 => Literal::Int64(value.signed64()?),
                Cast::UInt64FromInt32 | Cast::UInt64From32 | Cast::UInt64FromInt64 => {
                    Literal::UInt64(value.unsigned64()?)
                }
                Cast::Generic | Cast::UInt32From64 => return None,
            };
        }
        Some(value)
    }

    fn numeric_match(
        ty: ProgramType,
        scrutinee: &StoredAlgebraicTerm,
        declarations: &[WrittenMatchDeclaration],
        mut child: impl FnMut() -> KernelTerm,
    ) -> KernelTerm {
        let mut import = KernelTermImport::for_exact_field_inputs();
        let arms = declarations
            .iter()
            .map(|declaration| {
                let arm = KernelMatchArm {
                    variant: declaration.variant.clone(),
                    bindings: declaration
                        .bindings
                        .iter()
                        .map(|binding| binding.operand(&mut import))
                        .collect(),
                    binding_names: declaration.binding_names.clone(),
                };
                (arm, child())
            })
            .collect();
        KernelMatch::new(KernelType::Program(ty), scrutinee.kernel_operand(), arms)
            .expect("numeric match operands")
            .into_term()
    }

    // Integer casts and folds inside a floating branch stay opaque. Keep the
    // entire subtree as one input, with no interpretation of its children.
    fn opaque_float_branch<'a>(
        ty: ProgramType,
        first: &'a WrittenCompoundPart,
        parts: &mut std::slice::Iter<'a, WrittenCompoundPart>,
    ) -> KernelTerm {
        use WrittenCompoundPart as Part;
        let mut remaining = 1;
        let mut subtree = Vec::new();
        for part in std::iter::once(first).chain(parts) {
            crate::instrumentation::record_deterministic_work(1);
            remaining = remaining - 1 + part.arity();
            subtree.push(match part {
                Part::Cast(encoding, source, target) => Part::Cast(*encoding, *source, *target),
                Part::Choice(guard) => Part::Choice(guard.clone()),
                Part::Fold(accumulator, item) => Part::Fold(*accumulator, *item),
                Part::Match(scrutinee, arms) => Part::Match(scrutinee.clone(), arms.clone()),
                Part::Atom(atom) => Part::Atom(atom.clone()),
                Part::Leaf(slot) => Part::Leaf(slot.retained_input()),
            });
            if remaining == 0 {
                break;
            }
        }
        debug_assert_eq!(remaining, 0);
        let slot = WrittenWordSlot::Compound(Arc::new(Self::from_parts(subtree)));
        KernelTerm::exact_scalar_input(ty, WrittenWordInput::Word(slot))
    }

    pub(super) fn new(word: OldMachineTerm) -> Self {
        use OldMachineTerm as Old;
        use WrittenCompoundPart as Part;

        let mut pending = vec![word];
        let mut parts = Vec::new();
        while let Some(word) = pending.pop() {
            parts.push(match word {
                Old::Cast {
                    spelling,
                    from,
                    to,
                    value,
                } => {
                    pending.push(*value);
                    Part::Cast(spelling, from, to)
                }
                Old::If {
                    condition,
                    then_term,
                    else_term,
                } => {
                    pending.extend([*else_term, *then_term]);
                    Part::Choice(condition)
                }
                Old::RangeFold {
                    start,
                    end,
                    initial,
                    accumulator,
                    item,
                    body,
                } => {
                    pending.extend([*body, *initial, *end, *start]);
                    Part::Fold(accumulator, item)
                }
                Old::AlgebraicMatch { scrutinee, arms } => {
                    let mut declarations = Vec::with_capacity(arms.len());
                    let mut bodies = Vec::with_capacity(arms.len());
                    for arm in arms {
                        declarations.push(WrittenMatchDeclaration {
                            variant: arm.variant,
                            bindings: arm.bindings.into_iter().map(Into::into).collect(),
                            binding_names: arm.binding_names,
                        });
                        bodies.push(arm.body);
                    }
                    pending.extend(bodies.into_iter().rev());
                    Part::Match((*scrutinee).into(), declarations.into_boxed_slice())
                }
                leaf => match WrittenOperandLeaf::from_word(&leaf) {
                    Some(atom) => Part::Atom(atom),
                    None => Part::Leaf(leaf.into()),
                },
            });
        }
        Self::from_parts(parts)
    }

    pub(super) fn from_parts(parts: Vec<WrittenCompoundPart>) -> Self {
        use WrittenCompoundPart as Part;
        let has_written_source = parts.iter().any(|part| match part {
            Part::Cast(..) | Part::Atom(_) => false,
            Part::Choice(_) | Part::Fold(..) | Part::Match(..) => true,
            Part::Leaf(slot) => slot.has_written_source(),
        });
        let match_keys = parts
            .iter()
            .filter_map(|part| match part {
                Part::Match(scrutinee, declarations) => {
                    Some(MatchKey::new(scrutinee, declarations))
                }
                _ => None,
            })
            .collect();
        Self {
            parts: parts.into_boxed_slice(),
            match_keys,
            has_written_source,
            argument: OnceLock::new(),
            #[cfg(test)]
            exported: OnceLock::new(),
            exact_cast_key: OnceLock::new(),
        }
    }

    pub(in crate::kernel::primitives::kernel_term) fn has_written_source(&self) -> bool {
        self.has_written_source
    }

    pub(in crate::kernel) fn parts(&self) -> &[WrittenCompoundPart] {
        &self.parts
    }

    /// The keys of this compound's match parts, in part order.
    pub(in crate::kernel) fn match_keys(&self) -> &[MatchKey] {
        &self.match_keys
    }

    /// An unsized argument uses the result of its first declared arm.
    /// A cast supplies its destination before its operand, and a fold
    /// always binds Int32 words. A selection of bare names uses the
    /// canonical Int32 observation of a machine variable. The parent
    /// call's result type never enters this choice.
    pub(in crate::kernel) fn argument_root(&self) -> &KernelTerm {
        self.argument.get_or_init(|| self.open_argument())
    }

    fn open_argument(&self) -> KernelTerm {
        use WrittenCompoundPart as Part;
        let format = self.parts.iter().find_map(|part| {
            crate::instrumentation::record_deterministic_work(1);
            match part {
                Part::Cast(_, _, to) => Some(*to),
                Part::Fold(..) => Some(MachineIntegerType::Int32),
                Part::Choice(_) | Part::Match(..) => None,
                Part::Atom(leaf) => leaf.argument().0,
                Part::Leaf(slot) => match slot {
                    WrittenWordSlot::Read(read, _) => {
                        read.written_read_parts().2.written_integer_format()
                    }
                    WrittenWordSlot::Address(..) => Some(MachineIntegerType::UInt64),
                    WrittenWordSlot::IntegerConversion(_, format, _)
                    | WrittenWordSlot::BoolCast(format, _, _) => Some(*format),
                    WrittenWordSlot::Produced(producer) => Some(producer.format()),
                    WrittenWordSlot::Leaf(leaf, ..) => leaf.argument().0,
                    WrittenWordSlot::Call(call)
                        if crate::kernel::layout_term_spelling(
                            call.parts().0,
                            call.parts().1.len(),
                        )
                        .is_some() =>
                    {
                        Some(MachineIntegerType::UInt64)
                    }
                    _ => None,
                },
            }
        });
        self.opened(format.unwrap_or(MachineIntegerType::Int32))
    }

    /// Open the prefix spelling at the width selected by its parent. Casts
    /// supply their own source width and machine folds have int32 children.
    /// Reading the parts in reverse then gives the children of each node
    /// in written order, without recursive descent or a second word tree.
    pub(super) fn opened(&self, result: MachineIntegerType) -> KernelTerm {
        use WrittenCompoundPart as Part;

        let mut pending = vec![result];
        let formats = self
            .parts
            .iter()
            .map(|part| {
                crate::instrumentation::record_deterministic_work(1);
                let format = pending.pop().expect("compound operand");
                match part {
                    Part::Cast(_, source, _) => pending.push(*source),
                    Part::Choice(_) => pending.extend([format; 2]),
                    Part::Fold(..) => pending.extend([MachineIntegerType::Int32; 4]),
                    Part::Match(_, arms) => pending.extend(std::iter::repeat_n(format, arms.len())),
                    Part::Atom(_) | Part::Leaf(_) => {}
                }
                format
            })
            .collect::<Vec<_>>();
        debug_assert!(pending.is_empty());

        let mut values = Vec::new();
        for (part, format) in self.parts.iter().zip(formats).rev() {
            let mut child = || values.pop().expect("compound child");
            let value = match part {
                Part::Cast(spelling, source, destination) => {
                    KernelTerm::machine_cast_shared(*spelling, *source, *destination, child())
                        .with_machine_observation_type(format)
                }
                Part::Choice(guard) => KernelTerm::machine_if_shared(
                    format,
                    [guard.kernel_operand(), child(), child()],
                ),
                Part::Fold(accumulator, item) => KernelFold::new(
                    KernelFoldIndex::Int32,
                    *accumulator,
                    *item,
                    std::array::from_fn(|_| child()),
                )
                .expect("machine fold operands")
                .into_term()
                .with_machine_observation_type(format),
                Part::Match(scrutinee, declarations) => {
                    Self::numeric_match(format.program_type(), scrutinee, declarations, child)
                }
                Part::Atom(atom) => {
                    let (_, MachineOperandView::Shared(root)) = atom.argument() else {
                        unreachable!("retained leaf")
                    };
                    root.with_machine_observation_type(format)
                }
                Part::Leaf(slot) => slot.opened(format),
            };
            values.push(value);
        }
        debug_assert_eq!(values.len(), 1);
        values.pop().expect("compound root")
    }

    pub(super) fn exact_cast_key(&self) -> Option<&ExactCastKey> {
        if !matches!(self.parts.first(), Some(WrittenCompoundPart::Cast(..))) {
            return None;
        }
        self.exact_cast_key
            .get_or_init(|| ExactCastKey::from_parts(&self.parts))
            .as_ref()
    }

    #[cfg(test)]
    pub(super) fn export(&self) -> OldMachineTerm {
        use OldMachineTerm as Old;
        use WrittenCompoundPart as Part;

        let _ = self.exported.set(());
        let mut values = Vec::new();
        for part in self.parts.iter().rev() {
            let word = match part {
                Part::Cast(spelling, from, to) => Old::Cast {
                    spelling: *spelling,
                    from: *from,
                    to: *to,
                    value: Box::new(values.pop().expect("cast operand")),
                },
                Part::Choice(condition) => Old::If {
                    condition: condition.clone(),
                    then_term: Box::new(values.pop().expect("then branch")),
                    else_term: Box::new(values.pop().expect("else branch")),
                },
                Part::Fold(accumulator, item) => Old::RangeFold {
                    start: Box::new(values.pop().expect("fold start")),
                    end: Box::new(values.pop().expect("fold end")),
                    initial: Box::new(values.pop().expect("fold initial value")),
                    accumulator: *accumulator,
                    item: *item,
                    body: Box::new(values.pop().expect("fold body")),
                },
                Part::Match(scrutinee, declarations) => Old::AlgebraicMatch {
                    scrutinee: Box::new(scrutinee.old_form().clone()),
                    arms: declarations
                        .iter()
                        .map(|arm| AlgebraicBitvectorMatchArm {
                            variant: arm.variant.clone(),
                            bindings: arm
                                .bindings
                                .iter()
                                .map(WrittenMatchBinding::written)
                                .collect(),
                            body: values.pop().expect("match arm"),
                            binding_names: arm.binding_names.clone(),
                        })
                        .collect(),
                },
                Part::Atom(leaf) => leaf.word(),
                Part::Leaf(slot) => slot.word(),
            };
            values.push(word);
        }
        values.pop().expect("written compound operand")
    }

    #[cfg(test)]
    pub(super) fn has_native_output(&self) -> bool {
        self.exported.get().is_some()
            || self
                .argument
                .get()
                .is_some_and(KernelTerm::has_boxed_machine_output)
    }
}

#[cfg(test)]
impl WrittenCompoundPart {
    pub(super) fn fixture_match(
        scrutinee: AlgebraicTerm,
        variant: &str,
        bindings: Vec<AlgebraicValue>,
        binding_names: BindingNames,
    ) -> Self {
        let declaration = WrittenMatchDeclaration {
            variant: variant.into(),
            bindings: bindings.into_iter().map(Into::into).collect(),
            binding_names,
        };
        Self::Match(scrutinee.into(), Box::new([declaration]))
    }
}

#[cfg(test)]
impl WrittenWordSlot {
    pub(in crate::kernel) fn fixture_match_arm(
        scrutinee: crate::kernel::AlgebraicTerm,
        variant: &str,
        bindings: Vec<AlgebraicValue>,
        binding_names: BindingNames,
        body: KernelTerm,
    ) -> Self {
        Self::fixture_nested_matches([(scrutinee, variant, bindings, binding_names)], body)
    }

    pub(in crate::kernel::primitives::kernel_term) fn fixture_nested_matches<'a>(
        arms: impl IntoIterator<Item = (AlgebraicTerm, &'a str, Vec<AlgebraicValue>, BindingNames)>,
        body: KernelTerm,
    ) -> Self {
        let body = match Self::rewritten_argument(body).expect("written match body") {
            Self::Leaf(atom, ..) => WrittenCompoundPart::Atom(atom),
            slot => WrittenCompoundPart::Leaf(slot),
        };
        let parts = arms
            .into_iter()
            .map(|(scrutinee, variant, bindings, names)| {
                WrittenCompoundPart::fixture_match(scrutinee, variant, bindings, names)
            })
            .chain([body])
            .collect();
        Self::Compound(Arc::new(WrittenCompound::from_parts(parts)))
    }
}

#[cfg(test)]
impl KernelTerm {
    /// A single written operation over atom slots, without a native tree.
    fn written_atom_operation(
        format: MachineIntegerType,
        head: WrittenCompoundPart,
        atoms: impl IntoIterator<Item = KernelTerm>,
    ) -> Self {
        let mut parts = vec![head];
        parts.extend(atoms.into_iter().map(|root| {
            WrittenCompoundPart::Atom(root.written_operand_leaf().expect("a written atom"))
        }));
        Self::from_written_word_slot(
            format,
            WrittenWordSlot::Compound(Arc::new(WrittenCompound::from_parts(parts))),
        )
    }

    pub(crate) fn fixture_written_cast(
        from: MachineIntegerType,
        to: MachineIntegerType,
        value: KernelTerm,
    ) -> Self {
        Self::written_atom_operation(
            to,
            WrittenCompoundPart::Cast(MachineCastSpelling::Generic, from, to),
            [value],
        )
    }

    pub(crate) fn fixture_written_choice(
        format: MachineIntegerType,
        guard: StoredConditionTerm,
        arms: [KernelTerm; 2],
    ) -> Self {
        Self::written_atom_operation(format, WrittenCompoundPart::Choice(guard), arms)
    }

    pub(crate) fn written_compound_has_native_output(&self) -> bool {
        let Some(WrittenWordSlot::Compound(compound)) = self.node().written_word_slot() else {
            panic!("expected a written compound")
        };
        compound.has_native_output()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::test_terms::{int32_literal, int32_variable};

    #[test]
    fn syntax_order_of_stored_matches_selects_the_scrutinee_before_the_body() {
        use crate::kernel::{AlgebraicTermNode, KernelMatch, machine_operand_syntax_cmp};
        use MachineIntegerType::Int32;
        let _session = crate::kernel::VerificationSession::enter();
        let make = |variable, body| {
            let mut value = KernelMatch::test_scrutinee(vec![]);
            value.node = AlgebraicTermNode::Variable(Variable(variable));
            let slot = WrittenWordSlot::fixture_match_arm(
                value,
                "Arm",
                vec![],
                Default::default(),
                int32_literal(body),
            );
            KernelTerm::from_written_word_slot(Int32, slot)
        };
        let left = make(1_023_205, 2);
        let different = make(1_023_206, 1);
        let same = make(1_023_205, 1);
        let [a, b, c] = [&left, &different, &same].map(MachineOperandView::Shared);
        assert!(machine_operand_syntax_cmp(a, b).is_lt());
        for root in [&left, &different] {
            let Some(WrittenWordSlot::Compound(word)) = root.node().written_word_slot() else {
                panic!("expected a match input")
            };
            assert!(word.argument.get().is_none() && !word.has_native_output());
        }
        assert!(machine_operand_syntax_cmp(a, c).is_gt());
        assert!(
            !left.written_compound_has_native_output()
                && !same.written_compound_has_native_output()
        );
    }

    #[test]
    fn syntax_order_of_different_operations_leaves_deep_arguments_unopened() {
        use crate::kernel::machine_operand_syntax_cmp;
        use MachineIntegerType::{Int32, UInt32};
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let work = [2, 256].map(|depth| {
            let mut parts = (0..depth)
                .map(|index| {
                    let (from, to) = if index % 2 == 0 {
                        (UInt32, Int32)
                    } else {
                        (Int32, UInt32)
                    };
                    Part::Cast(MachineCastSpelling::Generic, from, to)
                })
                .collect::<Vec<_>>();
            parts.push(Part::Atom(int32_literal(1).written_operand_leaf().unwrap()));
            let word = Arc::new(WrittenCompound::from_parts(parts));
            let cast =
                KernelTerm::from_written_word_slot(Int32, WrittenWordSlot::Compound(word.clone()));
            let choice = KernelTerm::fixture_written_choice(
                Int32,
                StoredConditionTerm::variable(Variable(1_023_201)),
                [int32_literal(1), int32_literal(0)],
            );
            let [a, b] = [&cast, &choice].map(MachineOperandView::Shared);
            let (order, work) = crate::instrumentation::measure_deterministic_work(|| {
                [
                    machine_operand_syntax_cmp(a, b),
                    machine_operand_syntax_cmp(b, a),
                ]
            });
            assert_eq!(
                order,
                [std::cmp::Ordering::Greater, std::cmp::Ordering::Less]
            );
            assert!(word.argument.get().is_none() && !word.has_native_output());
            assert!(!choice.written_compound_has_native_output());
            work
        });
        assert_eq!(work[0], work[1]);
    }

    #[test]
    fn constant_selection_reads_only_the_chosen_branch_and_immediate_literal() {
        use KernelMachineLiteral as Literal;
        use MachineCastSpelling as Cast;
        use MachineIntegerType::{Int32, UInt64};
        use WrittenCompoundPart as Part;

        let _session = crate::kernel::VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let read = |parts| {
            let root = KernelTerm::from_written_word_slot(
                UInt64,
                WrittenWordSlot::Compound(Arc::new(WrittenCompound::from_parts(parts))),
            );
            let value = root.machine_constant_reading().cloned();
            assert!(!root.written_compound_has_native_output());
            value
        };
        let literal = || {
            let bits = (1u128 << 87) | u128::from(u32::MAX);
            Part::Atom(
                KernelTerm::written_machine_literal(Int32, bits)
                    .written_operand_leaf()
                    .unwrap(),
            )
        };
        let cast = |encoding: Cast| {
            let (source, target) = encoding.legacy_formats().unwrap();
            Part::Cast(encoding, source, target)
        };
        for (encoding, expected) in [
            (Cast::Int64From32, Literal::Int64(-1)),
            (Cast::Int64FromUInt32, Literal::Int64(i64::from(u32::MAX))),
            (Cast::UInt64From32, Literal::UInt64(u64::from(u32::MAX))),
            (Cast::UInt64FromInt32, Literal::UInt64(u64::MAX)),
        ] {
            let selected = read(vec![
                Part::Choice(StoredConditionTerm::constant(false)),
                Part::Choice(StoredConditionTerm::variable(Variable(997668))),
                cast(encoding),
                literal(),
                cast(encoding),
                literal(),
                cast(encoding),
                literal(),
            ]);
            assert_eq!(selected, Some(expected));
            assert!(
                read(vec![
                    cast(encoding),
                    Part::Choice(StoredConditionTerm::constant(true)),
                    literal(),
                    literal()
                ])
                .is_none()
            );
        }
        assert!(
            read(vec![
                Part::Choice(StoredConditionTerm::variable(Variable(997669))),
                literal(),
                literal()
            ])
            .is_none()
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn float_conversion_opens_choices_and_matches_but_keeps_integer_branches_opaque() {
        use MachineIntegerType::{Int32, UInt64};
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let guard = StoredConditionTerm::variable(Variable(997666));
        let declaration = WrittenMatchDeclaration {
            variant: "Arm".into(),
            bindings: vec![],
            binding_names: BindingNames::default(),
        };
        let atom = |root: KernelTerm| Part::Atom(root.written_operand_leaf().unwrap());
        let parts = vec![
            Part::Choice(guard.clone()),
            Part::Match(
                KernelMatch::test_scrutinee(vec![]).into(),
                Box::new([declaration]),
            ),
            Part::Leaf(WrittenWordSlot::untyped_call(
                "c_int32_to_float32".into(),
                [WrittenWordSlot::rewritten_argument(int32_variable(997667)).unwrap()],
            )),
            Part::Cast(MachineCastSpelling::Generic, Int32, UInt64),
            Part::Choice(guard.clone()),
            atom(int32_literal(7)),
            atom(int32_literal(9)),
        ];
        let word = Arc::new(WrittenCompound::from_parts(parts));
        let call = KernelTerm::written_word_call(
            Int32,
            "c_float32_to_int32".into(),
            [WrittenWordSlot::Compound(word.clone())],
        );
        let before = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::float_export_count(),
        );
        let opened = call.opened_written_machine().unwrap();
        let KernelTermNode::FloatConvert { operand, .. } = opened.node() else {
            panic!("conversion")
        };
        let KernelTermNode::If { arguments } = operand.node() else {
            panic!("conditional operand")
        };
        assert_eq!(arguments[0], guard.kernel_operand());
        let KernelTermNode::Match(matched) = arguments[1].node() else {
            panic!("match in true arm")
        };
        assert_eq!(matched.arms[0].variant, "Arm");
        assert_eq!(
            matched.arguments[1],
            KernelTerm::numeric_float_convert(
                ProgramType::Float32,
                ProgramType::Int32,
                int32_variable(997667)
            )
            .unwrap()
        );
        let Some(WrittenWordSlot::Compound(other)) = arguments[2].node().written_word_slot() else {
            panic!("opaque cast in false arm")
        };
        assert!(matches!(
            other.parts(),
            [
                Part::Cast(_, Int32, UInt64),
                Part::Choice(_),
                Part::Atom(_),
                Part::Atom(_)
            ]
        ));
        assert!(!word.has_native_output() && !other.has_native_output());
        assert!(!call.node().written_call_has_native_output());
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count()
            ),
            before
        );
    }

    #[test]
    fn a_stored_fold_checks_bounds_before_value_widths_and_skips_opaque_match_arms() {
        use crate::kernel::test_terms::uint64_literal;
        use crate::kernel::{CarrierWidth, WidthMismatch, term_width};
        use MachineIntegerType::{Int32, UInt64};
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let atom = |root: KernelTerm| Part::Atom(root.written_operand_leaf().unwrap());
        let fold = || Part::Fold(Variable(1_048_155), Variable(1_048_156));
        let check = |parts| {
            let root = KernelTerm::from_written_word_slot(
                UInt64,
                WrittenWordSlot::Compound(Arc::new(WrittenCompound::from_parts(parts))),
            );
            let result = term_width(MachineOperandView::Shared(&root));
            assert!(!root.written_compound_has_native_output());
            result
        };
        for (end, site) in [
            (uint64_literal(2), "RangeFold bounds"),
            (int32_literal(2), "RangeFold value"),
        ] {
            let input = vec![
                fold(),
                atom(int32_literal(0)),
                atom(end),
                atom(int32_literal(1)),
                atom(uint64_literal(4)),
            ];
            assert_eq!(
                check(input),
                Err(WidthMismatch {
                    site,
                    expected: CarrierWidth::Bits32,
                    found: CarrierWidth::Bits64
                })
            );
        }
        // The cast in the match arm would fail if it were inspected.
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let arm = WrittenMatchDeclaration {
            variant: "Arm".into(),
            bindings: Vec::new(),
            binding_names: BindingNames::written(&[]),
        };
        let parts = vec![
            fold(),
            atom(int32_literal(0)),
            atom(int32_literal(2)),
            Part::Match(scrutinee.into(), Box::new([arm])),
            Part::Cast(MachineCastSpelling::Generic, UInt64, Int32),
            atom(int32_literal(3)),
            atom(uint64_literal(4)),
        ];
        assert_eq!(check(parts), Ok(Some(CarrierWidth::Bits64)));
    }

    #[test]
    fn a_compound_stays_closed_until_its_head_matches_then_uses_its_own_width() {
        use MachineIntegerType::{Int32, UInt64};
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let atom = |root: KernelTerm| Part::Atom(root.written_operand_leaf().unwrap());
        let a = Variable(1_048_167);
        let i = Variable(1_048_168);
        let condition = StoredConditionTerm::variable(Variable(1_048_169));
        let expression = Arc::new(WrittenCompound::from_parts(vec![
            Part::Fold(a, i),
            atom(int32_literal(3)),
            atom(int32_literal(9)),
            atom(int32_literal(0)),
            Part::Choice(condition.clone()),
            atom(int32_variable(a.0)),
            atom(int32_variable(i.0)),
        ]));
        let input = KernelTerm::from_written_word_slot(
            UInt64,
            WrittenWordSlot::Compound(expression.clone()),
        );
        let view = MachineOperandView::Shared(&input);
        let exports = KernelTermExport::machine_export_count();
        assert!(view.cast().is_none());
        assert!(view.conditional_view().is_none());
        assert!(expression.argument.get().is_none());
        let (accumulator, item, [start, end, initial, body]) = view.fold().unwrap();
        assert_eq!((accumulator, item), (a, i));
        assert_eq!(
            [start, end, initial].map(|v| v.written_word32()),
            [Some(3), Some(9), Some(0)]
        );
        assert_eq!(
            expression.argument_root().ty(),
            &KernelType::Program(Int32.program_type())
        );
        let (guard, [yes, no]) = body.conditional_view().unwrap();
        assert!(
            matches!(guard, BooleanOperandView::Shared(root) if root == &condition.kernel_operand())
        );
        assert_eq!(yes.variable(), Some(&a));
        assert_eq!(no.variable(), Some(&i));
        assert!(!expression.has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn a_compound_opens_match_declarations_fold_bounds_and_cast_sources_in_order() {
        use MachineIntegerType::{Int32, UInt64};
        use WrittenCompoundPart as Part;

        let _session = crate::kernel::VerificationSession::enter();
        let ty = crate::kernel::AlgebraicType::parameter("Item".into());
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer, ty.value_type()]);
        let index = KernelTerm::variable(KernelType::Integer, Variable(997661));
        let value = KernelTerm::variable(KernelType::Algebraic(ty), Variable(997665));
        let declaration = WrittenMatchDeclaration {
            variant: "Arm".into(),
            bindings: vec![
                WrittenMatchBinding::Integer(StoredIntegerTerm::from_root(index.clone()).unwrap()),
                WrittenMatchBinding::Algebraic(
                    StoredAlgebraicTerm::from_root(value.clone()).unwrap(),
                ),
            ],
            binding_names: BindingNames::written(&["index".into(), "value".into()]),
        };
        let atom = |root: KernelTerm| Part::Atom(root.written_operand_leaf().unwrap());
        let guard = StoredConditionTerm::variable(Variable(997662));
        let accumulator = Variable(997663);
        let item = Variable(997664);
        let compound = WrittenCompound::from_parts(vec![
            Part::Cast(MachineCastSpelling::Generic, Int32, UInt64),
            Part::Match(scrutinee.into(), Box::new([declaration])),
            Part::Fold(accumulator, item),
            atom(int32_literal(2)),
            atom(int32_literal(11)),
            atom(int32_literal(5)),
            Part::Choice(guard.clone()),
            atom(int32_variable(accumulator.0)),
            atom(int32_variable(item.0)),
        ]);
        let outputs = || {
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::integer_export_count(),
                KernelTermExport::algebraic_export_count(),
                KernelMatch::scalar_output_count(),
            )
        };
        let before = outputs();
        let root = compound.opened(UInt64);
        let compound = Arc::new(compound);
        let slot = WrittenWordSlot::Compound(compound.clone());
        let (Some(UInt64), MachineOperandView::Shared(selected)) = slot.argument() else {
            panic!("cast argument")
        };
        assert_eq!(selected, &root);
        assert!(std::ptr::eq(selected, compound.argument_root()));
        let KernelTermNode::MachineCast {
            source: Int32,
            destination: UInt64,
            operand,
            ..
        } = root.node()
        else {
            panic!("outer cast");
        };
        assert_eq!(operand.ty(), &KernelType::Program(ProgramType::Int32));
        let KernelTermNode::Match(matched) = operand.node() else {
            panic!("typed match");
        };
        assert_eq!(matched.arms[0].binding_names.get(0), Some("index"));
        assert_eq!(matched.arms[0].binding_names.get(1), Some("value"));
        assert_eq!(matched.arms[0].bindings, [index, value]);
        let KernelTermNode::Fold(fold) = matched.arguments[1].node() else {
            panic!("machine fold");
        };
        assert_eq!((fold.accumulator, fold.item), (accumulator, item));
        assert_eq!(
            fold.arguments[..3],
            [int32_literal(2), int32_literal(11), int32_literal(5)]
        );
        let KernelTermNode::If { arguments } = fold.arguments[3].node() else {
            panic!("conditional body");
        };
        assert_eq!(
            arguments,
            &[
                guard.kernel_operand(),
                int32_variable(accumulator.0),
                int32_variable(item.0)
            ]
        );
        assert!(!compound.has_native_output());
        assert_eq!(outputs(), before);
    }

    #[test]
    fn unsized_compound_arguments_keep_their_own_observation_and_unchanged_sibling() {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let from = int32_variable(997673);
        let to = int32_variable(997674);
        let wide = KernelTerm::machine_word(MachineIntegerType::UInt64, 1 << 47);
        let guard = StoredConditionTerm::variable(Variable(997675));
        let select = |root: &KernelTerm| {
            WrittenWordSlot::Compound(
                WrittenCompound::from_parts(vec![
                    Part::Choice(guard.clone()),
                    Part::Atom(root.written_operand_leaf().unwrap()),
                    Part::Atom(wide.written_operand_leaf().unwrap()),
                ])
                .into(),
            )
        };
        let input = KernelTerm::written_word_call(
            MachineIntegerType::UInt8,
            "select".into(),
            [select(&from), select(&to)],
        );
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&input).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert!(rewrite.replaced_anything());
        let (
            _,
            [
                WrittenWordSlot::Produced(changed),
                WrittenWordSlot::Compound(sibling),
            ],
        ) = result.node().written_word_slots().unwrap()
        else {
            panic!("selection arguments")
        };
        let expected = KernelTerm::machine_if_shared(
            MachineIntegerType::UInt64,
            [
                guard.kernel_operand(),
                to.with_machine_observation_type(MachineIntegerType::UInt64),
                wide,
            ],
        );
        assert_eq!(changed.operand_root(), &expected);
        let (
            _,
            [
                WrittenWordSlot::Compound(first),
                WrittenWordSlot::Compound(second),
            ],
        ) = input.node().written_word_slots().unwrap()
        else {
            panic!("original selection arguments")
        };
        assert!(Arc::ptr_eq(sibling, second));
        let (_, words) = MachineOperandView::Shared(&input).word_call().unwrap();
        let (None, MachineOperandView::Shared(selected)) = words.argument(1).unwrap() else {
            panic!("unsized choice argument")
        };
        assert_eq!(selected, &expected);
        assert!(std::ptr::eq(selected, sibling.argument_root()));
        assert!(!first.has_native_output() && !second.has_native_output());
        assert!(!input.node().written_call_has_native_output());
        assert!(!result.node().written_call_has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn changing_one_arm_of_a_stored_choice_keeps_the_compound_output_cold() {
        use crate::kernel::proof::term_rewrite::TermRewrite;
        use WrittenCompoundPart as Part;
        let _session = crate::kernel::VerificationSession::enter();
        let from = int32_variable(997665);
        let to = int32_literal(19);
        let sibling = int32_literal(23);
        let guard = StoredConditionTerm::variable(Variable(997666));
        let compound = WrittenCompound::from_parts(vec![
            Part::Choice(guard.clone()),
            Part::Atom(from.written_operand_leaf().unwrap()),
            Part::Atom(sibling.written_operand_leaf().unwrap()),
        ]);
        let format = MachineIntegerType::Int32;
        let root = KernelTerm::from_written_word_input(
            format,
            WrittenWordInput::Word(WrittenWordSlot::Compound(compound.into())),
        );
        let before = KernelTermExport::machine_export_count();
        let other = int32_variable(997667);
        let mut absent = TermRewrite::for_bits_checked(&other, &to);
        assert_eq!(absent.shared_machine_operand(&root), Some(root.clone()));
        assert_eq!(absent.refusal(), None);
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let result = rewrite.shared_machine_operand(&root).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(
            result,
            KernelTerm::machine_if_shared(format, [guard.kernel_operand(), to.clone(), sibling])
        );
        let Some(WrittenWordSlot::Compound(stored)) = root.node().written_word_slot() else {
            panic!("retained choice");
        };
        assert!(!stored.has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), before);
    }
}
