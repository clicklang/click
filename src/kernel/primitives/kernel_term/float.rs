//! Typed floating-point values. Import is structural: neither host floating-point
//! conversion nor constant evaluation changes a written carrier or its bits.
use super::*;
mod arithmetic;
pub use arithmetic::StoredFloatArithmetic;
mod call;
pub use call::KernelFloatCall;
mod condition;
mod conversion;
mod read;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub enum KernelFloatType {
    Float32,
    Float64,
}

/// A float's typed producer and exact written identity.
#[derive(Clone, Debug)]
pub struct RetainedFloat<const WIDE: bool> {
    root: KernelTerm,
    written: std::sync::OnceLock<crate::kernel::execution_value::storage_keys::ScalarStorageKey>,
}

impl<const WIDE: bool> RetainedFloat<WIDE> {
    const FORMAT: KernelFloatType = if WIDE {
        KernelFloatType::Float64
    } else {
        KernelFloatType::Float32
    };

    pub(in crate::kernel) fn variable(variable: Variable) -> Self {
        Self::from_root(KernelTerm::variable(
            KernelType::Program(Self::FORMAT.program_type()),
            variable,
        ))
    }

    fn from_root(root: KernelTerm) -> Self {
        debug_assert_eq!(root.ty(), &KernelType::Program(Self::FORMAT.program_type()));
        Self {
            root,
            written: Default::default(),
        }
    }

    pub(crate) fn root(&self) -> &KernelTerm {
        &self.root
    }

    pub(crate) fn float_view(&self) -> FloatOperandView<'_> {
        FloatOperandView::Shared(&self.root)
    }

    fn written_key(&self) -> &crate::kernel::execution_value::storage_keys::ScalarStorageKey {
        self.written.get_or_init(|| self.root.scalar_storage_key())
    }
}

impl<const WIDE: bool> PartialEq for RetainedFloat<WIDE> {
    fn eq(&self, other: &Self) -> bool {
        self.root == other.root || self.written_key() == other.written_key()
    }
}
impl<const WIDE: bool> Eq for RetainedFloat<WIDE> {}
impl<const WIDE: bool> PartialOrd for RetainedFloat<WIDE> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl<const WIDE: bool> Ord for RetainedFloat<WIDE> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.written_key().cmp(other.written_key())
    }
}
impl<const WIDE: bool> Hash for RetainedFloat<WIDE> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.written_key().hash(state);
    }
}

impl KernelFloatType {
    pub(crate) fn from_program_type(ty: ProgramType) -> Option<Self> {
        match ty {
            ProgramType::Float32 => Some(Self::Float32),
            ProgramType::Float64 => Some(Self::Float64),
            _ => None,
        }
    }
    pub(crate) fn program_type(self) -> ProgramType {
        match self {
            Self::Float32 => ProgramType::Float32,
            Self::Float64 => ProgramType::Float64,
        }
    }
    fn carrier_bits(self, carrier: MachineIntegerType, bits: u128) -> Option<u64> {
        match (self, carrier) {
            (KernelFloatType::Float32, MachineIntegerType::Int32 | MachineIntegerType::UInt32) => {
                Some(u64::from(constant_u32(bits)))
            }
            (KernelFloatType::Float64, MachineIntegerType::UInt64) => Some(constant_u64(bits)),
            _ => None,
        }
    }
    /// Retain the supplied carrier even for a malformed literal. Decoding
    /// its bits checks the width and carrier independently.
    pub(in crate::kernel) fn written_literal(
        self,
        carrier: MachineIntegerType,
        bits: u128,
    ) -> KernelTerm {
        KernelTerm::intern(
            KernelType::Program(self.program_type()),
            KernelTermNode::FloatLiteral { carrier, bits },
        )
    }
    pub(in crate::kernel) fn retain(self, root: KernelTerm) -> ProgramValue {
        match self {
            Self::Float32 => ProgramValue::Float32(RetainedFloat::from_root(root)),
            Self::Float64 => ProgramValue::Float64(RetainedFloat::from_root(root)),
        }
    }
}

/// Borrow the selected float root. Shape reads do not export an expression,
/// evaluate an operation or consult facts. Compound native payloads remain an
/// explicit boundary until their operation slices migrate.
#[derive(Clone, Copy)]
pub(crate) enum FloatOperandView<'a> {
    Native(KernelFloatType, &'a OldMachineTerm),
    Shared(&'a KernelTerm),
}
impl<'a> MachineOperandView<'a> {
    /// A float operation carried in an untyped word argument.
    pub(crate) fn float_operation(self) -> Option<FloatOperandView<'a>> {
        match self.written_producer() {
            Self::Shared(root)
                if matches!(
                    root.node(),
                    KernelTermNode::FloatBinary { .. } | KernelTermNode::FloatNegate { .. }
                ) =>
            {
                FloatOperandView::from_shared(root)
            }
            Self::Old(input @ OldMachineTerm::FloatArithmetic(operation)) => {
                Some(FloatOperandView::Native(operation.format(), input))
            }
            _ => None,
        }
    }
}

impl<'a> FloatOperandView<'a> {
    /// Follow a retained argument to its producer. A supplied scalar can
    /// still carry a machine expression at a float operand position.
    pub(crate) fn producer(mut self) -> Self {
        while let Self::Shared(root) = self
            && let Some(producer) = Self::argument_root(root)
        {
            self = Self::Shared(producer);
        }
        self
    }

    pub(crate) fn scalar_operand(self) -> Result<Self, MachineOperandView<'a>> {
        match self.producer() {
            Self::Native(_, word) => Err(word.into()),
            Self::Shared(root) => match root.node() {
                KernelTermNode::ImportedScalar(input) => Err(input.value().into()),
                _ => Ok(Self::Shared(root)),
            },
        }
    }

    pub(in crate::kernel) fn retained_operand(self) -> KernelTerm {
        match self {
            Self::Native(format, term) => {
                KernelTermImport::for_exact_field_inputs().float(format, term)
            }
            Self::Shared(root) => root.clone(),
        }
    }

    pub(crate) fn from_value(value: &'a ProgramValue) -> Option<Self> {
        match value {
            ProgramValue::Float32(term) => Some(Self::Shared(term.root())),
            ProgramValue::Float64(term) => Some(Self::Shared(term.root())),
            _ => None,
        }
    }
    pub(crate) fn from_shared(root: &'a KernelTerm) -> Option<Self> {
        let KernelType::Program(ty) = root.ty() else {
            return None;
        };
        KernelFloatType::from_program_type(*ty).map(|_| Self::Shared(root))
    }
    pub(crate) fn format(self) -> KernelFloatType {
        match self {
            Self::Native(format, _) => format,
            Self::Shared(root) => {
                let KernelType::Program(ty) = root.ty() else {
                    unreachable!("float view type");
                };
                KernelFloatType::from_program_type(*ty).expect("float view type")
            }
        }
    }
    fn selected_operand(root: &'a KernelTerm) -> Option<Self> {
        root.written_scalar_slot()?.value().float()
    }

    /// The selected floating producer of a retained argument slot.
    pub(in crate::kernel) fn argument_root(root: &'a KernelTerm) -> Option<&'a KernelTerm> {
        let selected = if let Some(slot) = root.written_scalar_slot() {
            slot.value().float()?
        } else {
            let PureFunctionArgument::Value(value) = root.written_argument()? else {
                return None;
            };
            Self::from_value(value)?
        };
        let Self::Shared(root) = selected else {
            unreachable!("stored float values have retained roots")
        };
        Some(root)
    }

    pub(crate) fn literal(self) -> Option<(MachineIntegerType, u128)> {
        match self {
            Self::Native(_, word) => word.written_literal_bits(),
            Self::Shared(root) => match root.node() {
                KernelTermNode::FloatLiteral { carrier, bits } => Some((*carrier, *bits)),
                KernelTermNode::ImportedScalar(_) => {
                    match root.node().written_word_slot()?.written_leaf()? {
                        WrittenMachineLeaf::Literal(carrier, bits) => Some((carrier, bits)),
                        _ => None,
                    }
                }
                KernelTermNode::ObservedArgument(_) | KernelTermNode::CallArgument(_) => {
                    Self::Shared(Self::argument_root(root)?).literal()
                }
                _ => None,
            },
        }
    }
    /// Read a literal operand without evaluating a compound float expression.
    pub(crate) fn literal_bits(self) -> Option<u64> {
        let (carrier, bits) = self.literal()?;
        self.format().carrier_bits(carrier, bits)
    }
    pub(crate) fn variable(self) -> Option<Variable> {
        match self {
            Self::Native(_, word) => MachineOperandView::Old(word).variable().copied(),
            Self::Shared(root) => match root.node() {
                KernelTermNode::Variable(variable) => Some(*variable),
                KernelTermNode::ImportedScalar(_) => {
                    match root.node().written_word_slot()?.written_leaf()? {
                        WrittenMachineLeaf::Variable(variable) => Some(variable),
                        _ => None,
                    }
                }
                KernelTermNode::ObservedArgument(_) | KernelTermNode::CallArgument(_) => {
                    Self::Shared(Self::argument_root(root)?).variable()
                }
                _ => None,
            },
        }
    }
    /// Read a supplied word. Legacy consumers of an exact call slot may explicitly
    /// request the selected float's compatibility word.
    pub(crate) fn written_input(self) -> Option<&'a OldMachineTerm> {
        match self {
            Self::Native(_, word) => Some(word),
            Self::Shared(root) => match root.node() {
                KernelTermNode::ImportedScalar(input) => Some(input.value()),
                KernelTermNode::ObservedArgument(_) | KernelTermNode::CallArgument(_) => {
                    if let Some(producer) = Self::selected_operand(root) {
                        return producer.written_operand();
                    }
                    let PureFunctionArgument::Value(value) = root.written_argument()? else {
                        return None;
                    };
                    Self::from_value(value)?.written_input()
                }
                _ => None,
            },
        }
    }
    /// Explicit selected native reading of an atom or supplied word.
    pub(crate) fn old_form(self) -> Option<&'a OldMachineTerm> {
        if let Self::Shared(root) = self
            && matches!(
                root.node(),
                KernelTermNode::FloatRead(_)
                    | KernelTermNode::FloatLiteral { .. }
                    | KernelTermNode::Variable(_)
            )
        {
            return root.float_written_atom();
        }
        self.written_input()
    }
}

impl KernelTermImport {
    fn float_atom(&mut self, format: KernelFloatType, term: &OldMachineTerm) -> KernelTerm {
        crate::instrumentation::record_deterministic_work(1);
        if let Some((point, pointer, kind)) = MachineOperandView::from(term).written_read_parts()
            && kind == format.load_kind()
        {
            return KernelTerm::float_read(format, point.clone(), pointer.shared().clone());
        }
        let view = FloatOperandView::Native(format, term);
        let ty = KernelType::Program(format.program_type());
        if let Some((carrier, bits)) = view.literal() {
            format.written_literal(carrier, bits)
        } else if let Some(variable) = view.variable() {
            KernelTerm::variable(ty, variable)
        } else {
            KernelTerm::imported_scalar(format.program_type(), term)
        }
    }
}
#[cfg(test)]
thread_local! {
    static FLOAT_EXPORT_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}
impl KernelTermExport {
    #[cfg(test)]
    pub(crate) fn float_export_count() -> usize {
        FLOAT_EXPORT_COUNT.with(std::cell::Cell::get)
    }
    pub(crate) fn float(term: &KernelTerm) -> Result<ProgramValue, &'static str> {
        let view = FloatOperandView::from_shared(term).ok_or("expected float term")?;
        Ok(view.format().retain(term.clone()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn float_atoms_preserve_exact_bits_carriers_and_widths() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let carriers: &[MachineIntegerType] = match format {
                KernelFloatType::Float32 => {
                    &[MachineIntegerType::Int32, MachineIntegerType::UInt32]
                }
                KernelFloatType::Float64 => &[MachineIntegerType::UInt64],
            };
            let patterns: &[u128] = match format {
                KernelFloatType::Float32 => &[
                    0, 0x80000000, 1, 0x007fffff, 0x3f800000, 0x7f800000, 0xff800000, 0x7fc00001,
                    0x7f800123, 0xffffffff,
                ],
                KernelFloatType::Float64 => &[
                    0,
                    0x8000000000000000,
                    1,
                    0x000fffffffffffff,
                    0x3ff0000000000000,
                    0x7ff0000000000000,
                    0xfff0000000000000,
                    0x7ff8000000000001,
                    0x7ff0000000000123,
                    0xffffffffffffffff,
                ],
            };
            let mut identities = std::collections::HashSet::new();
            for carrier in carriers {
                for bits in patterns {
                    let value = format.retain(format.written_literal(*carrier, *bits));
                    let argument = PureFunctionArgument::Value(value.clone());
                    let root = KernelTermImport::default().argument(&argument);
                    assert!(identities.insert(root.id()));
                    assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
                    assert!(matches!(root.node(), KernelTermNode::FloatLiteral { .. }));
                    assert!(!root.is_shared_machine_operand());
                    assert!(root.children().is_empty());
                    let view = FloatOperandView::from_shared(&root).unwrap();
                    assert_eq!(view.format(), format);
                    assert_eq!(view.literal(), Some((*carrier, *bits)));
                    assert_eq!(view.literal_bits(), Some(*bits as u64));
                    assert_eq!(view.constant_bits(), Some(*bits as u64));
                    assert!(root.0.argument_leaf.get().is_none());
                    assert_eq!(view.variable(), None);
                    assert!(!root.has_cached_machine_leaf());
                    assert_eq!(KernelTermExport::float(&root).unwrap(), value);
                    assert_eq!(
                        KernelTermExport::default().argument(&root).unwrap(),
                        argument
                    );
                    let native = KernelTermExport::float_machine(&root).unwrap();
                    assert_eq!(native.written_literal_bits(), Some((*carrier, *bits)));
                    assert_eq!(KernelTermImport::default().float(format, &native), root);
                }
            }
        }

        let roots = [KernelFloatType::Float32, KernelFloatType::Float64].map(|format| {
            let root =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999801));
            let view = FloatOperandView::from_shared(&root).unwrap();
            assert_eq!(view.variable(), Some(Variable(999801)));
            assert_eq!(view.literal(), None);
            assert_eq!(
                KernelTermExport::float(&root).unwrap(),
                format.retain(KernelTerm::variable(
                    KernelType::Program(format.program_type()),
                    Variable(999801)
                ))
            );
            root
        });
        assert_ne!(roots[0], roots[1]);
        assert_ne!(
            roots[0],
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999801))
        );
        assert!(FloatOperandView::from_shared(&KernelTerm::integer_literal(0.into())).is_none());
    }

    #[test]
    fn float_selections_are_typed_conditional_roots() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let ty = KernelType::Program(format.program_type());
            let sign = if format == KernelFloatType::Float32 {
                1 << 31
            } else {
                1 << 63
            };
            let negative_zero = format.literal_from_bits(sign);
            let symbolic = KernelTerm::variable(ty.clone(), Variable(999938));
            for chosen in [true, false] {
                let root = KernelTerm::conditional_raw(
                    ty.clone(),
                    [
                        KernelTerm::boolean_literal(chosen),
                        negative_zero.clone(),
                        symbolic.clone(),
                    ],
                );
                let view = FloatOperandView::Shared(&root);
                assert_eq!(view.constant_bits(), chosen.then_some(sign));
                assert_eq!(view.closed_arithmetic_bits(), None);
                assert!(!root.has_cached_machine_leaf());
                let native = KernelTermExport::float_machine(&root).unwrap();
                assert_eq!(KernelTermImport::default().float(format, &native), root);
            }
        }
    }

    #[test]
    fn float_arithmetic_uses_shared_operands_and_explicit_export() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999802));
            let root = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [variable, format.literal_from_bits(0)],
            )
            .unwrap();
            assert!(matches!(root.node(), KernelTermNode::FloatBinary { .. }));
            let view = FloatOperandView::from_shared(&root).unwrap();
            assert_eq!(view.literal(), None);
            assert_eq!(view.variable(), None);
            assert!(!root.has_cached_machine_leaf());
            let native = KernelTermExport::float_machine(&root).unwrap();
            assert_eq!(KernelTermImport::default().float(format, &native), root);
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/float.rs");
}

impl KernelTerm {
    fn float_written_atom(&self) -> Option<&OldMachineTerm> {
        let format = FloatOperandView::from_shared(self)?.format();
        match self.node() {
            KernelTermNode::FloatLiteral { carrier, bits } => Some(
                self.0
                    .machine_leaf
                    .get_or_init(|| OldMachineTerm::literal_word(*carrier, *bits)),
            ),
            KernelTermNode::ImportedScalar(input) => Some(input.value()),
            KernelTermNode::Variable(variable) => Some(
                self.0
                    .machine_leaf
                    .get_or_init(|| OldMachineTerm::var(*variable)),
            ),
            KernelTermNode::FloatRead(read) => Some(
                self.0
                    .machine_leaf
                    .get_or_init(|| read.written_scalar(format.load_kind())),
            ),
            _ => None,
        }
    }

    /// Explicit legacy spelling for consumers still operating on machine words.
    pub(super) fn float_written_word(&self) -> Option<&OldMachineTerm> {
        FloatOperandView::from_shared(self)?;
        if let Some(producer) = FloatOperandView::selected_operand(self) {
            return producer.written_operand();
        }
        if let Some(PureFunctionArgument::Value(value)) = self.written_argument() {
            return FloatOperandView::from_value(value)?.written_operand();
        }
        self.float_written_atom().or_else(|| {
            Some(
                self.0.machine_leaf.get_or_init(|| {
                    KernelTermExport::float_machine(self).expect("float word output")
                }),
            )
        })
    }
}
