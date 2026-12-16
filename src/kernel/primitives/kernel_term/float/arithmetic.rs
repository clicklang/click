//! Typed floating-point arithmetic. Written construction preserves the operation
//! and its operands. Evaluation folds closed operands with the IEEE bit helpers.
use super::*;
use crate::kernel::execution_value::storage_keys::ScalarStorageKey;

thread_local! {
    static ARITHMETIC_BITS: std::cell::RefCell<crate::id_hash::U64Map<Option<u64>>> = Default::default();
}

/// Float arithmetic held by a machine-valued API. The node key owns the
/// exact typed children. Keeping the key allows a root to cache its own
/// machine spelling without creating a reference cycle.
#[derive(Clone)]
pub struct StoredFloatArithmetic {
    key: NodeKey,
    identity: Arc<OnceLock<ScalarStorageKey>>,
}

impl StoredFloatArithmetic {
    pub(in crate::kernel::primitives) fn from_root(root: &KernelTerm) -> Self {
        Self {
            key: root.0.key.clone(),
            identity: Default::default(),
        }
    }

    pub(in crate::kernel) fn storage_key(&self) -> &ScalarStorageKey {
        self.identity
            .get_or_init(|| ScalarStorageKey::float_arithmetic(self.format(), &self.key.0.node))
    }

    pub(crate) fn root(&self) -> KernelTerm {
        KernelTerm::from_node_key(self.key.clone())
    }

    pub(crate) fn format(&self) -> KernelFloatType {
        let KernelType::Program(ty) = self.key.0.ty else {
            unreachable!("float operation")
        };
        KernelFloatType::from_program_type(ty).expect("float width")
    }

    pub(crate) fn operands(&self) -> &[KernelTerm] {
        arithmetic_operands(&self.key.0.node).expect("float operation")
    }

    pub(crate) fn operator(&self) -> Option<FloatBinaryOperator> {
        match &self.key.0.node {
            KernelTermNode::FloatBinary { operator, .. } => Some(*operator),
            _ => None,
        }
    }
}

fn arithmetic_operands(node: &KernelTermNode) -> Option<&[KernelTerm]> {
    match node {
        KernelTermNode::FloatNegate { operand } => Some(std::slice::from_ref(operand)),
        KernelTermNode::FloatBinary { arguments, .. } => Some(arguments),
        _ => None,
    }
}

impl std::fmt::Debug for StoredFloatArithmetic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut operands = self.operands().iter().map(MachineOperandView::Shared);
        let left = operands.next().expect("float operand");
        match self.operator() {
            None => f
                .debug_tuple(match self.format() {
                    KernelFloatType::Float32 => "Float32Negate",
                    KernelFloatType::Float64 => "Float64Negate",
                })
                .field(&left)
                .finish(),
            Some(operator) => f
                .debug_struct(match self.format() {
                    KernelFloatType::Float32 => "Float32Binary",
                    KernelFloatType::Float64 => "Float64Binary",
                })
                .field("operator", &operator)
                .field("left", &left)
                .field("right", &operands.next().expect("right operand"))
                .finish(),
        }
    }
}

impl PartialEq for StoredFloatArithmetic {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key || self.storage_key() == other.storage_key()
    }
}
impl Eq for StoredFloatArithmetic {}
impl PartialOrd for StoredFloatArithmetic {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for StoredFloatArithmetic {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.storage_key().cmp(other.storage_key())
    }
}
impl std::hash::Hash for StoredFloatArithmetic {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.storage_key().hash(state);
    }
}

impl KernelTerm {
    pub(in crate::kernel) fn clear_float_arithmetic_observations() {
        ARITHMETIC_BITS.with(|bits| bits.borrow_mut().clear());
    }

    /// Rebuild a numeric operation after a bottom-up walk. Use the declared
    /// conversion signature even when the supplied bits have another carrier.
    pub(in crate::kernel) fn rebuild_float_operation(
        &self,
        mut mapped: impl FnMut(&KernelTerm) -> KernelTerm,
    ) -> Self {
        match self.node() {
            KernelTermNode::FloatConvert {
                source,
                destination,
                operand,
            } => {
                let result =
                    Self::numeric_conversion_folded(*source, *destination, mapped(operand))
                        .expect("preserved conversion signature");
                if let KernelType::Program(ty) = self.ty()
                    && let Some(carrier) = MachineIntegerType::from_program_type(*ty)
                {
                    result.with_machine_observation_type(carrier)
                } else {
                    result
                }
            }
            KernelTermNode::FloatNegate { operand } => {
                FloatOperandView::Shared(&mapped(operand)).evaluated_negate()
            }
            KernelTermNode::FloatBinary {
                operator,
                arguments: [left, right],
            } => FloatOperandView::Shared(&mapped(left))
                .evaluated_binary(*operator, FloatOperandView::Shared(&mapped(right)))
                .expect("preserved arithmetic widths"),
            _ => unreachable!("float operation"),
        }
    }

    pub(crate) fn float_negate(
        format: KernelFloatType,
        operand: Self,
    ) -> Result<Self, &'static str> {
        let ty = KernelType::Program(format.program_type());
        if operand.ty() != &ty {
            return Err("float negation width");
        }
        Ok(Self::intern(ty, KernelTermNode::FloatNegate { operand }))
    }
    pub(crate) fn float_binary(
        format: KernelFloatType,
        operator: FloatBinaryOperator,
        arguments: [Self; 2],
    ) -> Result<Self, &'static str> {
        let ty = KernelType::Program(format.program_type());
        if arguments.iter().any(|argument| argument.ty() != &ty) {
            return Err("float arithmetic width");
        }
        Ok(Self::intern(
            ty,
            KernelTermNode::FloatBinary {
                operator,
                arguments,
            },
        ))
    }
}

impl KernelFloatType {
    pub(crate) fn literal_from_bits(self, bits: u64) -> KernelTerm {
        let carrier = match self {
            Self::Float32 => MachineIntegerType::Int32,
            Self::Float64 => MachineIntegerType::UInt64,
        };
        self.literal_at(carrier, u128::from(bits))
            .expect("the default float carrier")
    }

    /// The literal of this format written as the `carrier` word `bits`. The
    /// carrier is part of the literal's identity: a `float32` literal is
    /// written at `int32` or `uint32`, a `float64` literal at `uint64`.
    /// `None` for any other carrier, or bits wider than it.
    pub(crate) fn literal_at(self, carrier: MachineIntegerType, bits: u128) -> Option<KernelTerm> {
        (bits <= carrier.format().mask() && self.carrier_bits(carrier, bits).is_some())
            .then(|| self.written_literal(carrier, bits))
    }

    fn sign_bit(self) -> u64 {
        match self {
            Self::Float32 => 1 << 31,
            Self::Float64 => 1 << 63,
        }
    }
}

impl<'a> FloatOperandView<'a> {
    pub(in crate::kernel) fn evaluated_negate(self) -> KernelTerm {
        let format = self.format();
        if let Some(bits) = self.constant_bits() {
            return format.literal_from_bits(bits ^ format.sign_bit());
        }
        KernelTerm::float_negate(format, self.retained_operand()).expect("float operand width")
    }

    pub(in crate::kernel) fn evaluated_binary(
        self,
        operator: FloatBinaryOperator,
        right: Self,
    ) -> Option<KernelTerm> {
        let format = self.format();
        if right.format() != format {
            return None;
        }
        if let Some((left, right)) = self.constant_bits().zip(right.constant_bits()) {
            return Some(
                format.literal_from_bits(float_binary_bits_at(format, left, right, operator)),
            );
        }
        KernelTerm::float_binary(
            format,
            operator,
            [self.retained_operand(), right.retained_operand()],
        )
        .ok()
    }

    /// The native conversion producer's literal reading, without exporting a
    /// shared arithmetic prefix. Numeric operations reuse the same bit helpers.
    pub(crate) fn constant_bits(self) -> Option<u64> {
        if let Self::Shared(root) = self
            && matches!(
                root.node(),
                KernelTermNode::FloatBinary { .. }
                    | KernelTermNode::FloatNegate { .. }
                    | KernelTermNode::If { .. }
            )
        {
            return Self::selected_bits(root);
        }
        self.leaf_constant_bits()
    }

    fn leaf_constant_bits(self) -> Option<u64> {
        let format = self.format();
        let mut word = match self.producer() {
            Self::Shared(root) => match root.node() {
                KernelTermNode::FloatNegate { .. }
                | KernelTermNode::FloatBinary { .. }
                | KernelTermNode::If { .. } => return Self::selected_bits(root),
                KernelTermNode::FloatLiteral { .. } | KernelTermNode::ImportedScalar(_) => {
                    MachineOperandView::Shared(root)
                }
                _ => return None,
            },
            Self::Native(_, word) => MachineOperandView::Old(word),
        };
        // The selected branch may retain a literal with a different carrier.
        // Decode its spelling only after selecting the guard.
        loop {
            crate::instrumentation::record_deterministic_work(1);
            word = word.written_producer();
            if let Some((guard, [yes, no])) = word.conditional_view() {
                word = if guard.constant()? { yes } else { no };
                continue;
            }
            if let Some((carrier, bits)) = word.written_literal_bits() {
                return format.carrier_bits(carrier, bits);
            }
            return match word.float_operation()? {
                Self::Shared(root) if root.ty() == &KernelType::Program(format.program_type()) => {
                    Self::selected_bits(root)
                }
                Self::Native(actual, OldMachineTerm::FloatArithmetic(op)) if actual == format => {
                    Self::selected_bits(&op.root())
                }
                _ => None,
            };
        }
    }

    pub(crate) fn closed_arithmetic_bits(self) -> Option<u64> {
        if let Some(bits) = self.literal_bits() {
            return Some(bits);
        }
        if self.negate().is_none() && self.binary().is_none() {
            return None;
        }
        match self {
            Self::Shared(root) => Self::selected_bits(root),
            Self::Native(..) => self.leaf_constant_bits(),
        }
    }

    /// Evaluate only the selected arm, on the same worklist as arithmetic.
    fn selected_bits(root: &KernelTerm) -> Option<u64> {
        enum Task<'a> {
            Enter(&'a KernelTerm),
            Select(&'a KernelTerm, &'a KernelTerm),
            Negate(&'a KernelTerm, &'a KernelTerm),
            BinaryLeft(&'a KernelTerm, FloatBinaryOperator, [&'a KernelTerm; 2]),
            BinaryRight(&'a KernelTerm, FloatBinaryOperator, [&'a KernelTerm; 2]),
        }
        let mut values = crate::id_hash::U64Map::default();
        let mut pending = vec![Task::Enter(root)];
        while let Some(task) = pending.pop() {
            match task {
                Task::Enter(root) => {
                    if values.contains_key(&root.id()) {
                        continue;
                    }
                    if let Some(bits) =
                        ARITHMETIC_BITS.with(|memo| memo.borrow().get(&root.id()).copied())
                    {
                        values.insert(root.id(), bits);
                        continue;
                    }
                    crate::instrumentation::record_deterministic_work(1);
                    match root.node() {
                        KernelTermNode::If { arguments } => {
                            let KernelTermNode::BoolLiteral(value) = arguments[0].node() else {
                                values.insert(root.id(), None);
                                continue;
                            };
                            let chosen = &arguments[if *value { 1 } else { 2 }];
                            pending.push(Task::Select(root, chosen));
                            pending.push(Task::Enter(chosen));
                        }
                        KernelTermNode::FloatNegate { operand } => {
                            pending.push(Task::Negate(root, operand));
                            pending.push(Task::Enter(operand));
                        }
                        KernelTermNode::FloatBinary {
                            operator,
                            arguments,
                        } => {
                            pending.push(Task::BinaryLeft(root, *operator, arguments.each_ref()));
                            pending.push(Task::Enter(&arguments[0]));
                        }
                        _ => {
                            values.insert(
                                root.id(),
                                FloatOperandView::Shared(root).leaf_constant_bits(),
                            );
                        }
                    }
                }
                Task::Select(root, chosen) => {
                    values.insert(root.id(), values[&chosen.id()]);
                }
                Task::Negate(root, operand) => {
                    let sign = FloatOperandView::Shared(root).format().sign_bit();
                    values.insert(root.id(), values[&operand.id()].map(|bits| bits ^ sign));
                }
                Task::BinaryLeft(root, operator, arguments) => {
                    if values[&arguments[0].id()].is_none() {
                        values.insert(root.id(), None);
                    } else {
                        pending.push(Task::BinaryRight(root, operator, arguments));
                        pending.push(Task::Enter(arguments[1]));
                    }
                }
                Task::BinaryRight(root, operator, arguments) => {
                    let value = values[&arguments[0].id()]
                        .zip(values[&arguments[1].id()])
                        .map(|(left, right)| {
                            float_binary_bits_at(
                                FloatOperandView::Shared(root).format(),
                                left,
                                right,
                                operator,
                            )
                        });
                    values.insert(root.id(), value);
                }
            }
        }
        let bits = values[&root.id()];
        ARITHMETIC_BITS.with(|memo| memo.borrow_mut().extend(values));
        bits
    }

    fn arithmetic_node(self) -> Option<&'a KernelTermNode> {
        match self {
            Self::Shared(root) => Some(root.node()),
            Self::Native(format, OldMachineTerm::FloatArithmetic(operation))
                if operation.format() == format =>
            {
                Some(&operation.key.0.node)
            }
            _ => None,
        }
    }
    pub(crate) fn arithmetic_operands(self) -> Option<&'a [KernelTerm]> {
        arithmetic_operands(self.arithmetic_node()?)
    }

    pub(in crate::kernel::primitives) fn negated_root(self) -> Option<&'a KernelTerm> {
        let KernelTermNode::FloatNegate { operand } = self.arithmetic_node()? else {
            return None;
        };
        Some(operand)
    }

    pub(crate) fn negate(self) -> Option<Self> {
        self.negated_root().map(Self::Shared)
    }

    pub(in crate::kernel::primitives) fn binary_roots(
        self,
    ) -> Option<(FloatBinaryOperator, [&'a KernelTerm; 2])> {
        let KernelTermNode::FloatBinary {
            operator,
            arguments,
        } = self.arithmetic_node()?
        else {
            return None;
        };
        Some((*operator, arguments.each_ref()))
    }

    pub(crate) fn binary(self) -> Option<(FloatBinaryOperator, [Self; 2])> {
        let (operator, arguments) = self.binary_roots()?;
        Some((operator, arguments.map(Self::Shared)))
    }
}

impl KernelTermImport {
    pub(crate) fn float(&mut self, format: KernelFloatType, source: &OldMachineTerm) -> KernelTerm {
        enum Task<'a> {
            Enter(ProgramType, &'a OldMachineTerm),
            Convert(KernelFloatType, ProgramType),
            Argument(&'a PureFunctionArgument),
            Call(KernelFloatType, &'a str, &'a [PureFunctionArgument]),
            If(ProgramType, &'a StoredConditionTerm),
            Match(
                ProgramType,
                &'a AlgebraicTerm,
                &'a [AlgebraicBitvectorMatchArm],
            ),
        }
        let mut pending = vec![Task::Enter(format.program_type(), source)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match task {
                Task::Enter(ty, term) => {
                    let Some(format) = KernelFloatType::from_program_type(ty) else {
                        values.push(self.machine(
                            MachineIntegerType::from_program_type(ty).expect("numeric source"),
                            term,
                        ));
                        continue;
                    };
                    let view = FloatOperandView::Native(format, term);
                    if let Some(operand) = view.conversion() {
                        pending.push(Task::Convert(format, operand.source_type()));
                        pending.push(Task::Enter(
                            operand.source_type(),
                            operand.native().expect("native conversion"),
                        ));
                    } else if let OldMachineTerm::If {
                        condition,
                        then_term,
                        else_term,
                    } = term
                    {
                        // A float selection is a typed conditional root.
                        pending.push(Task::If(ty, condition));
                        pending.push(Task::Enter(ty, else_term));
                        pending.push(Task::Enter(ty, then_term));
                    } else if let OldMachineTerm::AlgebraicMatch { scrutinee, arms } = term {
                        pending.push(Task::Match(ty, scrutinee, arms));
                        pending.extend(arms.iter().rev().map(|arm| Task::Enter(ty, &arm.body)));
                    } else if let OldMachineTerm::FloatArithmetic(operation) = term
                        && operation.format() == format
                    {
                        values.push(operation.root());
                    } else if let OldMachineTerm::ClickFunctionApplication {
                        name, arguments, ..
                    } = term
                    {
                        pending.push(Task::Call(format, name, arguments));
                        pending.extend(arguments.iter().rev().map(Task::Argument));
                    } else {
                        values.push(self.float_atom(format, term));
                    }
                }
                Task::Argument(argument) => {
                    if let PureFunctionArgument::Value(value) = argument
                        && let Some(view) = FloatOperandView::from_value(value)
                    {
                        values.push(view.retained_operand());
                    } else {
                        values.push(self.argument(argument));
                    }
                }
                Task::Match(ty, scrutinee, arms) => {
                    let bodies = values.split_off(values.len() - arms.len());
                    let matched = KernelMatch::from_scalar_arm_bodies(
                        &mut KernelTermImport::for_exact_field_inputs(),
                        ty,
                        scrutinee,
                        arms,
                        bodies.into_iter(),
                    );
                    values.push(matched.into_term());
                }
                Task::Call(format, name, arguments) => {
                    let roots = values.split_off(values.len() - arguments.len());
                    values.push(KernelTerm::float_call(
                        format,
                        name.to_owned(),
                        roots
                            .into_iter()
                            .zip(arguments)
                            .map(|(root, original)| {
                                let carrier = match original {
                                    PureFunctionArgument::SharedMachine(value) => {
                                        Some(value.clone())
                                    }
                                    _ => None,
                                };
                                (root, carrier)
                            })
                            .collect(),
                    ));
                }
                Task::Convert(format, source) => {
                    let operand = values.pop().expect("conversion operand");
                    values.push(
                        KernelTerm::float_convert(format, source, operand)
                            .expect("imported conversion"),
                    );
                }
                Task::If(ty, condition) => {
                    let else_term = values.pop().expect("float else branch");
                    let then_term = values.pop().expect("float then branch");
                    values.push(KernelTerm::conditional_raw(
                        KernelType::Program(ty),
                        [self.stored_condition(condition), then_term, else_term],
                    ));
                }
            }
        }
        values.pop().expect("float import root")
    }
}

impl KernelTermExport {
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(in crate::kernel::primitives::kernel_term) fn float_machine(
        source: &KernelTerm,
    ) -> Result<OldMachineTerm, &'static str> {
        let _conversion = crate::omt_census::enter("float_machine");
        #[cfg(test)]
        FLOAT_EXPORT_COUNT.with(|count| count.set(count.get() + 1));
        enum Task<'a> {
            Enter(&'a KernelTerm),
            Convert(KernelFloatType, ProgramType),
            Argument(&'a KernelTerm, &'a Option<SharedMachineIntegerTerm>),
            Match(&'a KernelMatch),
            Call(&'a KernelFloatCall),
            If(&'a KernelTerm),
        }
        let mut pending = vec![Task::Enter(source)];
        let mut values = Vec::new();
        let mut arguments = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match task {
                Task::Enter(root) => {
                    let Some(view) = FloatOperandView::from_shared(root) else {
                        values.push(Self::machine(root)?);
                        continue;
                    };
                    match root.node() {
                        KernelTermNode::Match(matched) => {
                            pending.push(Task::Match(matched));
                            pending.extend(matched.arguments[1..].iter().rev().map(Task::Enter));
                        }
                        KernelTermNode::If { arguments } => {
                            pending.push(Task::If(&arguments[0]));
                            pending.push(Task::Enter(&arguments[2]));
                            pending.push(Task::Enter(&arguments[1]));
                        }
                        KernelTermNode::FloatCall(call) => {
                            pending.push(Task::Call(call));
                            pending.extend(
                                call.arguments
                                    .iter()
                                    .zip(&call.shared_machine_arguments)
                                    .rev()
                                    .map(|(root, carrier)| Task::Argument(root, carrier)),
                            );
                        }
                        KernelTermNode::FloatConvert {
                            source, operand, ..
                        } => {
                            pending.push(Task::Convert(view.format(), *source));
                            pending.push(Task::Enter(operand));
                        }
                        KernelTermNode::FloatNegate { .. } | KernelTermNode::FloatBinary { .. } => {
                            values.push(OldMachineTerm::FloatArithmetic(
                                StoredFloatArithmetic::from_root(root),
                            ));
                        }
                        KernelTermNode::ObservedArgument(_) | KernelTermNode::CallArgument(_) => {
                            let producer = FloatOperandView::argument_root(root)
                                .ok_or("unsupported float argument")?;
                            pending.push(Task::Enter(producer));
                        }
                        _ => values.push(
                            root.float_written_atom()
                                .ok_or("unsupported float node")?
                                .clone(),
                        ),
                    }
                }
                Task::Match(matched) => {
                    let bodies = values.split_off(values.len() - matched.arms.len());
                    values.push(
                        matched.export_scalar_arms(&mut Self::default(), bodies.into_iter())?,
                    );
                }
                Task::Argument(root, carrier) => {
                    if let Some(carrier) = carrier {
                        arguments.push(PureFunctionArgument::SharedMachine(carrier.clone()));
                    } else {
                        arguments.push(Self::default().argument(root)?);
                    }
                }
                Task::Call(call) => {
                    let arguments = arguments.split_off(arguments.len() - call.arguments.len());
                    // A float call's format is its callee's declared result:
                    // a float result is never read at another format.
                    values.push(OldMachineTerm::ClickFunctionApplication {
                        name: call.name.clone(),
                        arguments,
                        declared: crate::kernel::DeclaredResultType::declared(KernelType::Program(
                            call.format.program_type(),
                        )),
                    });
                }
                Task::If(condition) => {
                    let else_term = values.pop().expect("float else branch");
                    let then_term = values.pop().expect("float then branch");
                    values.push(OldMachineTerm::If {
                        condition: StoredConditionTerm::from_root(condition.clone())
                            .ok_or("float conditional guard")?,
                        then_term: Box::new(then_term),
                        else_term: Box::new(else_term),
                    });
                }
                Task::Convert(format, source) => {
                    let operand = values.pop().expect("conversion operand");
                    values.push(OldMachineTerm::PureFunctionApplication {
                        name: super::conversion::float_conversion_name(source, format),
                        arguments: vec![operand],
                    });
                }
            }
        }
        values.pop().ok_or("missing float export root")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn imported_float_choices_check_the_selected_literal_carrier_without_export() {
        let _session = crate::kernel::VerificationSession::enter();
        let exports = (
            KernelTermExport::machine_export_count(),
            KernelTermExport::float_export_count(),
        );
        for (format, carrier, invalid, bits) in [
            (
                KernelFloatType::Float32,
                MachineIntegerType::UInt32,
                MachineIntegerType::UInt64,
                0x7fc0_0042_u64,
            ),
            (
                KernelFloatType::Float64,
                MachineIntegerType::UInt64,
                MachineIntegerType::Int64,
                0x8000_0000_0000_0000_u64,
            ),
        ] {
            for (guard, expected) in [
                (StoredConditionTerm::constant(true), Some(bits)),
                (StoredConditionTerm::constant(false), None),
                (StoredConditionTerm::variable(Variable(999946)), None),
            ] {
                let choice = KernelTerm::fixture_written_choice(
                    carrier,
                    guard,
                    [carrier, invalid]
                        .map(|ty| KernelTerm::written_machine_literal(ty, u128::from(bits))),
                );
                let input = KernelTerm::owned_imported_scalar(
                    format.program_type(),
                    choice.node().written_word_slot().unwrap().retained_input(),
                );
                let view = FloatOperandView::from_shared(&input).unwrap();
                assert_eq!(view.constant_bits(), expected);
                assert!(!choice.written_compound_has_native_output());
                assert!(!input.written_compound_has_native_output());
            }
        }
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelTermExport::float_export_count()
            ),
            exports
        );
    }

    #[test]
    fn float_arithmetic_preserves_width_order_bits_and_raw_structure() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(999930));
            let bits = match format {
                KernelFloatType::Float32 => 0xffc01234,
                KernelFloatType::Float64 => 0xfff8000000001234,
            };
            let literal = format.literal_from_bits(bits);
            for operator in [
                FloatBinaryOperator::Add,
                FloatBinaryOperator::Subtract,
                FloatBinaryOperator::Multiply,
                FloatBinaryOperator::Divide,
            ] {
                let raw =
                    KernelTerm::float_binary(format, operator, [variable.clone(), literal.clone()])
                        .unwrap();
                let root = KernelTerm::float_negate(format, raw.clone()).unwrap();
                let before = KernelTermExport::float_export_count();
                let text = format!("{:?}", StoredFloatArithmetic::from_root(&root));
                assert!(text.contains("Negate"));
                assert!(!raw.has_exported_machine_leaf());
                assert_eq!(KernelTermExport::float_export_count(), before);
                let view = FloatOperandView::from_shared(&root).unwrap();
                let binary = view.negate().unwrap();
                let (actual, arguments) = binary.binary().unwrap();
                assert_eq!(actual, operator);
                assert_eq!(arguments[0].variable(), Some(Variable(999930)));
                assert_eq!(arguments[1].literal_bits(), Some(bits));
                assert_eq!(arguments[1].retained_operand(), literal);
                assert!(root.0.machine_leaf.0.get().is_none());
                let source = KernelTermExport::float_machine(&root).unwrap();
                assert_eq!(KernelTermImport::default().float(format, &source), root);
                assert!(
                    root.0.machine_leaf.0.get().is_none(),
                    "explicit output must not cache every boxed prefix"
                );
            }
        }
        let f32_root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(999930));
        let f64_root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float64), Variable(999930));
        assert!(KernelTerm::float_negate(KernelFloatType::Float64, f32_root.clone()).is_err());
        assert!(
            KernelTerm::float_binary(
                KernelFloatType::Float32,
                FloatBinaryOperator::Add,
                [f32_root, f64_root]
            )
            .is_err()
        );
    }
}
