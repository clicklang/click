//! Structural float arithmetic boundaries. Evaluation and constant folding stay
//! in the existing producer; importing or exporting a node never evaluates it.
use super::*;

impl KernelTerm {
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
    fn arithmetic_literal(self, bits: u64) -> KernelTerm {
        let carrier = match self {
            Self::Float32 => MachineIntegerType::Int32,
            Self::Float64 => MachineIntegerType::UInt64,
        };
        KernelTerm::intern(
            KernelType::Program(self.program_type()),
            KernelTermNode::FloatLiteral {
                carrier,
                bits: u128::from(bits),
            },
        )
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
            return format.arithmetic_literal(bits ^ format.sign_bit());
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
                format.arithmetic_literal(float_binary_bits_at(format, left, right, operator)),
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
                KernelTermNode::FloatBinary { .. } | KernelTermNode::FloatNegate { .. }
            )
        {
            return self.closed_arithmetic_bits();
        }
        self.leaf_constant_bits()
    }

    fn leaf_constant_bits(self) -> Option<u64> {
        crate::instrumentation::record_deterministic_work(1);
        let format = self.format();
        if let Some((carrier, bits)) = self.literal() {
            return format.carrier_bits(carrier, bits);
        }
        if matches!(self, Self::Shared(root) if matches!(root.node(),
            KernelTermNode::Variable(_) | KernelTermNode::FloatRead(_)
            | KernelTermNode::FloatCall(_) | KernelTermNode::FloatConvert { .. }))
        {
            return None;
        }
        let native = self.old_form()?;
        match format {
            KernelFloatType::Float32 => native.float32_as_const().map(u64::from),
            KernelFloatType::Float64 => native.float64_as_const(),
        }
    }

    /// Compute a closed arithmetic operand without unfolding a shared DAG.
    /// Cache each node's result, including refusals, for this check.
    pub(crate) fn closed_arithmetic_bits(self) -> Option<u64> {
        if let Some(bits) = self.literal_bits() {
            return Some(bits);
        }
        if self.negate().is_none() && self.binary().is_none() {
            return None;
        }
        let imported;
        let root = match self {
            Self::Shared(root) => root,
            Self::Native(format, term) => {
                imported = KernelTermImport::default().float(format, term);
                &imported
            }
        };
        enum Task<'a> {
            Enter(&'a KernelTerm),
            Negate(&'a KernelTerm, &'a KernelTerm),
            BinaryLeft(&'a KernelTerm, FloatBinaryOperator, [&'a KernelTerm; 2]),
            BinaryRight(&'a KernelTerm, FloatBinaryOperator, [&'a KernelTerm; 2]),
        }
        let mut values = std::collections::HashMap::new();
        let mut pending = vec![Task::Enter(root)];
        while let Some(task) = pending.pop() {
            match task {
                Task::Enter(root) => {
                    if values.contains_key(&root.id()) {
                        continue;
                    }
                    crate::instrumentation::record_deterministic_work(1);
                    match root.node() {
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
        values[&root.id()]
    }

    pub(crate) fn negate(self) -> Option<Self> {
        match self {
            Self::Native(KernelFloatType::Float32, OldMachineTerm::Float32Negate(value)) => {
                Some(Self::Native(KernelFloatType::Float32, value))
            }
            Self::Native(KernelFloatType::Float64, OldMachineTerm::Float64Negate(value)) => {
                Some(Self::Native(KernelFloatType::Float64, value))
            }
            Self::Shared(root) => match root.node() {
                KernelTermNode::FloatNegate { operand } => Some(Self::Shared(operand)),
                _ => None,
            },
            _ => None,
        }
    }
    pub(crate) fn binary(self) -> Option<(FloatBinaryOperator, [Self; 2])> {
        match self {
            Self::Native(
                format,
                OldMachineTerm::Float32Binary {
                    operator,
                    left,
                    right,
                },
            ) if format == KernelFloatType::Float32 => Some((
                *operator,
                [Self::Native(format, left), Self::Native(format, right)],
            )),
            Self::Native(
                format,
                OldMachineTerm::Float64Binary {
                    operator,
                    left,
                    right,
                },
            ) if format == KernelFloatType::Float64 => Some((
                *operator,
                [Self::Native(format, left), Self::Native(format, right)],
            )),
            Self::Shared(root) => match root.node() {
                KernelTermNode::FloatBinary {
                    operator,
                    arguments,
                } => Some((*operator, arguments.each_ref().map(Self::Shared))),
                _ => None,
            },
            _ => None,
        }
    }
}

impl KernelTermImport {
    pub(crate) fn float(&mut self, format: KernelFloatType, source: &OldMachineTerm) -> KernelTerm {
        enum Task<'a> {
            Enter(ProgramType, &'a OldMachineTerm),
            Negate(KernelFloatType),
            Binary(KernelFloatType, FloatBinaryOperator),
            Convert(KernelFloatType, ProgramType),
            Argument(&'a PureFunctionArgument),
            Call(KernelFloatType, &'a str, &'a [PureFunctionArgument]),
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
                    } else if let Some(operand) = view.negate() {
                        pending.push(Task::Negate(format));
                        pending.push(Task::Enter(ty, operand.old_form().expect("native operand")));
                    } else if let Some((operator, arguments)) = view.binary() {
                        pending.push(Task::Binary(format, operator));
                        pending.extend(arguments.into_iter().rev().map(|argument| {
                            Task::Enter(ty, argument.old_form().expect("native operand"))
                        }));
                    } else if let OldMachineTerm::ClickFunctionApplication { name, arguments } =
                        term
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
                        pending.push(Task::Enter(
                            view.format().program_type(),
                            view.old_form().expect("native float argument"),
                        ));
                    } else {
                        values.push(self.argument(argument));
                    }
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
                Task::Negate(format) => {
                    let operand = values.pop().expect("negation operand");
                    values.push(
                        KernelTerm::float_negate(format, operand).expect("imported float width"),
                    );
                }
                Task::Binary(format, operator) => {
                    let right = values.pop().expect("right operand");
                    let left = values.pop().expect("left operand");
                    values.push(
                        KernelTerm::float_binary(format, operator, [left, right])
                            .expect("imported float width"),
                    );
                }
            }
        }
        values.pop().expect("float import root")
    }
}

impl KernelTermExport {
    pub(super) fn float_machine(source: &KernelTerm) -> Result<OldMachineTerm, &'static str> {
        #[cfg(test)]
        FLOAT_EXPORT_COUNT.with(|count| count.set(count.get() + 1));
        enum Task<'a> {
            Enter(&'a KernelTerm),
            Negate(KernelFloatType),
            Binary(KernelFloatType, FloatBinaryOperator),
            Convert(KernelFloatType, ProgramType),
            Argument(&'a KernelTerm, &'a Option<SharedMachineIntegerTerm>),
            FloatArgument(KernelFloatType),
            Call(&'a KernelFloatCall),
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
                        KernelTermNode::FloatNegate { operand } => {
                            pending.push(Task::Negate(view.format()));
                            pending.push(Task::Enter(operand));
                        }
                        KernelTermNode::FloatBinary {
                            operator,
                            arguments,
                        } => {
                            pending.push(Task::Binary(view.format(), *operator));
                            pending.extend(arguments.iter().rev().map(Task::Enter));
                        }
                        _ => values.push(view.old_form().ok_or("unsupported float node")?.clone()),
                    }
                }
                Task::Argument(root, carrier) => {
                    if let Some(carrier) = carrier {
                        arguments.push(PureFunctionArgument::SharedMachine(carrier.clone()));
                    } else if let Some(view) = FloatOperandView::from_shared(root) {
                        pending.push(Task::FloatArgument(view.format()));
                        pending.push(Task::Enter(root));
                    } else {
                        arguments.push(Self::default().argument(root)?);
                    }
                }
                Task::FloatArgument(format) => {
                    arguments.push(PureFunctionArgument::Value(
                        format.value(values.pop().expect("float argument")),
                    ));
                }
                Task::Call(call) => {
                    let arguments = arguments.split_off(arguments.len() - call.arguments.len());
                    values.push(OldMachineTerm::ClickFunctionApplication {
                        name: call.name.clone(),
                        arguments,
                    });
                }
                Task::Convert(format, source) => {
                    let operand = values.pop().expect("conversion operand");
                    values.push(OldMachineTerm::PureFunctionApplication {
                        name: super::conversion::float_conversion_name(source, format),
                        arguments: vec![operand],
                    });
                }
                Task::Negate(format) => {
                    let value = Box::new(values.pop().expect("negation operand"));
                    values.push(match format {
                        KernelFloatType::Float32 => OldMachineTerm::Float32Negate(value),
                        KernelFloatType::Float64 => OldMachineTerm::Float64Negate(value),
                    });
                }
                Task::Binary(format, operator) => {
                    let right = Box::new(values.pop().expect("right operand"));
                    let left = Box::new(values.pop().expect("left operand"));
                    values.push(match format {
                        KernelFloatType::Float32 => OldMachineTerm::Float32Binary {
                            operator,
                            left,
                            right,
                        },
                        KernelFloatType::Float64 => OldMachineTerm::Float64Binary {
                            operator,
                            left,
                            right,
                        },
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
    fn float_arithmetic_preserves_width_order_bits_and_raw_structure() {
        let _session = crate::kernel::VerificationSession::enter();
        for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
            let variable = OldMachineTerm::Variable(Variable(999930));
            let literal = match format {
                KernelFloatType::Float32 => OldMachineTerm::constant(0xffc01234),
                KernelFloatType::Float64 => OldMachineTerm::uint64_constant(0xfff8000000001234),
            };
            for operator in [
                FloatBinaryOperator::Add,
                FloatBinaryOperator::Subtract,
                FloatBinaryOperator::Multiply,
                FloatBinaryOperator::Divide,
            ] {
                let raw = match format {
                    KernelFloatType::Float32 => OldMachineTerm::Float32Binary {
                        operator,
                        left: Box::new(variable.clone()),
                        right: Box::new(literal.clone()),
                    },
                    KernelFloatType::Float64 => OldMachineTerm::Float64Binary {
                        operator,
                        left: Box::new(variable.clone()),
                        right: Box::new(literal.clone()),
                    },
                };
                let source = match format {
                    KernelFloatType::Float32 => OldMachineTerm::Float32Negate(Box::new(raw)),
                    KernelFloatType::Float64 => OldMachineTerm::Float64Negate(Box::new(raw)),
                };
                let root = KernelTermImport::default().float(format, &source);
                let view = FloatOperandView::from_shared(&root).unwrap();
                let binary = view.negate().unwrap();
                let (actual, arguments) = binary.binary().unwrap();
                assert_eq!(actual, operator);
                assert_eq!(arguments[0].variable(), Some(Variable(999930)));
                assert_eq!(
                    arguments[1].literal(),
                    FloatOperandView::Native(format, &literal).literal()
                );
                assert!(view.old_form().is_none());
                assert!(root.0.machine_leaf.0.get().is_none());
                assert_eq!(
                    KernelTermExport::float(&root).unwrap(),
                    format.value(source)
                );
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
