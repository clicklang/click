//! Explicit native output for retained algebraic matches. Consume completed
//! children once; caching boxed prefixes would clone every nested match again.
use super::*;

#[cfg(test)]
thread_local! {
    static ALGEBRAIC_EXPORT_COUNT: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

impl KernelTermImport {
    /// Import constructor fields in source order without recursive boxed-prefix
    /// copies. Unmigrated families keep their exact producer-owned payload.
    pub(crate) fn algebraic(&mut self, source: &AlgebraicTerm) -> KernelTerm {
        enum Task<'a> {
            Term(&'a AlgebraicTerm),
            ProgramParameter,
            If(&'a AlgebraicType, &'a StoredConditionTerm),
            Field(&'a AlgebraicValue),
            Argument(&'a PureFunctionArgument),
            Call(&'a AlgebraicType, &'a str, &'a [PureFunctionArgument]),
            Match(&'a AlgebraicType, &'a [AlgebraicResultMatchArm]),
            Finish(&'a AlgebraicType, &'a str, usize),
        }
        let mut pending = vec![Task::Term(source)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match task {
                Task::Term(term) => match &term.node {
                    AlgebraicTermNode::Variable(variable) => values.push(KernelTerm::variable(
                        KernelType::Algebraic(term.algebraic_type.clone()),
                        *variable,
                    )),
                    AlgebraicTermNode::Constructor { variant, fields } => {
                        pending.push(Task::Finish(&term.algebraic_type, variant, fields.len()));
                        pending.extend(fields.iter().rev().map(Task::Field));
                    }
                    AlgebraicTermNode::If {
                        condition,
                        then_term,
                        else_term,
                    } => {
                        pending.push(Task::If(&term.algebraic_type, condition));
                        pending.push(Task::Term(else_term));
                        pending.push(Task::Term(then_term));
                    }
                    AlgebraicTermNode::Match { scrutinee, arms } => {
                        pending.push(Task::Match(&term.algebraic_type, arms));
                        // Arguments precede declarations, matching the prepared
                        // payload and explicit output walker.
                        let mut children = vec![Task::Term(scrutinee)];
                        children.extend(arms.iter().map(|arm| Task::Term(&arm.body)));
                        children.extend(
                            arms.iter()
                                .flat_map(|arm| arm.bindings.iter().map(Task::Field)),
                        );
                        pending.extend(children.into_iter().rev());
                    }
                    AlgebraicTermNode::PureFunctionApplication { name, arguments } => {
                        pending.push(Task::Call(&term.algebraic_type, name, arguments));
                        pending.extend(arguments.iter().rev().map(Task::Argument));
                    }
                    AlgebraicTermNode::MemoryLoad {
                        point: memory,
                        pointer,
                    } => values.push(KernelTerm::algebraic_read(
                        term.algebraic_type.clone(),
                        memory.clone(),
                        pointer.shared().clone(),
                    )),
                },
                Task::If(ty, condition) => {
                    let else_term = values.pop().expect("else branch");
                    let then_term = values.pop().expect("then branch");
                    values.push(KernelTerm::algebraic_if_raw(
                        ty.clone(),
                        [self.stored_condition(condition), then_term, else_term],
                    ));
                }
                Task::Match(ty, arms) => {
                    let count =
                        arms.len() + 1 + arms.iter().map(|arm| arm.bindings.len()).sum::<usize>();
                    let mut children = values.split_off(values.len() - count).into_iter();
                    let arguments = children.by_ref().take(arms.len() + 1).collect();
                    let arms = arms
                        .iter()
                        .map(|arm| KernelMatchArm {
                            variant: arm.variant.clone(),
                            binding_names: arm.binding_names.clone(),
                            bindings: children.by_ref().take(arm.bindings.len()).collect(),
                        })
                        .collect();
                    values.push(
                        KernelMatch {
                            result_type: KernelType::Algebraic(ty.clone()),
                            arguments,
                            arms,
                        }
                        .into_term(),
                    );
                }
                Task::Argument(PureFunctionArgument::Algebraic(term)) => {
                    pending.push(Task::Term(term))
                }
                Task::Field(AlgebraicValue::Program(ProgramValue::Parameter(term)))
                | Task::Argument(PureFunctionArgument::Value(ProgramValue::Parameter(term))) => {
                    pending.push(Task::ProgramParameter);
                    pending.push(Task::Term(term));
                }
                Task::ProgramParameter => {
                    let operand = values.pop().expect("program parameter operand");
                    values.push(KernelTerm::program_parameter(operand));
                }
                Task::Argument(argument) => values.push(self.argument(argument)),
                Task::Call(ty, name, arguments) => {
                    let roots = values.split_off(values.len() - arguments.len());
                    values.push(KernelTerm::algebraic_call(
                        ty.clone(),
                        name.into(),
                        roots
                            .into_iter()
                            .zip(arguments.iter().map(|arg| match arg {
                                PureFunctionArgument::SharedMachine(value) => Some(value.clone()),
                                _ => None,
                            }))
                            .collect(),
                    ));
                }
                Task::Field(AlgebraicValue::Algebraic(term)) => pending.push(Task::Term(term)),
                Task::Field(AlgebraicValue::Integer(value)) => {
                    values.push(self.integer(&value.clone().into()))
                }
                Task::Field(AlgebraicValue::Program(value)) => {
                    values.push(self.program_value(value))
                }
                Task::Finish(ty, variant, count) => {
                    let fields = values.split_off(values.len() - count);
                    values.push(
                        KernelConstructor {
                            algebraic_type: ty.clone(),
                            variant: variant.into(),
                            fields,
                        }
                        .into_term(),
                    );
                }
            }
        }
        values.pop().expect("algebraic source")
    }
}

impl KernelTerm {
    /// Borrow the explicit native output of an algebraic root.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn algebraic_native_term(&self) -> Option<&AlgebraicTerm> {
        let ProgramValue::Parameter(value) = self.algebraic_native_value()? else {
            unreachable!("algebraic value descriptor");
        };
        Some(value)
    }

    /// Explicit selected-value compatibility view for native storage keys and
    /// APIs. Ordinary handoffs keep the common root and do not request it.
    ///
    /// The census counts the first build at the requester's location.
    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn algebraic_native_value(&self) -> Option<&ProgramValue> {
        if !matches!(self.ty(), KernelType::Algebraic(_)) {
            return None;
        }
        let _conversion = crate::omt_census::enter_if(
            self.0.argument_leaf.get().is_none(),
            "algebraic_native_value",
        );
        let PureFunctionArgument::Value(value) = self
            .0
            .argument_leaf
            .get_or_init(|| {
                Box::new(PureFunctionArgument::Value(ProgramValue::Parameter(
                    Box::new(
                        if let (KernelType::Algebraic(ty), KernelTermNode::Variable(variable)) =
                            (self.ty(), self.node())
                        {
                            AlgebraicTerm {
                                algebraic_type: ty.clone(),
                                node: AlgebraicTermNode::Variable(*variable),
                            }
                        } else {
                            KernelTermExport::default()
                                .algebraic(self)
                                .expect("algebraic value output")
                        },
                    ),
                )))
            })
            .as_ref()
        else {
            unreachable!("algebraic value descriptor")
        };
        Some(value)
    }
}

impl KernelTermExport {
    /// Constructor fields and match declarations hold program results.
    /// A call can instead carry the machine producer through to its caller.
    pub(in crate::kernel) fn algebraic_field(
        argument: PureFunctionArgument,
        unsupported: &'static str,
    ) -> Result<AlgebraicValue, &'static str> {
        match argument {
            PureFunctionArgument::Value(value) => Ok(AlgebraicValue::Program(value)),
            PureFunctionArgument::SharedMachine(word) => {
                Self::machine_program_value(word.ty(), word.producer()).map(AlgebraicValue::Program)
            }
            PureFunctionArgument::Integer(value) => {
                Ok(AlgebraicValue::Integer(value.as_ref().clone()))
            }
            PureFunctionArgument::Algebraic(value) => {
                Ok(AlgebraicValue::Algebraic(value.into_old_form()))
            }
            PureFunctionArgument::ArrayRef { .. } => Err(unsupported),
        }
    }

    #[cfg(test)]
    pub(crate) fn algebraic_export_count() -> usize {
        ALGEBRAIC_EXPORT_COUNT.with(std::cell::Cell::get)
    }

    #[cfg_attr(feature = "omt-census", track_caller)]
    pub(crate) fn algebraic(&mut self, term: &KernelTerm) -> Result<AlgebraicTerm, &'static str> {
        let _conversion = crate::omt_census::enter("algebraic");
        #[cfg(test)]
        ALGEBRAIC_EXPORT_COUNT.with(|count| count.set(count.get() + 1));
        enum Task<'a> {
            Enter(&'a KernelTerm),
            ProgramParameter,
            If(&'a AlgebraicType, &'a KernelTerm),
            Finish(&'a KernelMatch),
            Constructor(&'a KernelConstructor),
            Call(&'a KernelAlgebraicCall),
            SharedMachine(&'a SharedMachineIntegerTerm),
            ProgramWord(MachineIntegerType, &'a KernelTerm),
        }
        fn algebraic(value: PureFunctionArgument) -> Result<AlgebraicTerm, &'static str> {
            match value {
                PureFunctionArgument::Algebraic(value) => Ok(value.into_old_form()),
                _ => Err("expected algebraic match operand"),
            }
        }
        let mut pending = vec![Task::Enter(term)];
        let mut values = Vec::new();
        while let Some(task) = pending.pop() {
            crate::instrumentation::record_deterministic_work(1);
            match task {
                Task::Enter(root) => {
                    if let KernelTermNode::Match(matched) = root.node()
                        && matches!(root.ty(), KernelType::Algebraic(_))
                    {
                        pending.push(Task::Finish(matched));
                        pending.extend(
                            matched
                                .arms
                                .iter()
                                .flat_map(|arm| &arm.bindings)
                                .rev()
                                .map(Task::Enter),
                        );
                        pending.extend(matched.arguments.iter().rev().map(Task::Enter));
                    } else if let KernelTermNode::AlgebraicRead(read) = root.node() {
                        let KernelType::Algebraic(ty) = root.ty() else {
                            unreachable!()
                        };
                        let (point, address) = read.parts();
                        values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                            algebraic_type: ty.clone(),
                            node: AlgebraicTermNode::MemoryLoad {
                                point: point.clone(),
                                pointer: Box::new(address.export()?),
                            },
                        }));
                    } else if let (KernelType::Algebraic(ty), KernelTermNode::If { arguments }) =
                        (root.ty(), root.node())
                    {
                        pending.push(Task::If(ty, &arguments[0]));
                        pending.extend(arguments[1..].iter().rev().map(Task::Enter));
                    } else if let KernelTermNode::AlgebraicCall(call) = root.node() {
                        pending.push(Task::Call(call));
                        pending.extend(
                            call.arguments
                                .iter()
                                .zip(&call.shared_machine_arguments)
                                .rev()
                                .map(|(arg, shared)| {
                                    if let Some(value) = shared {
                                        Task::SharedMachine(value)
                                    } else if let KernelType::Program(ty) = arg.ty()
                                        && let Some(format) =
                                            MachineIntegerType::from_program_type(*ty)
                                    {
                                        // This call retained a program argument. Keep its exact
                                        // syntax even when the word also admits a shared input.
                                        Task::ProgramWord(format, arg)
                                    } else {
                                        Task::Enter(arg)
                                    }
                                }),
                        );
                    } else if let KernelTermNode::ProgramParameter { operand } = root.node() {
                        pending.push(Task::ProgramParameter);
                        pending.push(Task::Enter(operand));
                    } else if let KernelTermNode::Constructor(constructor) = root.node() {
                        pending.push(Task::Constructor(constructor));
                        pending.extend(constructor.fields.iter().rev().map(Task::Enter));
                    } else if let (KernelType::Algebraic(ty), KernelTermNode::Variable(variable)) =
                        (root.ty(), root.node())
                    {
                        values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                            algebraic_type: ty.clone(),
                            node: AlgebraicTermNode::Variable(*variable),
                        }));
                    } else {
                        values.push(self.argument(root)?);
                    }
                }
                Task::If(ty, condition) => {
                    let else_term = algebraic(values.pop().ok_or("else branch")?)?;
                    let then_term = algebraic(values.pop().ok_or("then branch")?)?;
                    values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                        algebraic_type: ty.clone(),
                        node: AlgebraicTermNode::If {
                            condition: StoredConditionTerm::from_root(condition.clone())
                                .ok_or("algebraic conditional guard")?,
                            then_term: Box::new(then_term),
                            else_term: Box::new(else_term),
                        },
                    }));
                }
                Task::ProgramParameter => {
                    let operand =
                        algebraic(values.pop().ok_or("missing program parameter operand")?)?;
                    values.push(PureFunctionArgument::Value(ProgramValue::Parameter(
                        Box::new(operand),
                    )));
                }
                Task::ProgramWord(format, root) => {
                    values.push(PureFunctionArgument::Value(Self::machine_program_value(
                        format, root,
                    )?));
                }
                Task::SharedMachine(value) => {
                    values.push(PureFunctionArgument::SharedMachine(value.clone()));
                }
                Task::Call(call) => {
                    let arguments = values.split_off(
                        values
                            .len()
                            .checked_sub(call.arguments.len())
                            .ok_or("missing call argument")?,
                    );
                    values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                        algebraic_type: call.algebraic_type.clone(),
                        node: AlgebraicTermNode::PureFunctionApplication {
                            name: call.name.clone(),
                            arguments,
                        },
                    }));
                }
                Task::Constructor(constructor) => {
                    let fields = values
                        .split_off(
                            values
                                .len()
                                .checked_sub(constructor.fields.len())
                                .ok_or("missing constructor field")?,
                        )
                        .into_iter()
                        .map(|value| Self::algebraic_field(value, "unsupported constructor field"))
                        .collect::<Result<Vec<_>, _>>()?;
                    values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                        algebraic_type: constructor.algebraic_type.clone(),
                        node: AlgebraicTermNode::Constructor {
                            variant: constructor.variant.clone(),
                            fields,
                        },
                    }));
                }
                Task::Finish(matched) => {
                    let KernelType::Algebraic(ty) = &matched.result_type else {
                        return Err("expected algebraic match result");
                    };
                    let count = matched.arguments.len()
                        + matched
                            .arms
                            .iter()
                            .map(|arm| arm.bindings.len())
                            .sum::<usize>();
                    let mut children = values
                        .split_off(
                            values
                                .len()
                                .checked_sub(count)
                                .ok_or("missing algebraic match child")?,
                        )
                        .into_iter();
                    let scrutinee =
                        Box::new(algebraic(children.next().ok_or("missing scrutinee")?)?);
                    let bodies = children
                        .by_ref()
                        .take(matched.arms.len())
                        .map(algebraic)
                        .collect::<Result<Vec<_>, _>>()?;
                    let mut arms = Vec::with_capacity(matched.arms.len());
                    for (arm, body) in matched.arms.iter().zip(bodies) {
                        let mut bindings = Vec::with_capacity(arm.bindings.len());
                        for _ in &arm.bindings {
                            bindings.push(Self::algebraic_field(
                                children.next().ok_or("missing declaration")?,
                                "unsupported match declaration",
                            )?);
                        }
                        arms.push(AlgebraicResultMatchArm {
                            variant: arm.variant.clone(),
                            bindings,
                            body,
                            binding_names: arm.binding_names.clone(),
                        });
                    }
                    values.push(PureFunctionArgument::algebraic(AlgebraicTerm {
                        algebraic_type: ty.clone(),
                        node: AlgebraicTermNode::Match { scrutinee, arms },
                    }));
                }
            }
        }
        algebraic(values.pop().ok_or("missing algebraic output")?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_conditional_machine_field_exports_as_a_program_value() {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Int32)]);
        let field = KernelTerm::machine_if_shared(
            MachineIntegerType::Int32,
            [
                KernelTerm::variable(KernelType::Bool, Variable(999610)),
                crate::kernel::test_terms::int32_variable(999611),
                crate::kernel::test_terms::int32_variable(999612),
            ],
        );
        let root = KernelConstructor {
            algebraic_type: ty.algebraic_type,
            variant: "Arm".into(),
            fields: vec![field],
        }
        .into_term();
        let exported = KernelTermExport::default().algebraic(&root).unwrap();
        let AlgebraicTermNode::Constructor { fields, .. } = exported.node else {
            panic!("expected a constructor");
        };
        assert!(matches!(
            fields.as_slice(),
            [AlgebraicValue::Program(ProgramValue::Int32(_))]
        ));
    }

    #[test]
    fn algebraic_constructor_match_keys_keep_native_field_identity() {
        use crate::kernel::test_terms as roots;
        let _session = crate::kernel::VerificationSession::enter();
        let pointer = Pointer::new(
            Address::symbolic(Variable(999620)),
            ProgramType::Int32Pointer,
        );
        let make = |pointer| {
            let mut source = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Program(ProgramType::Int32Pointer),
                AlgebraicValueType::Program(ProgramType::Int32),
            ]);
            source.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Program(ProgramValue::Pointer(pointer)),
                    AlgebraicValue::Program(roots::int32_value(roots::folded_add(
                        roots::int32_variable(999621),
                        roots::int32_literal(1),
                    ))),
                ],
            };
            let mut import = KernelTermImport::default();
            let scrutinee = import.algebraic(&source);
            let arm = crate::kernel::KernelMatchArm::import(
                &mut import,
                "Arm",
                &[
                    AlgebraicValue::Program(ProgramValue::Pointer(Pointer::new(
                        Address::symbolic(Variable(999623)),
                        ProgramType::Int32Pointer,
                    ))),
                    AlgebraicValue::Program(roots::int32_variable_value(999624)),
                ],
                roots::int32_variable(999622),
                &Default::default(),
            );
            KernelMatch::new(
                KernelType::Program(ProgramType::Int32),
                scrutinee,
                vec![arm],
            )
            .unwrap()
            .into_term()
        };
        let roots = [make(pointer.clone()), make(pointer)];
        assert_ne!(roots[0], roots[1]);
        let exports = KernelTermExport::machine_export_count();
        let observed = roots.each_ref().map(|root| {
            SharedMachineIntegerTerm::observe_shared(MachineIntegerType::Int32, root.clone())
                .unwrap()
        });
        assert_eq!(observed[0], observed[1]);
        assert_eq!(
            observed[0].shared_operand().unwrap(),
            observed[1].shared_operand().unwrap()
        );
        for producer in &roots {
            let exact =
                SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, producer.clone())
                    .unwrap();
            assert_eq!(exact.shared_operand(), Some(producer));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn algebraic_atoms_and_constructor_fields_preserve_types_and_exact_payloads() {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
        let root = KernelTermImport::default().algebraic(&variable);
        assert!(matches!(root.node(), KernelTermNode::Variable(_)));
        assert_eq!(
            root.ty(),
            &KernelType::Algebraic(variable.algebraic_type.clone())
        );
        assert_eq!(
            KernelTermExport::default().algebraic(&root).unwrap(),
            variable
        );
        let other =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ProgramType::Bool)]);
        assert_ne!(root, KernelTermImport::default().algebraic(&other));

        // Two producers of one logical pointer: distinct handles.
        let pointer = || {
            Pointer::new(
                Address::symbolic(Variable(999600)),
                ProgramType::Int32Pointer,
            )
        };
        let values = [pointer(), pointer()].map(|pointer| {
            let mut value = KernelMatch::test_scrutinee(vec![
                AlgebraicValueType::Integer,
                AlgebraicValueType::Program(ProgramType::Int32Pointer),
            ]);
            value.node = AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![
                    AlgebraicValue::Integer(IntegerTerm::Variable(Variable(999601))),
                    AlgebraicValue::Program(ProgramValue::Pointer(pointer)),
                ],
            };
            value
        });
        assert_eq!(values[0], values[1]);
        let roots = values
            .each_ref()
            .map(|value| KernelTermImport::default().algebraic(value));
        assert_ne!(roots[0], roots[1]);
        for (root, value) in roots.iter().zip(&values) {
            let KernelTermNode::Constructor(constructor) = root.node() else {
                panic!()
            };
            assert_eq!(constructor.fields[0].ty(), &KernelType::Integer);
            assert!(matches!(
                constructor.fields[0].node(),
                KernelTermNode::Variable(_)
            ));
            assert_eq!(
                format!("{:?}", KernelTermExport::default().algebraic(root).unwrap()),
                format!("{value:?}")
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term/algebraic.rs");
}

impl KernelTerm {
    pub(crate) fn program_parameter(operand: Self) -> Self {
        let KernelType::Algebraic(ty) = operand.ty() else {
            panic!("program parameter requires an algebraic operand");
        };
        Self::intern(
            KernelType::Program(ProgramType::Parameter(TypeParameterName::of(ty))),
            KernelTermNode::ProgramParameter { operand },
        )
    }
}

impl KernelTerm {
    // TODO(M5-delete): remove this view adapter when the float conversion
    // index accepts an operand root directly.
    pub(crate) fn for_each_algebraic_machine_operand(
        &self,
        mut visit: impl FnMut(MachineOperandView<'_>),
    ) {
        self.for_each_algebraic_operand_root(|root| visit(MachineOperandView::Shared(root)));
    }

    /// [`AlgebraicTerm::for_each_machine_operand`] of this algebraic root,
    /// read from its kernel nodes without building the native term: each
    /// scalar payload root is visited as its own operand, a pointer field by
    /// the index roots of its address offset, and an algebraic conditional's
    /// guard by the machine conditional that carries it.
    pub(crate) fn for_each_algebraic_operand_root(&self, mut visit: impl FnMut(&KernelTerm)) {
        let mut pending = vec![self];
        let mut seen = std::collections::HashSet::new();
        while let Some(root) = pending.pop() {
            if !seen.insert(root.id()) {
                continue;
            }
            crate::instrumentation::record_deterministic_work(1);
            // A stored algebraic argument is read as the argument it stores,
            // whatever its node kind.
            if matches!(
                root.ty(),
                KernelType::Algebraic(_) | KernelType::ArrayRef(_)
            ) && let Some(argument) = root.written_argument()
            {
                AlgebraicTerm::for_each_argument_machine_operand(argument, &mut visit);
                continue;
            }
            match (root.ty(), root.node()) {
                (KernelType::Integer, _) => {}
                (KernelType::Algebraic(_), KernelTermNode::Variable(_)) => {}
                (KernelType::Algebraic(_), KernelTermNode::Constructor(constructor)) => {
                    pending.extend(constructor.fields.iter().rev());
                }
                (KernelType::Algebraic(_), KernelTermNode::Match(matched)) => {
                    pending.extend(matched.arguments.iter().rev());
                    for arm in matched.arms.iter().rev() {
                        pending.extend(arm.bindings.iter().rev());
                    }
                }
                (KernelType::Algebraic(_), KernelTermNode::AlgebraicCall(call)) => {
                    for (argument, shared) in
                        call.arguments.iter().zip(&call.shared_machine_arguments)
                    {
                        match shared {
                            Some(value) => {
                                visit(&value.producer_root());
                            }
                            None => pending.push(argument),
                        }
                    }
                }
                (KernelType::Algebraic(_), KernelTermNode::If { arguments }) => {
                    visit(&AlgebraicTermNode::guard_carrier(arguments[0].clone()));
                    pending.push(&arguments[2]);
                    pending.push(&arguments[1]);
                }
                (KernelType::Algebraic(ty), KernelTermNode::AlgebraicRead(read)) => {
                    let (point, address) = read.parts();
                    let carrier = AlgebraicTermNode::memory_load_carrier(
                        point,
                        address.written().expect("retained read address"),
                        ty,
                    );
                    visit(&carrier);
                }
                (_, KernelTermNode::ProgramParameter { operand }) => pending.push(operand),
                (KernelType::ArrayRef(_), KernelTermNode::ArrayReference { pointer, .. }) => {
                    pending.push(pointer)
                }
                (KernelType::Program(ty), _) if ty.is_pointer() || ty.is_slice_pointer() => {
                    // A pointer without a checked payload (a symbolic pointer)
                    // has no scaled offset operand.
                    if let Some(pointer) = root.pointer_payload() {
                        pointer.node().address.offset().visit_root_while(|node| {
                            if let Some(index) = node.index() {
                                visit(index);
                            }
                            true
                        });
                    }
                }
                (KernelType::Program(ProgramType::Void), _) => {}
                // A Bool field is visited as its byte word, as its stored
                // value's operand is.
                (KernelType::Bool, _) => {
                    let word = KernelTerm::boolean_cast(MachineIntegerType::UInt8, root.clone());
                    visit(&word);
                }
                (KernelType::Program(_), _) => {
                    visit(root);
                }
                _ => {}
            }
        }
    }
}

#[cfg(test)]
mod algebraic_root_walk_tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn machine_call_arguments_and_algebraic_fields_keep_the_same_typed_producers() {
        use crate::kernel::{VerificationSession, test_terms as roots};

        let _session = VerificationSession::enter();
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
        let mut source = KernelMatch::test_scrutinee(
            formats
                .into_iter()
                .map(|format| AlgebraicValueType::Program(format.program_type()))
                .collect(),
        );
        source.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: formats
                .into_iter()
                .map(|format| AlgebraicValue::Program(roots::machine_literal_value(format, 5)))
                .collect(),
        };
        let exports = KernelTermExport::machine_export_count();
        let root = KernelTermImport::for_exact_field_inputs().algebraic(&source);
        let KernelTermNode::Constructor(constructor) = root.node() else {
            panic!("retained fields")
        };
        assert_eq!(constructor.fields.len(), formats.len());
        for (field, format) in constructor.fields.iter().zip(formats) {
            let arg = KernelTermExport::default().argument(field).unwrap();
            let PureFunctionArgument::SharedMachine(word) = &arg else {
                panic!("shared {format:?}")
            };
            assert_eq!(word.ty(), format);
            assert_eq!(word.producer().id(), field.id());
            assert_eq!(KernelTermImport::default().argument(&arg), *field);
            assert!(!field.has_cached_machine_leaf());
        }
        assert_eq!(
            KernelTermExport::default().algebraic(&root).unwrap(),
            source
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    fn constructor() -> AlgebraicTerm {
        let mut term = KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Program(ProgramType::Int32),
            AlgebraicValueType::Program(ProgramType::Bool),
            AlgebraicValueType::Program(ProgramType::Int32Pointer),
        ]);
        let pointer = Pointer::new(
            Address::symbolic(Variable(997_602)).offset_by_shared_elements(
                MachineOperandView::Shared(&crate::kernel::test_terms::int32_variable(997_603))
                    .retain(MachineIntegerType::Int32),
                4,
            ),
            ProgramType::Int32Pointer,
        );
        term.node = AlgebraicTermNode::Constructor {
            variant: "Arm".into(),
            fields: vec![
                AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(997_600)),
                AlgebraicValue::Program(
                    KernelTerm::variable(KernelType::Bool, Variable(997_601))
                        .boolean_value()
                        .expect("Bool field"),
                ),
                AlgebraicValue::Program(ProgramValue::Pointer(pointer)),
            ],
        };
        term
    }

    fn visited(walk: impl FnOnce(&mut dyn FnMut(&KernelTerm))) -> BTreeSet<u64> {
        let mut ids = BTreeSet::new();
        walk(&mut |root| {
            ids.insert(root.id());
        });
        ids
    }

    fn root_variables(root: &KernelTerm) -> BTreeSet<Variable> {
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_algebraic_root_bitvector_variables(
            root,
            &mut variables,
        );
        variables
    }

    #[test]
    fn algebraic_read_visitors_keep_the_cell_and_its_selected_decoding() {
        let _session = crate::kernel::VerificationSession::enter();
        let point = ProgramPoint::of_memory(&SymbolicMemory::new()).for_exact_read();
        let address = Address::symbolic(Variable(997_606));
        let ty = AlgebraicType::parameter("algebraic_walk::Item".into());
        let kind = LoadKind::of_algebraic(&ty);
        let value = AlgebraicTerm {
            algebraic_type: ty,
            node: AlgebraicTermNode::MemoryLoad {
                point: point.clone(),
                pointer: Box::new(address.clone()),
            },
        };
        let imported = KernelTermImport::for_exact_field_inputs().algebraic(&value);
        let exports = KernelTermExport::machine_export_count();
        let mut count = 0;
        let mut check = |root: &KernelTerm| {
            assert_eq!(
                MachineOperandView::Shared(root).written_read_parts(),
                Some((&point, &address, kind))
            );
            count += 1;
        };
        value.for_each_machine_operand(&mut check);
        imported.for_each_algebraic_operand_root(&mut check);
        assert_eq!(count, 2);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }

    #[test]
    fn algebraic_roots_and_stored_arguments_expose_fields_and_offset_indices() {
        let _session = crate::kernel::VerificationSession::enter();
        let native = constructor();
        let expected = BTreeSet::from([
            crate::kernel::test_terms::int32_variable(997_600).id(),
            KernelTerm::boolean_cast(
                MachineIntegerType::UInt8,
                KernelTerm::variable(KernelType::Bool, Variable(997_601)),
            )
            .id(),
            crate::kernel::test_terms::int32_variable(997_603).id(),
        ]);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            visited(|visit| native.for_each_machine_operand(visit)),
            expected
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let mut expected_variables = BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_term_bitvector_variables(
            &Term::Algebraic(native.clone().into()),
            &mut expected_variables,
        );
        assert!(expected_variables.contains(&Variable(997_600)));
        assert!(expected_variables.contains(&Variable(997_602)));
        assert!(expected_variables.contains(&Variable(997_603)));
        let imported = KernelTermImport::for_exact_field_inputs().algebraic(&native);
        let descriptor =
            KernelTerm::native_descriptor(PureFunctionArgument::algebraic(native.clone()));
        assert!(matches!(
            descriptor.node(),
            KernelTermNode::NativeDescriptor(_)
        ));
        for root in [&imported, &descriptor] {
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                visited(|visit| root.for_each_algebraic_operand_root(visit)),
                expected
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(root_variables(root), expected_variables);
        }
    }
}
